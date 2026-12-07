# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import itertools
    import z3
    from z3 import (And, Or, Not, Solver, Bool, BoolSort,
                    substitute, is_true, sat)
    from CHC import Ts
    import time
    from pdr_lia import app as pdr_app


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 1: exclusão mútua num anel com testemunho

    ## Correspondência com o enunciado

    | enunciado | neste notebook |
    |---|---|
    | SFOTS $\langle \mathsf{X},\mathsf{I},\mathsf{T},\mathsf{E}\rangle$ | `anel(N, regenera=False)` |
    | $\mathsf{X}$, $\mathsf{X}'$ | `S.pre_vars()`, `S.post_vars()` |
    | $\mathsf{I}$, $\mathsf{T}$, $\mathsf{E}$ | `S.Init`, `S.Tr`, `S.Bad` |
    | instanciar sobre $\mathsf{X}_0,\dots,\mathsf{X}_k$ | `S.copia(k)` e `S.inst(fml, pre, post)` |
    | `k_inducao`, `bmc`, `e_invariante`, `itp_mc` | com os mesmos nomes |
    | PDR | o `PDR` de `pdr_lia.py`, via `para_cfa` |

    # Construção do SFOTS

    O SFOTS proposicional é uma subclasse da classe `Ts` do `CHC.py`, com
    variáveis booleanas do Z3.

    As regras do protocolo são implementadas uma a uma; cada regra diz o que
    muda e a moldura garante que o resto fica igual. No fim, `S.Tr` é o "ou"
    de todos os casos (`regra`, processo $i$), que o BMC usa para dizer, passo
    a passo, quem se moveu. As regras vivem num dicionário construído por uma
    função (`regras_anel`) e não numa constante: só assim são visíveis a partir
    das outras células do notebook.
    """)


@app.class_definition
class Anel(Ts):
    def __init__(self, N, regenera=False):
        super().__init__(f'Anel{N}')
        assert N >= 2
        self.N, self.regenera = N, regenera
        self.w, self.c, self.t = {}, {}, {}   # i -> (pre, post)
        self.casos = []

    def copia(self, k):
        return [Bool(f'{self.get_var_name(i)}_{k}') for i in range(len(self.pre_vars()))]

    def inst(self, fml, pre, post=None):
        pares = list(zip(self.pre_vars(), pre))
        if post is not None:
            pares += list(zip(self.post_vars(), post))
        return substitute(fml, *pares)


@app.function
def anel(N, regenera=False):
    S = Anel(N, regenera)

    # 1) variáveis: por cada processo, w_i, c_i, t_i
    for i in range(N):
        S.w[i] = S.add_var(BoolSort(), name=f'w{i}')
        S.c[i] = S.add_var(BoolSort(), name=f'c{i}')
        S.t[i] = S.add_var(BoolSort(), name=f't{i}')

    # 2) estado inicial (só variáveis pre-estado, ou seja, índice [0])
    cond = []
    for i in range(N):
        cond.append(Not(S.w[i][0]))
        cond.append(Not(S.c[i][0]))
        cond.append(S.t[i][0] if i == 0 else Not(S.t[i][0]))
    S.Init = And(*cond)

    # 3) transições
    constroi_tr(S)

    # 4) S.Bad
    constroi_erro(S)

    return S


@app.function
def moldura(S, alteradas):
    ids = {v_out.get_id() for v_out in alteradas}
    return And(*[v_out == v for v, v_out in S.pre_post_vars()
                    if v_out.get_id() not in ids])


@app.function
def regra_pedir(S, i):
    w, w_out = S.w[i]
    c, c_out = S.c[i]
    condicao = And(Not(w), Not(c))
    efeito = w_out
    return And(condicao, efeito, moldura(S, [w_out]))


@app.function
def regra_entrar(S, i):
    w, w_out = S.w[i]
    c, c_out = S.c[i]
    t, t_out = S.t[i]
    condicao = And(w, t)
    efeito = And(Not(w_out), c_out)
    return And(condicao, efeito, moldura(S, [w_out, c_out]))


@app.function
def regra_sair(S, i):
    w, w_out = S.w[i]
    c, c_out = S.c[i]
    t, t_out = S.t[i]
    tm, tm_out = S.t[(i + 1) % S.N]  # t_{i+1 mod N}
    condicao = c
    efeito = And(Not(c_out), Not(t_out), tm_out)
    return And(condicao, efeito, moldura(S, [c_out, t_out, tm_out]))


@app.function
def regra_passar(S, i):
    w, w_out = S.w[i]
    c, c_out = S.c[i]
    t, t_out = S.t[i]
    tm, tm_out = S.t[(i + 1) % S.N]  # t_{i+1 mod N}
    condicao = And(Not(w), Not(c), t)
    efeito = And(Not(t_out), tm_out)
    return And(condicao, efeito, moldura(S, [t_out, tm_out]))


@app.function
def regra_regenerar(S, i):
    w, w_out = S.w[i]
    t, t_out = S.t[i]
    condicao = And(w, Not(t))
    efeito = t_out
    return And(condicao, efeito, moldura(S, [t_out]))


@app.function
def regras_anel(regenera):
    regras = {
        'pedir': regra_pedir,
        'entrar': regra_entrar,
        'sair': regra_sair,
        'passar': regra_passar,
    }
    if regenera:
        regras['regenerar'] = regra_regenerar
    return regras


@app.function
def constroi_tr(S):
    for nome, f in regras_anel(S.regenera).items():
        for i in range(S.N):
            S.casos.append((nome, i, f(S, i)))
    S.Tr = Or(*[f for _, _, f in S.casos])


@app.function
def constroi_erro(S):
    pares = []
    for i in range(S.N):
        for j in range(i + 1, S.N):
            pares.append(And(S.c[i][0],S.c[j][0]))
    S.Bad = Or(*pares)


@app.function
def caso(S, regra, i):
    return next(f for r, j, f in S.casos if r == regra and j == i)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Referência Independente

    Antes de usar os algoritmos, uma referência que não depende deles: uma
    pesquisa em largura sobre estados concretos, onde um estado é um tuplo
    $(w_i, c_i, t_i)$ por processo. Serve para validar o SFOTS e para
    confirmar, mais abaixo, que os contra-exemplos da $k$-indução não são
    acessíveis. Os sucessores vêm etiquetados com a regra e o processo que os
    produz, o que permite confirmar que um traço é uma sequência de transições
    válidas.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Um estado concreto é um tuplo com um triplo de booleanos $(w_i, c_i, t_i)$ por processo.
    """)


@app.function
def estado_inicial(N):
    estado = []
    for i in range(N):
        estado.append([False, False, False])
    estado[0][2] = True
    return tuple(tuple(p) for p in estado)


@app.function
def estado_erro(estado, N):
    count = 0
    for i in range(N):
        count += estado[i][1]
    return count >= 2


@app.function
def troca(estado, trocas):
    novo = list(estado)
    for i, processo in trocas.items():
        novo[i] = processo
    return tuple(novo)


@app.function
def sucessores_etiquetados(estado, N, regenera):
    resultado = []
    for i in range(N):
        j = (i + 1) % N
        wi, ci, ti = estado[i]
        wil,cil,til = estado[j]
        inativo = (not wi) and (not ci)

        if inativo: # pedir
            resultado.append(('pedir', i, troca(estado, {i: (True, ci, ti)})))
        if wi and ti: #entrar
            resultado.append(('entrar', i, troca(estado, {i: (False,True,ti)})))
        if ci: #sair
            resultado.append(('sair', i, troca(estado, {i: (wi,False,False), j: (wil,cil,True)})))
        if inativo and ti: #passar
            resultado.append(('passar', i, troca(estado, {i: (wi,ci,False), j: (wil,cil,True)})))
        if regenera and (wi and not ti):
            resultado.append(('regenerar', i, troca(estado, {i: (wi,ci,True)})))
    return resultado


@app.function
def sucessores(estado, N, regenera):
    return [s for _, _, s in sucessores_etiquetados(estado, N, regenera)]


@app.function
def acessiveis(N, regenera):
    inicial = estado_inicial(N)
    visitados = {inicial}
    fila = [inicial]
    while fila:
        estado = fila.pop(0)
        for s in sucessores(estado, N, regenera):
            if s not in visitados:
                visitados.add(s)
                fila.append(s)
    return visitados


@app.function
def estado_para_z3(S, estado):
    valores = [v for processo in estado for v in processo]
    return And(*[var == val for var, val in zip(S.pre_vars(), valores)])


@app.function
def z3_para_estado(modelo, variaveis):
    res = []
    i = 0
    t = []
    for v in variaveis:
        valorz3 = modelo.eval(v, model_completion=True)
        valor = is_true(valorz3)
        t.append(valor)
        i += 1
        if i == 3:
            res.append(tuple(t))
            t = []
            i = 0
    return tuple(res)


@app.function
def valida_tr(N, regenera):
    S = anel(N, regenera)
    # todos os 2^(3N) estados, não só os acessíveis: os contra-exemplos da
    # k-indução começam em estados inacessíveis
    todos = itertools.product(itertools.product((False, True), repeat=3), repeat=N)
    post = S.post_vars()

    for e in todos:
        s = Solver()
        s.add(estado_para_z3(S, e), S.Tr)
        obtidos = set()
        while s.check() == sat:
            m = s.model()
            obtidos.add(z3_para_estado(m,post))
            s.add(Or([v != m.eval(v, model_completion=True) for v in post]))
        esperados = set(sucessores(e, N, regenera))
        if obtidos != esperados:
            return e, obtidos - esperados, esperados - obtidos
    return True


@app.cell
def _():
    # validação automática da tradução: para cada (N, regenera) e para todos
    # os estados, compara os sucessores calculados pelo solver com os da
    # semântica concreta
    [(N, reg, valida_tr(N, reg)) for N in (2, 3) for reg in (False, True)]


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # *K*-indução

    A mesma $k$-indução do TP2, aplicada a $\neg\mathsf{E}$. O caso base
    nunca falha (o sistema é seguro); o que interessa é o passo indutivo, e
    é ele que se analisa em baixo.
    """)


@app.function
def kinduction_always(declare, init, trans, inv, k):

    solver = Solver()

    states = [declare(i) for i in range(k)]
    base = [init(states[0])]

    for i in range(k - 1):
        base.append(trans(states[i], states[i + 1]))

    caso_base = And(And(base), Or([Not(inv(s)) for s in states]))
    solver.add(caso_base)

    if solver.check() == sat:
        model = solver.model()
        return "caso base", [z3_para_estado(model, s) for s in states]

    solver.reset()

    states = [declare(i) for i in range(k + 1)]
    inductive = []

    for i in range(k):
        inductive.append(trans(states[i], states[i + 1]))

    inductive.append(And([inv(states[i]) for i in range(k)]))
    inductive.append(Not(inv(states[k])))

    step_case = And(inductive)
    solver.add(step_case)

    if solver.check() == sat:
        model = solver.model()
        return "passo indutivo", [z3_para_estado(model, s) for s in states]

    return None, None


@app.function
def k_inducao(S, k):
    r, ce = kinduction_always(
        lambda i: S.copia(i),
        lambda X: S.inst(S.Init, X),
        lambda X, Y: S.inst(S.Tr, X, Y),
        lambda X: Not(S.inst(S.Bad, X)),
        k)
    return ("provado" if r is None else r), ce


@app.function
def mostra_estado(estado):
    partes = []
    for i, (w, c, t) in enumerate(estado):
        flags = ''.join(n for n, v in (('w', w), ('c', c), ('t', t)) if v)
        partes.append(f"P{i}[{flags or '-'}]")
    return '  '.join(partes)


@app.function
def mostra_traco(estados, A=None):
    for n, e in enumerate(estados):
        extra = f"  | #t={sum(p[2] for p in e)}"
        if A is not None:
            extra += f"  acessivel={e in A}"
        print(f"  {n}: {mostra_estado(e)}{extra}")


@app.function
def tabela_kind(N, ks):
    S = anel(N)
    return [(k, k_inducao(S, k)[0]) for k in ks]


@app.function
def resumo_kind(N, ks):
    tab = tabela_kind(N, ks)
    base = [k for k, r in tab if r == "caso base"]
    falha = [k for k, r in tab if r == "passo indutivo"]
    prova = [k for k, r in tab if r == "provado"]
    partes = []
    if base:
        partes.append(f"o caso base falha para k = {base}")
    if falha:
        partes.append(f"o passo indutivo falha para k = {falha}")
    partes.append(f"prova a segurança para k = {prova}" if prova
                  else f"não prova a segurança para nenhum k em {min(ks)}..{max(ks)}")
    return "; ".join(partes)


@app.function
def analisa_contraexemplo(N, k):
    S = anel(N)
    r, ce = k_inducao(S, k)
    print(f"N={N}, k={k}: {r}")
    if ce is not None:
        mostra_traco(ce, acessiveis(N, False))


@app.function
def imprime_tabela_kind(Ns, ks):
    for N in Ns:
        print(f"N={N}: {tabela_kind(N, ks)}")


@app.cell
def _():
    mo.md("\n".join(f"- $N={N}$: {resumo_kind(N, range(1, 16))}" for N in (2, 3, 4)))


@app.cell
def _():
    analisa_contraexemplo(2, 1)   # o mais curto: P1 na secção crítica sem testemunho


@app.cell
def _():
    analisa_contraexemplo(2, 4)   # dois testemunhos desde o início


@app.cell
def _():
    analisa_contraexemplo(3, 2)   # o mesmo fenómeno com N=3


@app.function
def um_testemunho(A):
    for e in A:
        if sum(p[2] for p in e) != 1:
            return False
    return True


@app.function
def transicoes_validas(N, regenera, estados):
    for a, b in zip(estados, estados[1:]):
        if b not in sucessores(a, N, regenera):
            return False
    return True


@app.function
def verifica_kind(Ns, ks):
    for N in Ns:
        A = acessiveis(N, False)
        assert um_testemunho(A)
        for k in ks:
            r, ce = k_inducao(anel(N), k)
            assert r != "caso base"
            if ce is not None:
                assert ce[0] not in A
                # o contra-exemplo do passo indutivo é um traço válido do
                # sistema; só o primeiro estado é que não é acessível
                assert transicoes_validas(N, False, ce)
    return "ok"


@app.cell
def _():
    verifica_kind((2, 3), range(1, 6))


@app.function
def e_invariante(S, inv):
    def insat(*fs):
        s = z3.Solver()
        s.add(*fs)
        return s.check() == z3.unsat

    inicial = insat(S.Init, Not(inv))
    indutivo = insat(inv, S.Tr, z3.Not(S.to_post(inv)))
    seguro = insat(inv, S.Bad)
    return inicial, indutivo, seguro


@app.function
def inv_exato(S, N, regenera):
    return Or(*[estado_para_z3(S, e) for e in acessiveis(N, regenera)])


@app.function
def casos_e_invariante(N, regenera=False):
    S = anel(N, regenera)
    return {
        "Not(Bad)":   e_invariante(S, z3.Not(S.Bad)),
        "True":       e_invariante(S, z3.BoolVal(True)),
        "acessiveis": e_invariante(S, inv_exato(S, N, regenera)),
    }


@app.cell
def _():
    casos_e_invariante(2)


@app.cell
def _():
    casos_e_invariante(3)


@app.cell
def _():
    casos_e_invariante(2, True)


@app.function
def verifica_e_invariante(Ns):
    for N in Ns:
        assert casos_e_invariante(N, False) == {
            "Not(Bad)": (True, False, True),
            "True": (True, True, False),
            "acessiveis": (True, True, True)}
        assert casos_e_invariante(N, True)["acessiveis"] == (True, True, False)
    return "ok"


@app.cell
def _():
    verifica_e_invariante((2, 3))


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 2 — A $k$-indução falha

    **Resultados.** Para a propriedade $P \equiv \neg\mathsf{E}$ ("nunca dois processos
    na secção crítica"), o caso base da $k$-indução nunca falha, como esperado, porque o sistema
    é seguro. O que falha é o **passo indutivo**:

    O resumo por $N$, calculado para $k=1,\dots,15$, é o da célula acima: diz para que $k$
    o passo falha e para que $k$ prova. Quando nenhum $k$ prova, isso não mostra que a
    $k$-indução nunca funcione, só que não funcionou até onde testámos.

    **Porque falha.** O passo indutivo não parte de $\mathsf{I}$. Pede que
    $k$ estados consecutivos satisfaçam $P$ e pergunta se o seguinte também a satisfaz, mas o primeiro
    estado é *arbitrário*, não precisa de ser acessível. Se existir um estado que satisfaz $P$,
    não é acessível e leva a um erro em $k$ passos, o passo falha, mesmo com o sistema seguro.

    **Os contra-exemplos.** Para $N=2$ e $k=1$ o solver devolve um traço de dois estados,
    o da saída da célula acima (o modelo concreto pode variar com a versão do Z3; por
    exemplo, `P0[c]  P1[wt]` seguido de `P0[c]  P1[ct]`).

    No estado 0 há um processo na secção crítica **sem ter o testemunho**, enquanto o outro,
    que o tem, está à espera. Isto viola um facto que o protocolo garante: *quem está na
    secção crítica tem o testemunho*. A regra **entrar** exige o testemunho para entrar,
    mas nenhuma regra proíbe um estado que já *comece* com $c_i$ verdadeiro e $t_i$ falso.
    O segundo processo entra e ficam dois na secção crítica.

    Para $k=4$, o contra-exemplo é outro:

    | passo | estado |
    |---|---|
    | 0 | `P0[t]   P1[t]` |
    | 1 | `P0[t]   P1[wt]` |
    | 2 | `P0[t]   P1[ct]` |
    | 3 | `P0[wt]  P1[ct]` |
    | 4 | `P0[ct]  P1[ct]` |

    Aqui o estado 0 tem **dois testemunhos**, e os dois processos acabam na secção crítica.

    **Porque não são acessíveis.** Calculámos por pesquisa em largura os estados acessíveis a
    partir de $\mathsf{I}$ (12 para $N=2$ e 36 para $N=3$) e verificámos que o primeiro
    estado de cada contra-exemplo **não** pertence a esse conjunto. Em todos os estados acessíveis há exatamente
    um $t_i$ verdadeiro, e a regra **sair** e **passar** só movem o testemunho, nunca o criam.
    O `verifica_kind` confirma tudo isto automaticamente: o primeiro estado de cada
    contra-exemplo está fora dos acessíveis, as transições entre os restantes são passos
    válidos do sistema e em todos os estados acessíveis há um só testemunho.

    **O que isto mostra.** O argumento informal ("só há um testemunho, logo só um processo
    entra") apoia-se em factos que não estão escritos em nenhuma regra:

    1. há exatamente um testemunho;
    2. quem está na secção crítica tem o testemunho.

    A propriedade $P$ sozinha não os diz, e a $k$-indução, que só vê $k$ estados de cada vez,
    não os descobre. Para provar a segurança, um algoritmo tem de encontrar sozinho um
    invariante que os inclua. É isso que os algoritmos da alínea 3 vão tentar.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # BMC

    O BMC desdobra o SFOTS até $K$ passos e procura um estado de erro. O
    traço é mostrado com a regra e o processo de cada passo, e verificado
    contra a referência independente.
    """)


@app.function
def gera_traco(declare, init, trans, erro, k):
    solver = z3.Solver()
    estados = [declare(i) for i in range(k + 1)]
    solver.add(init(estados[0]))
    for i in range(k):
        solver.add(trans(estados[i], estados[i + 1]))
    solver.add(erro(estados[k]))
    if solver.check() != z3.sat:
        return None, None
    return solver.model(), estados


@app.function
def passo_aplicado(S, modelo, X, Y):
    for regra, i, f in S.casos:
        if z3.is_true(modelo.eval(S.inst(f, X, Y), model_completion=True)):
            return (regra, i)
    return None


@app.function
def bmc(S, K):
    for k in range(K + 1):
        modelo, Xs = gera_traco(
            lambda i: S.copia(i),
            lambda X: S.inst(S.Init, X),
            lambda X, Y: S.inst(S.Tr, X, Y),
            lambda X: S.inst(S.Bad, X),
            k)
        if modelo is not None:
            estados = [z3_para_estado(modelo, X) for X in Xs]
            passos = [passo_aplicado(S, modelo, Xs[i], Xs[i + 1]) for i in range(k)]
            return estados, passos
    return None


@app.function
def mostra_bmc(traco):
    if traco is None:
        print("sem traço de erro")
        return
    estados, passos = traco
    print(f"traço de comprimento {len(passos)}")
    for n, e in enumerate(estados):
        print(f"  {n}: {mostra_estado(e)}")
        if n < len(passos):
            regra, i = passos[n]
            print(f"      --{regra} (P{i})-->")


@app.function
def traco_valido(N, regenera, traco):
    estados, passos = traco
    if estados[0] != estado_inicial(N):
        return False
    if len(passos) != len(estados) - 1:
        return False
    for (a, b), p in zip(zip(estados, estados[1:]), passos):
        # a etiqueta (regra, processo) tem de corresponder a uma transição real
        if (p[0], p[1], b) not in sucessores_etiquetados(a, N, regenera):
            return False
    return estado_erro(estados[-1], N)


@app.function
def distancia_erro(N, regenera):
    atual = {estado_inicial(N)}
    vistos = set(atual)
    d = 0
    while atual:
        if any(estado_erro(e, N) for e in atual):
            return d
        prox = set()
        for e in atual:
            for s in sucessores(e, N, regenera):
                if s not in vistos:
                    vistos.add(s)
                    prox.add(s)
        atual = prox
        d += 1
    return None


@app.function
def verifica_bmc(Ns, K):
    for N in Ns:
        assert bmc(anel(N, False), K) is None
        assert distancia_erro(N, False) is None
        tr = bmc(anel(N, True), K)
        assert tr is not None
        assert traco_valido(N, True, tr)
        assert len(tr[1]) == distancia_erro(N, True)
        assert None not in tr[1]
    return "ok"


@app.cell
def _():
    mostra_bmc(bmc(anel(2, True), 10))


@app.cell
def _():
    mostra_bmc(bmc(anel(3, True), 10))


@app.cell
def _():
    bmc(anel(2, False), 10)   # None: sem erro acessível


@app.cell
def _():
    verifica_bmc((2, 3, 4), 12)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O traço de erro mais curto da variante com regeneração tem 5 passos, para
    qualquer $N\ge 2$: um processo pede e entra com o testemunho legítimo; outro
    pede, **regenera** um segundo testemunho (estava à espera e sem testemunho)
    e entra. São dois pedidos, duas entradas e uma regeneração, e menos não
    chega. `verifica_bmc` confirma que o comprimento coincide com o da
    pesquisa em largura e que cada passo corresponde a uma transição real,
    com a regra e o processo indicados.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # PDR

    O SFOTS é traduzido para o formato do `pdr_lia.py` (CFA com um só local
    de trabalho, booleanos como inteiros em $\{0,1\}$, domínio em todos os
    ramos que escrevem em $\mathsf{X}'$). O invariante devolvido é convertido
    de volta para booleanos e verificado com `e_invariante`.
    """)


@app.function
def carrega_pdr():
    _, defs = pdr_app.run()
    return defs["CFA"], defs["PDR"], defs["e_modelo"], defs["spacer"]


@app.cell
def _():
    CFA, PDR, e_modelo, spacer = carrega_pdr()
    return CFA, PDR, spacer


@app.function
def para_cfa(S, CFA):
    nomes = [S.get_var_name(i) for i in range(len(S.pre_vars()))]
    X = [z3.Int(n) for n in nomes]
    Xp = [z3.Int(n + "'") for n in nomes]

    def bool_para_int(f):
        pares = [(b, v == 1) for b, v in zip(S.pre_vars() + S.post_vars(), X + Xp)]
        return z3.substitute(f, *pares)

    dominio = z3.And(*[z3.And(0 <= v, v <= 1) for v in Xp])
    igual = z3.And(*[vp == v for v, vp in zip(X, Xp)])

    init = z3.And(bool_para_int(S.to_post(S.Init)), dominio)
    trans = z3.And(bool_para_int(S.Tr), dominio)
    # o ramo do -> error também escreve em X' (via igual), pelo que leva domínio
    erro = z3.And(bool_para_int(S.to_post(S.Bad)), igual, dominio)

    ramos = {("system", "do"): init,
             ("do", "do"): trans,
             ("do", "error"): erro}
    return CFA(nomes, ramos, f"anel N={S.N} regenera={S.regenera}")


@app.cell
def _(CFA, PDR):
    # invariante extraído do PDR para N = 2, convertido para booleanos
    _out, _w = pdr_validado(2, False, CFA, PDR)
    print(_out)
    print("invariante (booleanos, simplificado):")
    print(z3.simplify(int_para_bool(anel(2, False), _w["do"])))


@app.function
def int_para_bool(S, f):
    nomes = [S.get_var_name(i) for i in range(len(S.pre_vars()))]
    pares = [(z3.Int(n), z3.If(b, z3.IntVal(1), z3.IntVal(0)))
             for n, b in zip(nomes, S.pre_vars())]
    return z3.substitute(f, *pares)


@app.function
def n_lemas(f):
    f = z3.simplify(f)
    return len(f.children()) if z3.is_and(f) else 1


@app.function
def cobre_acessiveis(S, N, regenera, inv):
    for e in acessiveis(N, regenera):
        s = z3.Solver()
        s.add(estado_para_z3(S, e), z3.Not(inv))
        if s.check() != z3.unsat:
            return False
    return True


@app.function
def pdr_validado(N, regenera, CFA, PDR, max_N=15, max_passos=3000):
    S = anel(N, regenera)
    cfa = para_cfa(S, CFA)
    pdr = PDR(cfa, max_N=max_N, max_passos=max_passos)
    t0 = time.time()
    resultado, w = pdr.resolve()
    tempo = time.time() - t0
    out = {"N": N, "regenera": regenera, "resultado": resultado,
           "frames": pdr.N, "obrigacoes": pdr.passos, "tempo": round(tempo, 2)}
    if resultado == "sat":
        inv = int_para_bool(S, w["do"])
        out["lemas"] = n_lemas(w["do"])
        out["e_invariante"] = e_invariante(S, inv)
        out["cobre_acessiveis"] = cobre_acessiveis(S, N, regenera, inv)
    elif resultado == "unsat":
        out["comprimento"] = len(w) - 3   # caminho = system, do..., error
    return out, w


@app.function
def verifica_pdr(Ns, CFA, PDR):
    for N in Ns:
        out, _ = pdr_validado(N, False, CFA, PDR)
        assert (out["resultado"] == "sat" and out["e_invariante"] == (True, True, True)
                and out["cobre_acessiveis"]), out
        out, _ = pdr_validado(N, True, CFA, PDR)
        assert out["resultado"] == "unsat" and out["comprimento"] == distancia_erro(N, True), out
    return "ok"


@app.cell
def _(CFA, PDR):
    pdr_validado(2, False, CFA, PDR)[0]


@app.cell
def _(CFA, PDR):
    pdr_validado(2, True, CFA, PDR)[0]


@app.cell
def _(CFA, PDR):
    verifica_pdr((2, 3), CFA, PDR)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Interpolantes e invariantes

    O algoritmo da 1ª parte do Capítulo 4 mantém um majorante $R$, uma
    sobre-aproximação dos estados acessíveis, e fá-lo crescer por
    interpolantes de Craig. Como $R \land \mathsf{T}$ e o erro (desdobrado
    $k$ passos) são insatisfatíveis, o interpolante $I$ que o Spacer devolve
    via CHCs satisfaz $\mathsf{post}(R) \subseteq I$ e
    $I \land \mathsf{E}' \equiv \bot$.

    Em cada nível: se $R$ chega ao erro, o sinal é confirmado por BMC sobre o
    SFOTS; traço real dá `unsafe`, com o par $(n, m)$ (o nível em que o sinal
    surgiu e o comprimento do traço). Se o novo majorante já está contido em
    $R$, estabilizou: é invariante indutivo e devolve-se `safe`.

    Duas opções que se mostraram necessárias:

    1. o interpolante de $(R \land \mathsf{T},\ \mathsf{E}')$ é fraco, porque
       só exclui o erro em si; interpola-se antes contra o erro desdobrado
       em $k_{itp}$ passos, o que exclui também os estados a poucos passos
       dele. Sem isto o majorante acumula lixo e não converge;
    2. quando o sinal de erro é espúrio, excisa-se de $R$ o fecho para trás
       dos estados que chegam ao erro (excisão estável: a pós-imagem de quem
       não chega ao erro nunca chega) e passam-se a usar pós-imagens exatas.
       O fecho para trás e as pós-imagens calculam-se simbolicamente, por
       eliminação de quantificadores sobre o SFOTS booleano
       (`z3.Tactic('qe')`). Só se o `qe` não devolver uma fórmula sem
       quantificadores é que se recorre à enumeração explícita de estados,
       limitada e que não escala ($2^{3N}$ estados). No caso seguro isto
       converge, desde que os limites não sejam esgotados; se algum for
       atingido, o resultado é `unknown`, não uma resposta.

    **O par $(n,m)$.** $n$ é o nível do majorante em que surge o sinal de
    erro e $m$ o comprimento do traço mais curto, encontrado por BMC, que o
    confirma. A decisão `unsafe` é tomada por esse BMC sobre o SFOTS; a
    interpolação só fornece o majorante em que o sinal aparece. Um sinal sem
    traço é espúrio e leva à excisão descrita acima.

    O Spacer só trabalha com inteiros, pelo que cada booleano é codificado
    por um inteiro em $\{0,1\}$, como na secção do PDR. Nota: o
    `free_arith_vars` do `CHC.py` devolve sempre o conjunto vazio (a recursão
    perde as variáveis acumuladas), pelo que aqui se usa uma versão
    corrigida; o `solve_horn` está replicado do mesmo ficheiro, porque as funções
    de células de um notebook marimo não são importáveis fora do kernel.
    """)


@app.function
def free_arith_vars(fml):
    seen, vars = set(), set()
    int_sort = z3.IntSort()

    def fv(seen, vars, f):
        if f in seen:
            return seen, vars
        seen = seen | {f}
        if f.sort().eq(int_sort) and f.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            vars = vars | {f}
        for ch in f.children():
            seen, vars = fv(seen, vars, ch)
        return seen, vars

    return fv(seen, vars, fml)[1]


@app.function
def solve_horn(chc, pp=False, q3=False, max_unfold=10, verbosity=0):
    z3.set_param(verbose=verbosity)
    s = z3.SolverFor('HORN')
    s.set('engine', 'spacer')
    s.set('spacer.order_children', 2)
    if not pp:
        s.set('xform.inline_eager', False)
        s.set('xform.inline_linear', False)
        s.set('xform.slice', False)
    if max_unfold > 0:
        s.set('spacer.max_level', max_unfold)
    if q3:
        s.set('spacer.ground_pobs', False)
        s.set('spacer.q3.use_qgen', True)
    s.add(chc)
    res = s.check()
    answer = None
    if res == z3.sat:
        answer = s.model()
    elif res == z3.unsat:
        answer = s.proof()
    return res, answer


@app.function
def interpolate(A, B):
    As = free_arith_vars(A)
    Bs = free_arith_vars(B)
    shared = sorted(As & Bs, key=lambda v: v.get_id())
    Itp = z3.Function('Itp', *[s.sort() for s in shared] + [z3.BoolSort()])
    left = z3.ForAll(list(As), z3.Implies(A, Itp(shared)))
    right = z3.ForAll(list(Bs), z3.Implies(Itp(shared), z3.Not(B)))
    res, ans = solve_horn([left, right])
    if res == z3.sat:
        return ans.eval(Itp(shared))
    return None


@app.function
def codifica_int(S):
    nomes = [S.get_var_name(i) for i in range(len(S.pre_vars()))]
    X = [z3.Int(n) for n in nomes]
    Xp = [z3.Int(n + "'") for n in nomes]

    def bool_para_int(f):
        pares = [(b, v == 1) for b, v in zip(S.pre_vars() + S.post_vars(), X + Xp)]
        return z3.substitute(f, *pares)

    def dom(vs):
        return z3.And(*[z3.And(0 <= v, v <= 1) for v in vs])

    Init = z3.And(bool_para_int(S.Init), dom(X))
    Tr = z3.And(bool_para_int(S.Tr), dom(Xp))
    Bad = z3.And(bool_para_int(S.Bad), dom(X))
    return X, Xp, Init, Tr, Bad


@app.function
def renomeia(f, de, para):
    return z3.substitute(f, *zip(de, para))


@app.function
def cubo_int(tup, vars):
    return z3.And(*[(v == 1) if b else (v == 0) for v, b in zip(vars, tup)])


@app.function
def estado_int(modelo, vars):
    return tuple(modelo.eval(v, model_completion=True).as_long() == 1
                 for v in vars)


@app.function
def imagem_exata(A, alvo, max_estados=8192):
    s = z3.Solver()
    s.add(A)
    vals = []
    while s.check() == z3.sat:
        m = s.model()
        c = cubo_int(estado_int(m, alvo), alvo)
        vals.append(c)
        s.add(z3.Not(c))
        if len(vals) > max_estados:
            return None
    return z3.Or(*vals) if vals else z3.BoolVal(False)


@app.function
def tem_quantificador(f):
    vistos, pilha = set(), [f]
    while pilha:
        g = pilha.pop()
        if g.get_id() in vistos:
            continue
        vistos.add(g.get_id())
        if z3.is_quantifier(g):
            return True
        pilha.extend(g.children())
    return False


@app.function
def imagem_qe(S, R, alvo):
    try:
        Rb = int_para_bool(S, R)
        f = z3.Exists(S.pre_vars(), z3.And(Rb, S.Tr))
        g = z3.simplify(z3.Tactic('qe')(f).as_expr())
        if tem_quantificador(g):
            return None
        return z3.substitute(g, *[(b, v == 1) for b, v in zip(S.post_vars(), alvo)])
    except z3.Z3Exception:
        return None


@app.function
def imagem(S, R, A, alvo):
    I = imagem_qe(S, R, alvo)
    if I is None:
        return imagem_exata(A, alvo)
    dom = z3.And(*[z3.And(0 <= v, v <= 1) for v in alvo])
    return z3.simplify(z3.And(I, dom))


@app.function
def maus_alcancaveis_qe(S, X, max_iter=64):
    try:
        pares = list(zip(S.pre_vars(), S.post_vars()))
        W = S.Bad
        for _ in range(max_iter):
            Wp = z3.substitute(W, *pares)
            pre = z3.simplify(z3.Tactic('qe')(
                z3.Exists(S.post_vars(), z3.And(S.Tr, Wp))).as_expr())
            if tem_quantificador(pre):
                return None
            s = z3.Solver()
            s.add(pre, z3.Not(W))
            r = s.check()
            if r == z3.unsat:
                return z3.substitute(W, *[(b, v == 1)
                                          for b, v in zip(S.pre_vars(), X)])
            if r != z3.sat:
                return None
            W = z3.simplify(z3.Or(W, pre))
        return None
    except z3.Z3Exception:
        return None


@app.function
def bmc_int(S, X, Xp, Init, Tr, Bad, K):
    nomes = [v.decl().name() for v in X]
    for k in range(K + 1):
        Es = [list(X)] + [[z3.Int(f"{n}_{i}") for n in nomes]
                          for i in range(1, k + 1)]
        s = z3.Solver()
        s.add(Init)
        for i in range(k):
            s.add(z3.substitute(Tr, *zip(X, Es[i]), *zip(Xp, Es[i + 1])))
        s.add(z3.substitute(Bad, *zip(X, Es[k])))
        if s.check() == z3.sat:
            return k
    return None


@app.function
def maus_alcancaveis(X, Xp, Tr, Bad, cap=20000):
    def enumera(fml, vars):
        s = z3.Solver()
        s.add(fml)
        out = []
        while s.check() == z3.sat:
            m = s.model()
            est = estado_int(m, vars)
            out.append(est)
            s.add(z3.Not(cubo_int(est, vars)))
            if len(out) > cap:
                return None
        return out

    inicial = enumera(Bad, X)
    if inicial is None:
        return None
    W = set(inicial)
    domX = z3.And(*[z3.And(0 <= v, v <= 1) for v in X])
    while True:
        alvo = z3.Or(*[cubo_int(e, Xp) for e in W]) if W else z3.BoolVal(False)
        novos = enumera(z3.And(Tr, alvo, domX), X)
        if novos is None:
            return None
        delta = {e for e in novos if e not in W}
        if not delta:
            return z3.Or(*[cubo_int(e, X) for e in W])
        W |= delta


@app.function
def estado_inicial_em(J, Init):
    s = z3.Solver()
    s.add(Init, J)
    return s.check() == z3.sat


@app.function
def itp_mc_int(S, K=20, k_itp=2, k_sig=3, max_n=100):
    X, Xp, Init, Tr, Bad = codifica_int(S)
    nomes = [v.decl().name() for v in X]
    domf = z3.And(*[z3.And(0 <= v, v <= 1) for v in Xp])

    def Bad_em(vs):
        return z3.substitute(Bad, *zip(X, vs))

    def alcancam_erro(vs, k):
        termos = []
        for j in range(k + 1):
            t = Bad_em(vs[j])
            for i in range(j):
                t = z3.And(t, z3.substitute(Tr, *zip(X, vs[i]),
                                            *zip(Xp, vs[i + 1])))
            termos.append(t)
        return z3.Or(*termos)

    def cadeia(k):
        vs = [list(Xp)] + [[z3.Int(f"{n}_{j}_{k}") for n in nomes]
                           for j in range(1, k + 1)]
        return vs, alcancam_erro(vs, k)

    vs_i, Bd = cadeia(k_itp)      # desdobramento curto: para os interpolantes
    vs_s, Bs = cadeia(k_sig)      # desdobramento longo: para o sinal de erro

    J = None         # estados que chegam ao erro (calculado à primeira excisão)
    R = Init         # majorante, sobre X
    exato = False    # depois do primeiro sinal espúrio, majorantes exatos
    for n in range(max_n):
        A = z3.And(R, z3.substitute(Tr, *zip(Xp, vs_i[0])))
        if not exato:
            s = z3.Solver()
            s.add(z3.And(R, z3.substitute(Tr, *zip(Xp, vs_s[0]))), Bs)
            if s.check() == z3.sat:
                m = bmc_int(S, X, Xp, Init, Tr, Bad, K)
                if m is not None:
                    return "unsafe", (n, m)
                # sinal espúrio: excisa os estados que chegam ao erro
                if J is None:
                    J = maus_alcancaveis_qe(S, X)
                    if J is None:        # qe não resolveu: enumeração explícita
                        J = maus_alcancaveis(X, Xp, Tr, Bad)
                    if J is None:
                        return "unknown", None
                if estado_inicial_em(J, Init):
                    return "unknown", None   # erro acessível para além de K
                R = z3.simplify(z3.And(R, z3.Not(J)))
                exato = True
                A = z3.And(R, z3.substitute(Tr, *zip(Xp, vs_i[0])))
        if exato:
            I = imagem(S, R, A, vs_i[0])
            if I is None:
                return "unknown", None
        else:
            itp = interpolate(A, Bd)
            if itp is None:
                I = imagem(S, R, A, vs_i[0])
                if I is None:
                    return "unknown", None
            else:
                I = z3.simplify(z3.And(itp, domf))
        Ipre = renomeia(I, vs_i[0], X)
        s = z3.Solver()
        s.add(Ipre, z3.Not(R))
        if s.check() == z3.unsat:
            s2 = z3.Solver()
            s2.add(R, Bad)
            s3 = z3.Solver()
            s3.add(Init, z3.Not(R))
            if s2.check() == z3.unsat and s3.check() == z3.unsat:
                return "safe", (R, n)
            return "unknown", None
        R = z3.simplify(z3.Or(R, Ipre))
    return "unknown", None


@app.function
def itp_mc(S, K=20, k_itp=2, k_sig=3, max_n=100):
    r, x = itp_mc_int(S, K=K, k_itp=k_itp, k_sig=k_sig, max_n=max_n)
    if r == "safe":
        return r, z3.simplify(int_para_bool(S, x[0]))
    return r, x


@app.function
def verifica_itp(Ns, K=20):
    for N in Ns:
        S = anel(N, False)
        r, inv = itp_mc(S, K=K)
        assert r == "safe", (N, r)
        assert e_invariante(S, inv) == (True, True, True), N
        assert cobre_acessiveis(S, N, False, inv), N
        r, x = itp_mc(anel(N, True), K=K)
        assert r == "unsafe" and x[1] == distancia_erro(N, True), (N, r, x)
    return "ok"


@app.cell
def _():
    verifica_itp((2, 3))


@app.cell
def _():
    _, inv3 = itp_mc(anel(3, False))
    disj = len(z3.simplify(inv3).children()) if z3.is_or(z3.simplify(inv3)) else 1
    if disj <= 10:
        print(z3.simplify(inv3))
    else:
        print(f"invariante com {disj} disjuntos: a enumeração dos estados "
              "acessíveis, porque o interpolante inicial era fraco e o "
              f"algoritmo refinou. primeiros disjuntos:\n"
              f"{str(z3.simplify(inv3))[:600]} ...")


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O `verifica_itp` confirma os três testes de `e_invariante`, que o
    invariante cobre os estados acessíveis e que, na variante com regeneração,
    $m$ é o comprimento do traço mais curto, o mesmo que o BMC da alínea 4
    encontra. A forma do invariante (uma disjunção curta ou a enumeração dos
    estados acessíveis, quando foi preciso refinar) é a que a célula acima
    imprime para $N=3$; em qualquer dos casos é indutivo, e o que muda é a
    dimensão.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Comparação (alínea 5)

    Por defeito correm-se $N = 2, 3$ com os três algoritmos, nas duas
    variantes; $N=4$ mede-se à parte, com o botão abaixo da tabela (é lento).
    Colunas:

    - `iterações`: frames e obrigações no PDR; nível $n$ do majorante (e o
      par $(n,m)$ nos casos inseguros) no algoritmo de interpolantes; o
      Spacer não expõe contador.
    - `dim. nativa`: lemas (PDR), disjuntos (interpolantes) ou literais do
      predicado do local de trabalho (Spacer). Só se compara dentro de cada
      algoritmo.
    - `literais`: número de literais do invariante convertido para
      booleanos e simplificado, a mesma medida para os três.
    - `inv. verificado`: o invariante passa os três testes de `e_invariante`.

    Os cronómetros medem a tradução para CFA/CHC mais a resolução, sem a
    construção do SFOTS nem a verificação do invariante. `compara` verifica
    que os resultados decididos coincidem entre si e com a pesquisa em
    largura, e que todos os invariantes são verificados; um `unknown`
    (limite de tempo ou de iterações) fica registado na tabela em vez de
    abortar a comparação.
    """)


@app.function
def n_literais(f):
    f = z3.simplify(f)
    if z3.is_true(f) or z3.is_false(f):
        return 0
    if not f.children():
        return 1
    if z3.is_and(f) or z3.is_or(f) or z3.is_not(f):
        return sum(n_literais(c) for c in f.children())
    return 1


@app.function
def normaliza_resultado(r):
    return {"sat": "seguro", "safe": "seguro",
            "unsat": "inseguro", "unsafe": "inseguro"}.get(r, r)


@app.function
def invariante_bool(S, f_int):
    inv = z3.simplify(int_para_bool(S, f_int))
    ok = e_invariante(S, inv) == (True, True, True)
    return inv, ok, n_literais(inv)


@app.function
def linha_pdr(N, regenera, CFA, PDR, max_N=15, max_passos=3000):
    S = anel(N, regenera)
    t0 = time.time()
    cfa = para_cfa(S, CFA)
    pdr = PDR(cfa, max_N=max_N, max_passos=max_passos)
    resultado, w = pdr.resolve()
    dt = time.time() - t0
    nativa = ok = lit = None
    if resultado == "sat":
        _, ok, lit = invariante_bool(S, w["do"])
        nativa = n_lemas(w["do"])
    return {"algoritmo": "PDR", "N": N, "regenera": regenera,
            "resultado": resultado, "tempo (s)": round(dt, 2),
            "iterações": f"{pdr.N} frames, {pdr.passos} obrigações",
            "dim. nativa": nativa, "literais": lit, "inv. verificado": ok}


@app.function
def linha_itp(N, regenera, K=20):
    S = anel(N, regenera)
    t0 = time.time()
    r, x = itp_mc_int(S, K=K)
    dt = time.time() - t0
    nativa = ok = lit = it = None
    if r == "safe":
        R, n = x
        inv, ok, lit = invariante_bool(S, R)
        nativa = len(inv.children()) if z3.is_or(inv) else 1
        it = f"n = {n}"
    elif r == "unsafe":
        it = f"(n, m) = ({x[0]}, {x[1]})"
    return {"algoritmo": "interpolantes", "N": N, "regenera": regenera,
            "resultado": r, "tempo (s)": round(dt, 2),
            "iterações": it, "dim. nativa": nativa, "literais": lit,
            "inv. verificado": ok}


@app.function
def linha_spacer(N, regenera, CFA, spacer, timeout_ms=120000):
    S = anel(N, regenera)
    t0 = time.time()
    cfa = para_cfa(S, CFA)
    res, inv = spacer(cfa, timeout_ms=timeout_ms)
    dt = time.time() - t0
    nativa = ok = lit = None
    if inv:
        _, ok, lit = invariante_bool(S, inv["do"])
        nativa = n_literais(inv["do"])
    return {"algoritmo": "Spacer", "N": N, "regenera": regenera,
            "resultado": res, "tempo (s)": round(dt, 2),
            "iterações": None, "dim. nativa": nativa, "literais": lit,
            "inv. verificado": ok}


@app.function
def compara(Ns, CFA, PDR, spacer, K=20, timeout_ms=120000):
    linhas = []
    for N in Ns:
        for reg in (False, True):
            linhas.append(linha_pdr(N, reg, CFA, PDR))
            linhas.append(linha_itp(N, reg, K=K))
            linhas.append(linha_spacer(N, reg, CFA, spacer, timeout_ms))
    for N in Ns:
        for reg in (False, True):
            decididos = {normaliza_resultado(l["resultado"]) for l in linhas
                         if l["N"] == N and l["regenera"] == reg} - {"unknown"}
            assert len(decididos) <= 1, (N, reg, decididos)
            if N <= 5 and decididos:
                esperado = "inseguro" if distancia_erro(N, reg) is not None else "seguro"
                assert decididos == {esperado}, (N, reg, decididos, esperado)
    assert all(l["inv. verificado"] in (None, True) for l in linhas), linhas
    return linhas


@app.cell
def _(CFA, PDR, spacer):
    linhas = compara((2, 3), CFA, PDR, spacer)
    mo.ui.table(linhas, selection=None)


@app.cell
def _():
    run4 = mo.ui.run_button(label="Medir N = 4 (lento: pode demorar vários minutos)")
    run4
    return (run4,)


@app.cell
def _(CFA, PDR, run4, spacer):
    mo.stop(not run4.value, mo.md("_Carrega no botão para medir $N=4$._"))
    mo.ui.table(compara((4,), CFA, PDR, spacer, timeout_ms=600000), selection=None)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Leitura da tabela e limites

    Os valores de tempo, iterações e dimensão são os da tabela acima, e os
    de $N=4$ os que o botão produzir. O limite da comparação é o menor $N$
    para o qual algum algoritmo deixa de responder num tempo razoável (uma
    linha `unknown` ou um tempo de minutos). O PDR didático e o algoritmo de
    interpolantes são os candidatos, porque o PDR de `pdr_lia.py` é
    didático e o algoritmo de interpolantes recorre à enumeração explícita
    quando o `qe` não resolve. Regista aqui esse $N$ depois de medir.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Utilização de IA

    Usei o ChatGPT como apoio na revisão deste trabalho.
    A versão preliminar do notebook, com as alíneas 1 a 5, foi escrita por mim. O ChatGPT:

    - reviu o trabalho parte a parte (SFOTS, k-indução, tradução para CHC, PDR e
      comparação) e não encontrou erros conceptuais nos algoritmos; apontou sobretudo
      questões de rigor na validação e na apresentação: validar as transições e as
      etiquetas dos traços, garantir a unicidade dos testemunhos, um domínio em falta
      na tradução para CFA, um bug na excisão dos estados que chegam ao erro, o
      tratamento honesto da terminação dentro dos limites e, na comparação, o perímetro
      dos cronómetros, o significado das medidas de dimensão e a rejeição de resultados
      desconhecidos;
    - propôs as correções correspondentes que apliquei, a execução
      e a validação final do notebook são minhas.

    [Conversa completa](https://chatgpt.com/share/6b171a28-b57c-83ed-b99f-02dd42e56e98)
    """)


if __name__ == "__main__":
    app.run()
