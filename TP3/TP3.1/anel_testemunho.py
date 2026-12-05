# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import sys
    import z3
    from z3 import (And, Or, Not, Solver, Bool, BoolSort,
                    substitute, is_true, sat)
    from CHC import Ts, HtmlStr
    import time
    from pdr_lia import app as pdr_app


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Vamos começar a construção do SFOTS proposicional com a classe definida para CHC definida na aula.

    #Construção do SFOTS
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
    """Tudo o que a regra não altera fica igual (v_out == v)."""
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
    """Dicionário nome -> função. Tem de ser criado dentro de uma função
    para ser visível a partir de outras @app.function."""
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
    """Preenche S.casos com (regra, i, formula) e define S.Tr como o Or deles."""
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
    """Fórmula do caso (regra, processo i); útil para testes e para o BMC."""
    return next(f for r, j, f in S.casos if r == regra and j == i)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Referência Independente
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Lista de Tuplos (Bool, Bool, Bool) que representam wi, ci, ti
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
def sucessores(estado, N, regenera):
    resultado = []
    for i in range(N):
        j = (i + 1) % N
        wi, ci, ti = estado[i]
        wil,cil,til = estado[j]
        inativo = (not wi) and (not ci)
        
        if inativo: # pedir
            resultado.append(troca(estado, {i: (True, ci, ti)}))
        if wi and ti: #entrar
            resultado.append(troca(estado, {i: (False,True,ti)}))
        if ci: #sair
            resultado.append(troca(estado, {i: (wi,False,False), j: (wil,cil,True)}))
        if inativo and ti: #passar
            resultado.append(troca(estado, {i: (wi,ci,False), j: (wil,cil,True)}))
        if regenera and (wi and not ti):
            resultado.append(troca(estado, {i: (wi,ci,True)}))
    return resultado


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
    A = acessiveis(N, regenera)
    post = S.post_vars()

    for e in A:
        s = Solver()
        s.add(estado_para_z3(S, e), S.Tr)
        obtidos = set()
        while s.check() == sat:
            m = s.model()
            obtidos.add(z3_para_estado(m,post))
            s.add(Or([v != m.eval(v, model_completion=True) for v in post]))
        esperados = esperados = set(sucessores(e, N, regenera))
        if obtidos != esperados:
            return e, obtidos - esperados, esperados - obtidos
    return True


@app.cell(disabled=True)
def _():
    for N in (2, 3):
        for reg in (False, True):
            print(N, reg, valida_tr(N, reg))


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # *K*-indução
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
    return kinduction_always(
        lambda i: S.copia(i),
        lambda X: S.inst(S.Init, X),
        lambda X, Y: S.inst(S.Tr, X, Y),
        lambda X: Not(S.inst(S.Bad, X)),
        k)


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
    imprime_tabela_kind((2, 3, 4), range(1, 11))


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
def verifica_kind(Ns, ks):
    for N in Ns:
        A = acessiveis(N, False)
        for k in ks:
            r, ce = k_inducao(anel(N), k)
            assert r != "caso base"
            if ce is not None:
                assert ce[0] not in A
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

    - com $N=2$, falha para $k=1,\dots,4$ e passa a partir de $k=5$;
    - com $N=3$, não passou em nenhum dos $k$ testados (de 1 a 59);
    - com $N=4$, falhou para todos os $k$ testados (de 1 a 15).

    Isto não prova que a $k$-indução nunca funcione para $N\ge 3$, só que não funcionou
    até onde testámos.

    **Porque falha.** O passo indutivo não parte de $\mathsf{I}$. Pede que
    $k$ estados consecutivos satisfaçam $P$ e pergunta se o seguinte também a satisfaz, mas o primeiro
    estado é *arbitrário*, não precisa de ser acessível. Se existir um estado que satisfaz $P$,
    não é acessível e leva a um erro em $k$ passos, o passo falha, mesmo com o sistema seguro.

    **Os contra-exemplos.** Para $N=2$ e $k=1$ o solver devolve:

    | passo | estado |
    |---|---|
    | 0 | `P0[wt]  P1[c]` |
    | 1 | `P0[ct]  P1[c]` |

    No estado 0, o processo $P_1$ está na secção crítica **sem ter o testemunho**. Tem só um
    testemunho, mas viola um facto que o protocolo garante: *quem está na secção crítica tem o
    testemunho*. A regra **entrar** exige o testemunho para entrar, mas nenhuma regra proíbe
    um estado que já *comece* com $c_1$ verdadeiro e $t_1$ falso.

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
    for a, b in zip(estados, estados[1:]):
        if b not in sucessores(a, N, regenera):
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
    # PDR
    """)


@app.function
def carrega_pdr():
    _, defs = pdr_app.run()
    return defs["CFA"], defs["PDR"], defs["e_modelo"]


@app.cell
def _():
    CFA, PDR, e_modelo = carrega_pdr()
    return CFA, PDR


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
    erro = z3.And(bool_para_int(S.to_post(S.Bad)), igual)

    ramos = {("system", "do"): init,
             ("do", "do"): trans,
             ("do", "error"): erro}
    return CFA(nomes, ramos, f"anel N={S.N} regenera={S.regenera}")


@app.function
def corre_pdr(N, regenera, CFA, PDR, max_N=15, max_passos=2000):
    S = anel(N, regenera)
    cfa = para_cfa(S, CFA)
    pdr = PDR(cfa, max_N=max_N, max_passos=max_passos)
    t0 = time.time()
    resultado, testemunha = pdr.resolve()
    return S, cfa, pdr, resultado, testemunha, time.time() - t0


@app.cell
def _(CFA, PDR):
    S2, cfa2, pdr2, r2, w2, t2 = corre_pdr(2, False, CFA, PDR)
    r2, pdr2.N, pdr2.passos, round(t2, 2)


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


if __name__ == "__main__":
    app.run()
