# /// script
# dependencies = ["marimo", "pysmt", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    from pysmt.shortcuts import (Symbol, Int, Real, And, Or, Not, Equals,
                                 Implies, Ite, Solver)
    from pysmt.typing import INT, REAL
    from pysmt.constants import Fraction
    from pancreas_automato import app as app_automato

    # Modos (o pySMT não tem enumerados, usamos inteiros)
    SUSP, BASAL, BOLUS, ALARME = Int(0), Int(1), Int(2), Int(-1)
    NOMES = {0: "SUSP", 1: "BASAL", 2: "BOLUS", -1: "ALARME"}

    # Parâmetros do enunciado, como strings para virarem racionais exatos
    P0 = dict(D="10", a="0.02", b="0.05", ub="1", uB="3", rmax="1.2",
              Ls="90", TB="30", TS="30")


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # TP4 — Exercício 1: Pâncreas artificial

    **Resumo do sistema.** A cada $\Delta=10$ min o controlador lê o sensor e
    escolhe a infusão $u$ conforme o modo. A glicose $G$ sobe com a entrada
    $r\in[0,r_{max}]$ (não determinista) e desce com a insulina ativa $I$;
    $I$ sobe com a infusão e decai à taxa $b$. A **glicose prevista**
    $G_p = G-\frac{a}{b}I$ é o valor para onde $G$ tende se a infusão parar.
    O $L_s$ é o limiar de suspensão: uma **margem de segurança** entre o
    valor onde o controlador reage ($G_p<L_s$) e o limite clínico $G\ge 70$.
    A alínea 6 quantifica quanta margem é preciso ter.

    **Convenção da codificação.** Cada estado tem `m, G, I, t, r`; o `r` de
    um estado é a entrada usada no passo que **parte** desse estado. Há dois
    tipos de transição:

    - **não temporizada** (instantânea): muda o modo, $G$ e $I$ ficam iguais,
      só é permitida se a guarda for verdadeira no estado de partida;
    - **temporizada**: um passo de Euler, o modo fica igual. Só é permitida
      se **nenhuma** guarda estiver ativa no estado de partida (**urgência**).
    """)


@app.cell(hide_code=True)
async def _():
    resultado = await app_automato.embed()
    resultado.output


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alíneas 1 e 2 — O FOTS (`cria_modelo`)

    `cria_modelo(P)` recebe os parâmetros num dicionário (strings, para
    construir `Real(Fraction("0.02"))` e nunca `Real(0.02)`) e devolve um
    dicionário com:

    | chave | conteúdo |
    |---|---|
    | `declare(i)` | cópia $i$ das variáveis de estado $\mathsf{X}_i$ (o `X` do enunciado) |
    | `init(s)` | predicado inicial $\mathsf{I}$ |
    | `trans(s, s2)` | $\mathsf{T}$ = não temporizadas $\lor$ temporizada |
    | `guarda_ativa(s)` | alguma transição discreta está habilitada em `s` |
    | `valido(s)` | restrições de "sanidade" de um estado arbitrário |

    **Urgência.** `guarda_ativa(s)` é a disjunção das guardas de todas as
    transições discretas; a transição temporizada exige `Not(guarda_ativa(s))`.
    Por construção nenhum passo de Euler parte de um estado com guarda ativa.

    **Estados arbitrários.** Na indução (alínea 4) o solver parte de estados
    que não vêm de `init`, por isso `valido` garante o que é "lixo por
    construção": $r\in[0,r_{max}]$, modo $\in\{-1,0,1,2\}$, $t\ge0$, $I\ge0$.
    Não substitui o invariante.

    **ALARME absorvente.** Em ALARME só há um *self-loop*, para que os traços
    sejam sempre extensíveis.
    """)


@app.function
def cria_modelo(P):
    R = lambda x: Real(Fraction(str(x)))
    D, a, b = R(P["D"]), R(P["a"]), R(P["b"])
    ub, uB, rmax = R(P["ub"]), R(P["uB"]), R(P["rmax"])
    Ls, TB, TS = R(P["Ls"]), R(P["TB"]), R(P["TS"])
    ab = Real(Fraction(str(P["a"])) / Fraction(str(P["b"])))  # a/b exato

    def declare(i):
        return dict(m=Symbol(f"m@{i}", INT), G=Symbol(f"G@{i}", REAL),
                    I=Symbol(f"I@{i}", REAL), t=Symbol(f"t@{i}", REAL),
                    r=Symbol(f"r@{i}", REAL))

    def Gp(s):
        return s["G"] - ab * s["I"]

    def alarme(s):
        return Or(s["G"] < R(50), s["G"] > R(300))

    def dom_r(s):
        return And(s["r"] >= R(0), s["r"] <= rmax)

    def em(s, modo):
        return Equals(s["m"], modo)

    def valido(s):
        return And(dom_r(s), s["m"] >= ALARME, s["m"] <= BOLUS,
                   s["t"] >= R(0), s["I"] >= R(0))

    def init(s):
        return And(em(s, BASAL), Equals(s["t"], R(0)),
                   s["G"] >= R(100), s["G"] <= R(180),
                   s["I"] >= R(0), s["I"] <= R(20), dom_r(s))

    # (modo origem, modo destino, guarda, reset de t?)
    def discretas(s):
        return [
            (BASAL, SUSP,   Gp(s) < Ls,                         True),
            (BASAL, BOLUS,  And(s["G"] > R(180), Gp(s) >= Ls),  True),
            (BOLUS, SUSP,   Gp(s) < Ls,                         True),
            (BOLUS, BASAL,  Or(s["t"] >= TB, s["G"] <= R(140)), False),
            (SUSP,  BASAL,  And(s["G"] > R(100), s["t"] >= TS), False),
            (BASAL, ALARME, alarme(s),                          False),
            (BOLUS, ALARME, alarme(s),                          False),
            (SUSP,  ALARME, alarme(s),                          False),
        ]

    def guarda_ativa(s):
        return Or([And(em(s, de), g) for (de, _, g, _) in discretas(s)])

    def nao_temp(s, s2):
        ts = []
        for (de, para, g, reset) in discretas(s):
            ts.append(And(em(s, de), g, em(s2, para),
                          Equals(s2["G"], s["G"]), Equals(s2["I"], s["I"]),
                          Equals(s2["t"], R(0) if reset else s["t"]),
                          dom_r(s2)))
        ts.append(And(em(s, ALARME), em(s2, ALARME),
                      Equals(s2["G"], s["G"]), Equals(s2["I"], s["I"]),
                      Equals(s2["t"], s["t"]), dom_r(s2)))
        return Or(ts)

    def temp(s, s2):
        u = Ite(em(s, BASAL), ub, Ite(em(s, BOLUS), uB, R(0)))
        return And(Not(em(s, ALARME)), Not(guarda_ativa(s)),  # urgência
                   Equals(s2["m"], s["m"]),
                   Equals(s2["G"], s["G"] + D * (s["r"] - a * s["I"])),
                   Equals(s2["I"], s["I"] + D * (u - b * s["I"])),
                   Equals(s2["t"], s["t"] + D),
                   dom_r(s2))

    def trans(s, s2):
        return Or(nao_temp(s, s2), temp(s, s2))

    return dict(declare=declare, init=init, trans=trans, nao_temp=nao_temp,
                temp=temp, guarda_ativa=guarda_ativa, valido=valido, Gp=Gp,
                D=Fraction(str(P["D"])), P=P)


@app.cell
def _():
    M = cria_modelo(P0)
    return (M,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Teste à mão (instantâneo).** $G=190$, $I=10$, BASAL, $t=0$, $r=0$.
    A guarda $G>180\land G_p\ge L_s$ está ativa ($G_p=186$), logo o único
    passo possível é BASAL→BOLUS (sem avançar o tempo). Depois, em BOLUS,
    nenhuma guarda está ativa e o Euler dá
    $G=190+10(0-0{,}02\cdot10)=188$, $I=10+10(3-0{,}5)=35$, $t=10$.
    """)


@app.cell
def _(M):
    _s0, _s1, _s2 = M["declare"](0), M["declare"](1), M["declare"](2)
    _fixa = And(Equals(_s0["m"], BASAL), Equals(_s0["G"], Real(190)),
                Equals(_s0["I"], Real(10)), Equals(_s0["t"], Real(0)),
                Equals(_s0["r"], Real(0)), Equals(_s1["r"], Real(0)))
    with Solver(name="z3") as _sv:
        _sv.add_assertion(And(_fixa, M["trans"](_s0, _s1),
                              M["trans"](_s1, _s2)))
        _ok = _sv.solve()
        _vals = [{k: _sv.get_py_value(v) for k, v in _s.items()}
                 for _s in (_s0, _s1, _s2)] if _ok else None
    mo.md(f"satisfazível: **{_ok}**\n\n```\n"
          + ("\n".join(str({k: str(v) for k, v in e.items()}) for e in _vals)
             if _vals else "")
          + "\n```")


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 3 — BMC (`bmc`)

    `bmc` é o `bmc_always` das fichas, adaptado ao modelo: para cada
    $k=0,1,\dots,K$ cria os estados $\mathsf{X}_0..\mathsf{X}_k$, afirma
    $\mathsf{I}(\mathsf{X}_0)$, a cadeia $\mathsf{T}(\mathsf{X}_i,\mathsf{X}_{i+1})$ e
    $\bigvee_i\lnot prop(\mathsf{X}_i)$. Devolve o primeiro `(k, traço)`
    satisfazível ou `None`. É **não incremental** (um solver novo por $k$),
    como na ficha, o que é simples e chega para $K=20$.

    As duas propriedades são verificadas em separado, para saber logo qual
    falha: `sem_hipo` ($G\ge70$) e `sem_alarme` ($m\ne$ ALARME).
    """)


@app.function
def sem_hipo(s):
    return s["G"] >= Real(Fraction("70"))


@app.function
def sem_alarme(s):
    return Not(Equals(s["m"], ALARME))


@app.function
def bmc(modelo, prop, K):
    declare, init, trans = modelo["declare"], modelo["init"], modelo["trans"]
    for k in range(K + 1):
        with Solver(name="z3") as s:
            est = [declare(i) for i in range(k + 1)]
            s.add_assertion(init(est[0]))
            for i in range(k):
                s.add_assertion(trans(est[i], est[i + 1]))
            s.add_assertion(Or([Not(prop(e)) for e in est]))
            if s.solve():
                traco = [{n: s.get_py_value(v) for n, v in e.items()}
                         for e in est]
                return k, traco
    return None


@app.function
def fmt_traco(traco):
    return "\n".join(
        f"{i:2d}  {NOMES[e['m']]:6s} G={float(e['G']):8.3f} "
        f"I={float(e['I']):8.3f} t={float(e['t']):5.1f} r={float(e['r']):.3f}"
        for i, e in enumerate(traco))


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Validação automática dos traços

    - `valida_traco` confirma que o traço é mesmo um traço do FOTS: o estado
      0 satisfaz `init` e cada par consecutivo satisfaz `trans` (fixando os
      valores concretos do traço e perguntando ao solver);
    - verifica que **nenhum passo temporizado parte de um estado com guarda
      ativa**. Um passo é temporizado quando o modo se mantém e $t$ avança
      exatamente $\Delta$ (os passos discretos mantêm $t$ ou põem-no a 0).

    O `r` do último estado não é usado por nenhum passo.
    """)


@app.function
def fixa(s, e):
    return And([Equals(s[n], Int(v) if n == "m" else Real(v))
                for n, v in e.items()])


@app.function
def procura(fs, ests):
    """Devolve valores de `ests` se `fs` for satisfazível, senão None."""
    with Solver(name="z3") as sv:
        for f in fs:
            sv.add_assertion(f)
        if sv.solve():
            return [{n: sv.get_py_value(v) for n, v in e.items()}
                    for e in ests]
    return None


@app.function
def valida_passos(modelo, traco):
    """Cada par satisfaz T e nenhum passo temporizado viola a urgência."""
    declare, trans = modelo["declare"], modelo["trans"]
    guarda_ativa, D = modelo["guarda_ativa"], modelo["D"]
    est = [declare(i) for i in range(len(traco))]
    passos_ok, urgencia_ok, n_temp = True, True, 0
    for i in range(len(traco) - 1):
        a, b = traco[i], traco[i + 1]
        passos_ok &= procura([trans(est[i], est[i + 1]),
                              fixa(est[i], a), fixa(est[i + 1], b)],
                             []) is not None
        if a["m"] == b["m"] and b["t"] - a["t"] == D:      # temporizada
            n_temp += 1
            urgencia_ok &= procura([guarda_ativa(est[i]),
                                    fixa(est[i], a)], []) is None
    return dict(passos_ok=passos_ok, urgencia_ok=urgencia_ok,
                n_temporizadas=n_temp)


@app.function
def valida_traco(modelo, traco):
    """`valida_passos` e, além disso, o estado 0 satisfaz `init`."""
    s0 = modelo["declare"](0)
    ok_init = procura([modelo["init"](s0), fixa(s0, traco[0])], []) is not None
    return dict(inicio_ok=ok_init, **valida_passos(modelo, traco))


@app.cell
def _():
    btn_bmc = mo.ui.run_button(label="▶ Correr BMC alínea 3 (K=20, demora)")
    btn_bmc
    return (btn_bmc,)


@app.cell
def _(M, btn_bmc):
    mo.stop(not btn_bmc.value,
            mo.md("*Clica no botão para correr o BMC da alínea 3.*"))
    _linhas = []
    for _p in (sem_hipo, sem_alarme):
        _res = bmc(M, _p, 20)
        if _res is not None:
            _v = valida_traco(M, _res[1])
            assert _v["inicio_ok"] and _v["passos_ok"] and _v["urgencia_ok"], _v
        _linhas.append(
            f"- `{_p.__name__}`: "
            + ("**sem violações até K=20**" if _res is None
               else f"**violada em k={_res[0]}**\n\n```\n"
                    f"{fmt_traco(_res[1])}\n```"))
    mo.md("\n".join(_linhas))


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Resultado esperado (com $L_s=90$):** `None` para as duas propriedades,
    isto é, em todos os traços com até 20 transições $G\ge70$ e o modo ALARME
    não é alcançado. Se aparecer um traço, é erro de modelação, não da
    propriedade. O BMC só dá garantias até $K=20$, não para qualquer número de
    passos, e é isso que motiva a alínea 4.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 4 — $k$-indução e invariante indutivo

    **$k$-indução.** Caso base: `bmc(modelo, prop, k-1)`, ou seja, nenhuma
    violação nos estados $0..k-1$ a partir de `init`. Passo indutivo: a partir
    de um estado **qualquer** (`valido`, sem `init`), se $s_0..s_{k-1}$
    satisfazem `prop` e há $k$ transições, $s_k$ também satisfaz.
    """)


@app.function
def k_inducao(modelo, prop, k):
    declare, trans, valido = (modelo[n] for n in ("declare", "trans", "valido"))
    base = bmc(modelo, prop, k - 1)
    est = [declare(i) for i in range(k + 1)]
    fs = [valido(est[0])]
    fs += [trans(est[i], est[i + 1]) for i in range(k)]
    fs += [prop(est[i]) for i in range(k)]
    fs += [Not(prop(est[k]))]
    ce = procura(fs, est)
    return dict(base=base, passo=ce is None, ce=ce)


@app.cell
def _():
    btn_kind = mo.ui.run_button(label="▶ Correr k-indução de G≥70 (k=1..4)")
    btn_kind
    return (btn_kind,)


@app.cell
def _(M, btn_kind):
    mo.stop(not btn_kind.value,
            mo.md("*Clica no botão para correr a k-indução.*"))
    _out = []
    for _k in range(1, 5):
        _r = k_inducao(M, sem_hipo, _k)
        assert _r["base"] is None and not _r["passo"]
        _v = valida_passos(M, _r["ce"])
        assert _v["passos_ok"] and _v["urgencia_ok"], _v
        _out.append(f"- k={_k}: caso base seguro = **{_r['base'] is None}**, "
                    f"passo indutivo = **{_r['passo']}**")
        if _r["ce"]:
            _out.append(f"\n```\n{fmt_traco(_r['ce'])}\n```\n")
    mo.md("\n".join(_out))


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Porque falha, para qualquer $k$.** O caso base passa, o passo indutivo
    não. Fixemos $k\ge1$ e, em SUSP com $r=0$, $t=0$ e $I_0=1$, seja
    $G_p = 70 - 0{,}6/2^k$. Como $G_p$ se mantém e $I$ é reduzida a metade em
    cada passo, $G_j = G_p + 0{,}4/2^j$. Logo $G_j\ge70$ para $j<k$ e $G_k<70$.
    Como $50\le G_j\le100$, nenhuma guarda está ativa e o tempo avança.
    Portanto há sempre um contraexemplo de indução. Este estado **não é
    alcançável**, porque tem $G_p<78$, mas $G\ge70$ não guarda essa informação.

    ### O invariante

    A chave é a glicose prevista. Num passo temporizado a conta é exata,
    porque os termos $a\Delta I$ se cancelam:

    $$G_p' = G' - \tfrac ab I' = G_p + \Delta\left(r - \tfrac ab u\right)$$

    - **SUSP** ($u=0$): $G_p'=G_p+\Delta r\ge G_p$, não desce.
    - **BASAL/BOLUS**: o passo só acontece com $G_p\ge L_s$ (urgência), e
      $G_p$ desce no máximo $\Delta\frac ab u$ (com $r=0$). Logo
      $G_p\ge c:=L_s-\Delta\frac ab u_B$ ($=78$) em todos os estados.
    - Como $I\ge0$, $G\ge G_p\ge c$. Com $c=78$: $G\ge70$ e $G\ge50$
      (sem alarme por hipoglicemia).
    - $I\in[0,I_{max}]$ com $I_{max}=u_B/b=60$, porque
      $I'=(1-b\Delta)I+\Delta u$ e $b\Delta=0{,}5<1$.

    Para excluir o ALARME é preciso também $G\le300$, que precisa de um
    majorante indutivo para $G$:

    - em **BASAL/BOLUS**, $W=G+\frac ab(I_{max}-I)$. Em BOLUS
      $W'\le W+\Delta(r_{max}-\frac ab u_B)=W$ (porque
      $r_{max}=1{,}2=\frac ab u_B$). Em BASAL só há passo com $G\le180$, e
      $W'\le W_B:=180+\frac ab I_{max}+\Delta(r_{max}-\frac ab u_b)=212$;
    - em **SUSP**, a glicose entra com $G<L_s+\frac ab I_{max}=114$ e cresce
      no máximo $r_{max}$ por minuto até $t<T_S+\Delta$; depois só há passos
      com $G\le100$, logo $G\le100+\Delta r_{max}=112$.

    O invariante `invariante(P)` é a conjunção de tudo isto, calculada a
    partir de `P` (assim muda sozinha na alínea 6).
    """)


@app.function
def invariante(P):
    F = lambda x: Fraction(str(x))
    D, a, b = F(P["D"]), F(P["a"]), F(P["b"])
    ub, uB, rmax = F(P["ub"]), F(P["uB"]), F(P["rmax"])
    Ls, TS = F(P["Ls"]), F(P["TS"])
    ab, Imax = a / b, uB / b
    c = Ls - D * ab * uB                  # limite inferior de Gp
    H = Ls + ab * Imax                    # G máximo à entrada em SUSP
    susp_cap = 100 + D * rmax             # G máximo em SUSP depois de TS
    WB = max(180 + ab * Imax + D * (rmax - ab * ub),
             H + rmax * (TS + D) + ab * Imax,
             susp_cap + ab * Imax)

    def inv(s):
        G, I, t, m = s["G"], s["I"], s["t"], s["m"]
        Gp_ = G - Real(ab) * I
        W = G + Real(ab) * (Real(Imax) - I)
        cedo = t < Real(TS + D)
        susp = And(Implies(cedo, G <= Real(H) + Real(rmax) * t),
                   Implies(Not(cedo), G <= Real(susp_cap)))
        em_susp = Equals(m, SUSP)
        return And(m >= SUSP, m <= BOLUS,           # exclui ALARME
                   I >= Real(0), I <= Real(Imax), t >= Real(0),
                   Gp_ >= Real(c),
                   Implies(em_susp, susp),
                   Implies(Not(em_susp), W <= Real(WB)))
    return inv


@app.function
def e_invariante(modelo, inv, prop):
    declare, init, trans, valido = (modelo[n] for n in
                                    ("declare", "init", "trans", "valido"))
    s, s2 = declare(0), declare(1)
    ce_i = procura([init(s), Not(inv(s))], [s])
    ce_p = procura([valido(s), inv(s), trans(s, s2), Not(inv(s2))], [s, s2])
    ce_q = procura([valido(s), inv(s), Not(prop(s))], [s])
    return dict(inicial=ce_i is None, indutivo=ce_p is None,
                implica_prop=ce_q is None,
                ce=dict(inicial=ce_i, indutivo=ce_p, implica_prop=ce_q))


@app.cell
def _(M):
    inv0 = invariante(P0)
    _lin = []
    for _p in (sem_hipo, sem_alarme):
        _r = e_invariante(M, inv0, _p)
        assert _r["inicial"] and _r["indutivo"] and _r["implica_prop"]
        _lin.append(f"- `{_p.__name__}`: I→inv = **{_r['inicial']}**, "
                    f"inv∧T→inv' = **{_r['indutivo']}**, "
                    f"inv→prop = **{_r['implica_prop']}**")
    mo.md("\n".join(_lin))
    return (inv0,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Resultado esperado:** as três condições são verdadeiras para as duas
    propriedades. São verificações de **um só passo** (uma consulta SMT cada),
    por isso são imediatas, ao contrário do BMC. Como o invariante é indutivo
    e implica as propriedades, estas valem para qualquer número de passos.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 5 — Vivacidade limitada

    Após a refeição: BOLUS, $G=210$, $I=0$, $t=0$, $r\le0{,}5$. A função
    procura o maior $k$ tal que existe um traço de $k$ transições com
    $G>180$ em **todos** os estados. Se existe para $k$ também existe para
    $k-1$ (prefixo), por isso basta aumentar $k$ até ficar insatisfazível.
    Conta depois as transições temporizadas desse traço.

    **Cálculo à mão** (pior caso: $r=0{,}5$ sempre, a glicose cai o mais
    devagar possível):

    | passo temporizado | $G$ | $I$ | $t$ |
    |---|---|---|---|
    | 0 | 210 | 0 | 0 |
    | 1 | 215 | 30 | 10 |
    | 2 | 214 | 45 | 20 |
    | 3 | 210 | 52,5 | 30 → BOLUS→BASAL→BOLUS, $t:=0$ |
    | 4 | 204,5 | 56,25 | 10 |
    | 5 | 198,25 | 58,125 | 20 |
    | 6 | 191,625 | 59,0625 | 30 → BOLUS→BASAL→BOLUS, $t:=0$ |
    | 7 | 184,8125 | 59,53 | 10 |
    | 8 | 177,9 | 59,77 | 20 |

    Aos 70 min ($7$ passos temporizados) ainda $G>180$; ao passo 8 já
    $G\le180$. Cada "$t=30$" gera 2 transições discretas (BOLUS→BASAL, pois
    $t\ge T_B$, e BASAL→BOLUS, pois $G>180$ e $G_p\ge L_s$, com reset de $t$),
    portanto o traço mais longo tem $7+4=11$ transições. A função deve
    confirmar $k=11$ com 7 temporizadas, isto é, **70 minutos** no pior caso.
    """)


@app.function
def vivacidade_limitada(modelo, Kmax=30):
    declare, trans, valido = (modelo[n] for n in ("declare", "trans", "valido"))
    D = modelo["D"]
    melhor = None
    for k in range(Kmax + 1):
        with Solver(name="z3") as sv:
            est = [declare(i) for i in range(k + 1)]
            e0 = est[0]
            sv.add_assertion(And(Equals(e0["m"], BOLUS),
                                 Equals(e0["G"], Real(210)),
                                 Equals(e0["I"], Real(0)),
                                 Equals(e0["t"], Real(0))))
            for i in range(k):
                sv.add_assertion(trans(est[i], est[i + 1]))
            for e in est:
                sv.add_assertion(And(valido(e), e["G"] > Real(180),
                                     e["r"] <= Real(Fraction("0.5"))))
            if not sv.solve():
                break
            melhor = [{n: sv.get_py_value(v) for n, v in e.items()}
                      for e in est]
    if melhor is None:
        return None
    n_temp = sum(1 for i in range(len(melhor) - 1)
                 if melhor[i]["m"] == melhor[i + 1]["m"]
                 and melhor[i + 1]["t"] - melhor[i]["t"] == D)
    return dict(k=len(melhor) - 1, temporizadas=n_temp,
                minutos=n_temp * D, traco=melhor)


@app.cell
def _():
    btn_viv = mo.ui.run_button(label="▶ Correr vivacidade limitada (alínea 5)")
    btn_viv
    return (btn_viv,)


@app.cell
def _(M, btn_viv):
    mo.stop(not btn_viv.value, mo.md("*Clica para correr a alínea 5.*"))
    _v = vivacidade_limitada(M)
    _c = valida_passos(M, _v["traco"])
    assert _c["passos_ok"] and _c["urgencia_ok"], _c
    _e = _v["traco"][0]
    assert (_e["m"], _e["G"], _e["I"], _e["t"]) == (2, 210, 0, 0)
    assert all(_x["G"] > 180 and 0 <= _x["r"] <= Fraction("0.5")
               for _x in _v["traco"])
    mo.md(f"k máximo = **{_v['k']}**, temporizadas = **{_v['temporizadas']}**, "
          f"tempo com G>180 = **{float(_v['minutos'])} min**\n\n```\n"
          f"{fmt_traco(_v['traco'])}\n```")


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 6 — $L_s=72$

    Só é preciso chamar `cria_modelo` com outro $L_s$. O invariante
    reconstruído com $L_s=72$ continua a ser indutivo, mas $c=72-12=60$ e
    deixa de implicar $G\ge70$. Ao mesmo tempo, o invariante de $L_s=90$
    (com $c=78$) já não é indutivo no modelo com $L_s=72$.
    """)


@app.cell
def _():
    P72 = {**P0, "Ls": "72"}
    M72 = cria_modelo(P72)
    inv72 = invariante(P72)
    return M72, inv72


@app.cell
def _(M72, inv0, inv72):
    _a = e_invariante(M72, inv72, sem_hipo)
    _b = e_invariante(M72, inv0, sem_hipo)
    assert _a["indutivo"] and not _a["implica_prop"]
    assert not _b["indutivo"]
    mo.md(f"""
    - inv(Ls=72) em M72: indutivo = **{_a['indutivo']}**,
      implica `sem_hipo` = **{_a['implica_prop']}**
    - inv(Ls=90) em M72: indutivo = **{_b['indutivo']}**
      (contraexemplo: {"sim" if _b['ce']['indutivo'] else "não"})
    """)


@app.cell
def _(M72):
    # Traço de erro construído à mão, verificado sem BMC
    _tr = []

    def _junta(m, G, I, t):
        _tr.append(dict(m=m, G=Fraction(G), I=Fraction(I), t=Fraction(t),
                        r=Fraction(0)))

    for _k in range(7):
        _junta(1, 100 - 4 * _k, 20, 10 * _k)
    for _k, (_G, _I) in enumerate([(76, 20), (72, 10), (70, 5), (69, "2.5")]):
        _junta(0, _G, _I, 10 * _k)
    _v = valida_traco(M72, _tr)
    assert _v["inicio_ok"] and _v["passos_ok"] and _v["urgencia_ok"], _v
    assert _tr[-1]["G"] < 70
    mo.md(f"Traço de erro ($L_s=72$, {len(_tr) - 1} transições), validado:"
          f"\n\n```\n{fmt_traco(_tr)}\n```")


@app.cell
def _():
    btn_72 = mo.ui.run_button(label="▶ Correr BMC com Ls=72 (K=20, demora)")
    btn_72
    return (btn_72,)


@app.cell
def _(M72, btn_72):
    mo.stop(not btn_72.value, mo.md("*Clica para correr o BMC com Ls=72.*"))
    _res = bmc(M72, sem_hipo, 20)
    if _res is None:
        mo.md("sem violações até K=20 (não era esperado)")
    else:
        _val = valida_traco(M72, _res[1])
        assert _val["inicio_ok"] and _val["passos_ok"] and _val["urgencia_ok"]
        mo.md(f"violação de `sem_hipo` em k={_res[0]}\n\n```\n"
              f"{fmt_traco(_res[1])}\n```\n\nValidação do traço: `{_val}`")


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Interpretação do contraexemplo.** Com $L_s=72$ o controlador só suspende
    quando $G_p<72$, mas ainda pode dar um passo temporizado com $G_p=72$.
    Um traço de erro, com $r=0$ (o do BMC pode diferir):

    1. BASAL com $G=100$, $I=20$ ($I$ fica em equilíbrio, $G_p=92$);
    2. seis passos até $G=76$, $G_p=68$: o último parte de $G_p=72$;
    3. BASAL$\to$SUSP;
    4. três passos em SUSP, $G=72, 70, 69$: a insulina já injetada leva $G$
       abaixo de 70.

    **Relação de segurança.** Num passo temporizado
    $G_p'=G_p+\Delta(r-\frac ab u)\ge G_p-\Delta\frac ab u_B$, e o passo só
    se dá com $G_p\ge L_s$. Logo $G_p\ge L_s-\Delta\frac ab u_B$ em todos os
    estados e, como $I\ge0$, $G\ge G_p$. Portanto

    $$L_s\ \ge\ 70+\Delta\,\frac ab\,u_B \quad(=82\text{ com os parâmetros do enunciado})$$

    garante $G\ge70$. A prova usa o pior caso ($r=0$, $u=u_B$) e o
    invariante da alínea 4. É uma condição **suficiente**: o bolus só corre
    com $G>140$, por isso o limiar exato pode ser menor (pode explorar-se
    com o BMC para $L_s\in[73,81]$, se quiseres). A parte de ALARME por
    $G>300$ depende ainda de $r_{max}\le\frac ab u_B$.
    """)


if __name__ == "__main__":
    app.run()