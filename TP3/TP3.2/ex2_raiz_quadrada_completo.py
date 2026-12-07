import marimo

__generated_with = "0.26.1"
app = marimo.App()

with app.setup:
    import marimo as mo
    from z3 import And, Solver, Or, BitVec, Int, ULT, BitVecVal, BitVecSort, ULE, Not, sat, BoolVal, substitute, ZeroExt, simplify, Const, Function, BoolSort, ForAll, Implies, SolverFor, If, IntSort, IntVal, unsat
    import time


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Exercício 2 — Raiz quadrada inteira

    ```python
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    As variáveis são inteiros sem sinal de $w$ bits (com $w$ par). Considera-se estado de erro o *overflow* na soma $s + t$.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 1. Identificação do CFA e Transformador de Predicados (`wp`)

    ### Locais do CFA

    | Local | Código | Significado |
    | :--- | :---: | :--- |
    | `INIT` | `0` | Estado inicial: `INPUT n; assume 0 <= n < B; r, s, t = 0, 1, 1` |
    | `SKIP` | `1` | Cabeça do ciclo: avaliação da guarda `s <= n` |
    | `BODY` | `2` | Corpo do ciclo: cálculo de $t' = t+2$, $s' = s+t'$ e verificação de *overflow* |
    | `STOP` | `3` | Terminação normal (`OUTPUT r`) |
    | `ERROR` | `4` | Estado de erro (*overflow* sem sinal na soma $s + t$) |

    ### Transições, Guardas e Atribuições

    Definindo $\mathrm{ovf}(s,t) \equiv (t + 2 \ge 2^w) \lor (s + t + 2 \ge 2^w)$ (em `BitVec`: `Or(ULT(t+2, t), ULT(s+t+2, s))`):

    | Origem $\to$ Destino | Guarda | Atribuição |
    | :--- | :--- | :--- |
    | `INIT -> SKIP` | $0 \le n < B$ | $r'=0,\; s'=1,\; t'=1,\; n'=n$ |
    | `SKIP -> BODY` | $s \le n$ | $\text{id}$ |
    | `SKIP -> STOP` | $s > n$ | $\text{id}$ |
    | `BODY -> SKIP` | $\neg\mathrm{ovf}(s,t)$ | $r'=r+1,\; t'=t+2,\; s'=s+t+2,\; n'=n$ |
    | `BODY -> ERROR` | $\mathrm{ovf}(s,t)$ | $\text{id}$ |

    ### Transformador *Weakest Pre-condition* ($\mathsf{wp}$)

    Para verificar a acessibilidade de estados inseguros fixamos $W_{\text{ERROR}} \equiv \top$ e $W_{\text{STOP}} \equiv \bot$:

    $$
    \begin{aligned}
    W_{\text{ERROR}}(n,r,s,t) &\equiv \top \\
    W_{\text{STOP}}(n,r,s,t) &\equiv \bot \\
    W_{\text{BODY}}(n,r,s,t) &\equiv \big(\mathrm{ovf}(s,t) \to W_{\text{ERROR}}\big) \land \big(\neg\mathrm{ovf}(s,t) \to W_{\text{SKIP}}(n, r+1, s+t+2, t+2)\big) \\
    &\equiv \mathrm{ovf}(s,t) \lor W_{\text{SKIP}}(n, r+1, s+t+2, t+2) \\
    W_{\text{SKIP}}(n,r,s,t) &\equiv \big(s \le n \to W_{\text{BODY}}(n,r,s,t)\big) \land \big(s > n \to W_{\text{STOP}}\big) \\
    &\equiv s \le n \land W_{\text{BODY}}(n,r,s,t)
    \end{aligned}
    $$

    O programa é **inseguro** sse $\mathsf{sp}(\text{Init}) \land W_{\text{SKIP}}$ for satisfazível, aproximando $W_{\text{SKIP}} = \bigvee_{k \ge 1} W^{(k)}_{\text{SKIP}}$ iterativamente a partir de $W^{(0)}_{\text{SKIP}} \equiv \bot$.
    """)


@app.cell(hide_code=True)
def _():
    mo.image("image-2.jpeg", width=700)


@app.cell
def _():
    w = 8
    # Locais (estados de controlo) do CFA 
    INIT, SKIP, BODY, STOP, ERROR = 0, 1, 2, 3, 4

    # para w = 8, o máximo é 2^8 - 1 = 255
    # Qualquer valor igual ou superior a 2^w provoca overflow.
    def get_B_max():
        return (2**(w // 2) - 1)**2

    return BODY, ERROR, INIT, SKIP, STOP, get_B_max, w


@app.cell
def _(w):
    def declare(i):
        state = {}
        state['pc'] = Int(f'pc_{i}')
        state['n'] = BitVec(f'n_{i}', w)
        state['r'] = BitVec(f'r_{i}', w)
        state['s'] = BitVec(f's_{i}', w)
        state['t'] = BitVec(f't_{i}', w)
        return state

    return (declare,)


@app.cell
def _(INIT, get_B_max, w):
    def init(state, B_val=None):
        c = [state['pc'] == INIT,
             state['r'] == 0,
             state['s'] == 1,
             state['t'] == 1]
        if B_val is not None:   # assume 0 <= n < B
            c.append(ULT(state['n'], BitVecVal(B_val, w)))
        return And(c)

    # Estado inicial para um limite máximo seguro B_max 
    def init_lim(state):
        return init(state, B_val=get_B_max())

    return init, init_lim


@app.cell
def _(BODY, ERROR, INIT, SKIP, STOP):
    def trans(curr, prox):
        def keep_var(*vars):
            return And([prox[v] == curr[v] for v in vars])

        guarda = ULE(curr['s'], curr['n'])  # s <= n

        # 0. INIT para SKIP
        t_init = And(curr['pc'] == INIT, prox['pc'] == SKIP,
                     keep_var('r', 's', 't'))

        # 1. SKIP para BODY ou STOP
        t_skip_stop = And(curr['pc'] == SKIP, prox['pc'] == STOP,
                          Not(guarda), keep_var('r', 's', 't'))

        t_skip_body = And(curr['pc'] == SKIP, prox['pc'] == BODY,
                          guarda, keep_var('r', 's', 't'))

        # 2. BODY para ERROR ou SKIP
        t_next = curr['t'] + 2
        s_next = curr['s'] + t_next

        # Overflow em t + 2 ou em s + (t + 2)
        ovf = Or(ULT(t_next, curr['t']), ULT(s_next, curr['s']))

        t_body_erro = And(curr['pc'] == BODY, prox['pc'] == ERROR,
                          ovf, keep_var('r', 's', 't'))
        t_body_skip = And(curr['pc'] == BODY, prox['pc'] == SKIP,
                          Not(ovf), prox['r'] == curr['r'] + 1, prox['t'] == t_next, prox['s'] == s_next)

        # Para garantir continuidade
        t_stop = And(curr['pc'] == STOP, prox['pc'] == STOP, keep_var('r', 's', 't'))
        t_erro = And(curr['pc'] == ERROR, prox['pc'] == ERROR, keep_var('r', 's', 't'))

        return And(
            keep_var('n'),
            Or(t_init, t_skip_stop, t_skip_body, t_body_erro, t_body_skip, t_stop, t_erro),
        )

    return (trans,)


@app.cell
def _(declare, init, trans):
    def mostra(m, estados):
        for i, e in enumerate(estados):
            print('  ', i, {v: m.eval(e[v], model_completion=True) for v in e})
 
    def gera_traco(declare, init, trans, k, B_val=None, extra=None):
        s = Solver()
        estados = [declare(i) for i in range(k)]
        s.add(init(estados[0], B_val))
        for i in range(k - 1):
            s.add(trans(estados[i], estados[i + 1]))
        if extra is not None:
            s.add(extra(estados[0]))
        if s.check() == sat:
            mostra(s.model(), estados)
        else:
            print('  não existe traço de tamanho', k)


    print('Traço para n = 10 (esperado: STOP com r = 3 no fim):')
    gera_traco(declare, init, trans, 12, B_val=12,
               extra=lambda st: st['n'] == 10)
    return (mostra,)


@app.cell
def _(get_B_max, w):
    # Cálculo iterativo de wp 
    # procura se existe algum valor de entrada n < B que provoque overflow, ou seja que leve ao erro 
    # em até kmax iterações do ciclo while
    def wp_safety_iter(bits, B_val, kmax):
        n = BitVec('n', bits)
        r = BitVec('r', bits)
        s = BitVec('s', bits)
        t = BitVec('t', bits)

        # 0 <= n < B_val  
        init_cond = And(ULT(n, BitVecVal(B_val, bits)), r == 0, s == 1, t == 1) 
        W_skip = BoolVal(False) #caso o ciclo executar 0 iterações (sai para STOP), é impossível ocorrer overflow

        # vamos calcular wp em cada k ate chegar ao erro
        for k in range(1, kmax + 1):
            t_next = t + 2
            s_next = s + t_next
            ovf = Or(ULT(t_next, t), ULT(s_next, s)) #se der a volta e for < ocorre ovf

            W_body = Or(ovf, substitute(W_skip, (r, r + 1), (s, s_next), (t, t_next))) # se der ovf ou se der erro nas k-1 iteraçoes seguintes
            W_skip = simplify(And(ULE(s, n), W_body)) # simplify para não crescer descontroladamente, para ocorrer o skip é pq a guarda do while s<=n é V mas para dar erro w_body é sat

            sol = Solver()
            sol.add(And(init_cond, W_skip))
            if sol.check() == sat:
                print(f"[wp] Inseguro (w={bits}, B={B_val}): erro alcançado em {k} iterações com n = {sol.model()[n]}")
                return False

        print(f"[wp] Nenhum erro alcançado em <= {kmax} iterações (w={bits}, B={B_val})")
        return True

    print("\n1) Verificação iterativa por Weakest Pre-condition (wp):")
    wp_safety_iter(w, get_B_max(), 20)
    wp_safety_iter(w, get_B_max() + 1, 20)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. Sistemas de CHCs (Pós-condições e Pré-condições) e Limites do Spacer

    Seja $\mathrm{Init}(n,r,s,t) \equiv 0 \le n < B \land r=0 \land s=1 \land t=1$.

    ### 2.1 Sistema orientado às Pós-condições (*Forward*)
    Os predicados desconhecidos $\mathit{Skip}$ e $\mathit{Body}$ sobre-aproximam os estados alcançáveis em cada local:

    $$
    \begin{aligned}
    &\forall n,r,s,t.\ \ \mathrm{Init}(n,r,s,t) \to \mathit{Skip}(n,r,s,t) \\
    &\forall n,r,s,t.\ \ \mathit{Skip}(n,r,s,t) \land s \le n \to \mathit{Body}(n,r,s,t) \\
    &\forall n,r,s,t.\ \ \mathit{Body}(n,r,s,t) \land \neg\mathrm{ovf}(s,t) \to \mathit{Skip}(n, r+1, s+t+2, t+2) \\
    &\forall n,r,s,t.\ \ \mathit{Body}(n,r,s,t) \land \mathrm{ovf}(s,t) \to \bot
    \end{aligned}
    $$

    ### 2.2 Sistema orientado às Pré-condições (*Backward*)
    Os predicados $W_{\text{skip}}$ e $W_{\text{body}}$ sobre-aproximam o conjunto de estados inseguros ($\mathsf{wp}^\ast(\text{ERROR})$):

    $$
    \begin{aligned}
    &\forall n,r,s,t.\ \ \mathrm{ovf}(s,t) \to W_{\text{body}}(n,r,s,t) \\
    &\forall n,r,s,t.\ \ \neg\mathrm{ovf}(s,t) \land W_{\text{skip}}(n, r+1, s+t+2, t+2) \to W_{\text{body}}(n,r,s,t) \\
    &\forall n,r,s,t.\ \ s \le n \land W_{\text{body}}(n,r,s,t) \to W_{\text{skip}}(n,r,s,t) \\
    &\forall n,r,s,t.\ \ \mathrm{Init}(n,r,s,t) \land W_{\text{skip}}(n,r,s,t) \to \bot
    \end{aligned}
    $$

    Em ambos os sistemas, o resultado **`sat`** significa que existe um invariante indutivo que separa os estados iniciais dos estados de erro (o programa é **seguro**); **`unsat`** significa que o erro é alcançável.
    """)


@app.cell
def _():
    # classe auxiliar que encapsula os tipos, constantes, 
    # operadores de comparação e condição de overflow consoante a teoria escolhida.
    class TeoriaCHC:
        # construtor
        def __init__(self, kind, bits):
            self.kind = kind # bv(bitvecs) ou int(inteiros)
            self.w = bits
            self.sort = BitVecSort(bits) if kind == "bv" else IntSort()     # so para atribuir o tipo certo as vars quando for criar 

        def vars(self):
            return [Const(name, self.sort) for name in ('n', 'r', 's', 't')]

        # constantes 1, 2 
        def c(self, val):
            return BitVecVal(val, self.w) if self.kind == "bv" else IntVal(val)

        # <=
        def le(self, a, b):
            return ULE(a, b) if self.kind == "bv" else a <= b

        # <
        def lt(self, a, b):
            return ULT(a, b) if self.kind == "bv" else a < b

        # condiçao de ovf para cada tipo (BODY -> ERRO)
        def ovf(self, s, t):
            if self.kind == "bv":
                t_next = t + self.c(2)
                s_next = s + t_next
                return Or(ULT(t_next, t), ULT(s_next, s))
            else:
                return (s + t + 2 >= 2 ** self.w)

    # Define o timeout em milissegundos. Se o Spacer ultrapassar este tempo sem concluir, interrompe a execução e devolve unknown
    def solve_horn(chc, timeout_ms=15000):
        s = SolverFor('HORN')
        s.set('engine', 'spacer')
        s.set('timeout', timeout_ms)
        s.add(chc)
        # para contar o tempo
        t0 = time.perf_counter()
        res = s.check()
        dt = time.perf_counter() - t0
        ans = s.model() if res == sat else None
        return res, ans, dt

    # th é uma instância da classe auxiliar TeoriaCHC, que abstrai BitVec ou Int
    def chc_post(th, B_val):
        n, r, s, t = th.vars()
        V = [n, r, s, t]
        Skip = Function('Skip', th.sort, th.sort, th.sort, th.sort, BoolSort())
        Body = Function('Body', th.sort, th.sort, th.sort, th.sort, BoolSort())

        # cond inicial 
        init_c = And(th.lt(n, th.c(B_val)), r == th.c(0), s == th.c(1), t == th.c(1))
        if th.kind == "int":
            init_c = And(init_c, n >= 0)

        t_next = t + th.c(2)
        s_next = s + t_next

        # regras que codificam todas as transições do CFA para a frente
        return [
            # INIT -> SKIP
            ForAll(V, Implies(init_c, Skip(n, r, s, t))),
            # SKIP -> BODY
            ForAll(V, Implies(And(Skip(n, r, s, t), th.le(s, n)), Body(n, r, s, t))),
            # BODY -> SKIP
            ForAll(V, Implies(And(Body(n, r, s, t), Not(th.ovf(s, t))),
                              Skip(n, r + th.c(1), s_next, t_next))),
            # BODY -> ERROR
            ForAll(V, Implies(And(Body(n, r, s, t), th.ovf(s, t)), BoolVal(False)))
        ]

    def chc_pre(th, B_val):
        n, r, s, t = th.vars()
        V = [n, r, s, t]
        Wskip = Function('Wskip', th.sort, th.sort, th.sort, th.sort, BoolSort())
        Wbody = Function('Wbody', th.sort, th.sort, th.sort, th.sort, BoolSort())

        init_c = And(th.lt(n, th.c(B_val)), r == th.c(0), s == th.c(1), t == th.c(1))
        if th.kind == "int":
            init_c = And(init_c, n >= 0)

        t_next = t + th.c(2)
        s_next = s + t_next

        return [
            ForAll(V, Implies(th.ovf(s, t), Wbody(n, r, s, t))),
            ForAll(V, Implies(And(Not(th.ovf(s, t)), Wskip(n, r + th.c(1), s_next, t_next)),
                              Wbody(n, r, s, t))),
            ForAll(V, Implies(And(th.le(s, n), Wbody(n, r, s, t)), Wskip(n, r, s, t))),
            ForAll(V, Implies(And(init_c, Wskip(n, r, s, t)), BoolVal(False)))
        ]

    def executar_experiencias(kind, ws, timeout_ms=15000):
        print(f"\n{'Teoria':6} | {'w':>2} | {'B':>10} | {'Orient.':6} | {'Esperado':8} | {'Spacer':7} | {'Tempo(s)':>8}")
        print("-" * 62)
        for bits in ws:
            th = TeoriaCHC(kind, bits)
            b_lim = (2**(bits // 2) - 1)**2
            for B_val, esp in ((b_lim, "sat"), (b_lim + 1, "unsat")):
                for nome, mk_chc in (("post", chc_post), ("pre", chc_pre)):
                    res, _, dt = solve_horn(mk_chc(th, B_val), timeout_ms)
                    print(f"{kind:6} | {bits:>2} | {B_val:>10} | {nome:6} | {esp:8} | {str(res):7} | {dt:8.2f}")

    executar_experiencias("bv", (2, 4, 6, 8))
    executar_experiencias("int", (2, 4, 6, 8, 16))
    return TeoriaCHC, solve_horn


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Documentação dos Limites Encontrados

    * **BitVec**, $w\le 6$: o Spacer resolve as duas orientações e os dois casos ($B_{max}\to$ sat, $B_{max}+1\to$ unsat). O sistema post já demora ≈4 s para $w=6$. Com $B_{max}+1$ o único contra-exemplo ($n=B_{max}$) exige $2^{w/2}-1$ iterações, pelo que o tempo cresce com $2^{w/2}$.
    * **BitVec**, $w=8$: só o sistema orientado às pré-condições resolve (≈1–2 s, sat e unsat); o orientado às pós-condições dá unknown ao fim de 15 s.
    * **Int**: o Spacer resolve ambos os sistemas e ambos os casos até $w=8$ (≤ 3 s). Para $w=16$ devolve unknown em todos os casos (timeout de 15 s). Não se testaram $w>16$.
    * **Interpretação** (hipótese): o invariante exato ($s=(r+1)^2\land t=2r+1$) é quadrático e o Spacer só o aproxima por lemas lineares ou por bit-blasting, cujo número cresce com $2^{w/2}$.
    * **Conclusão**: a síntese automática do invariante não escala em $w$. A prova geral dá o invariante quadrático e verifica as VCs por validade (alíneas 3.2 e 3.3).
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. Maior $B$ em função de $w$ e Prova de Segurança / Insegurança

    **Resultado.** Para $w$ par, seja $K = 2^{w/2}$. O maior limite $B$ para o qual `ERROR` é inacessível é:
    $$B_{\max}(w) = \big(2^{w/2} - 1\big)^2 = 2^w - 2^{w/2 + 1} + 1$$

    **Demonstração.**
    1. **Invariante do ciclo:** Por indução no número de iterações $i \ge 0$, à entrada de `SKIP` tem-se:
       $$r = i, \qquad t = 2i + 1, \qquad s = (i + 1)^2, \qquad r^2 \le n$$
       * *Base ($i=0$):* $r=0,\; t=1,\; s=1,\; 0^2 \le n$.
       * *Passo indutivo:* Se $s \le n$, no estado `BODY` calcula-se $t' = t + 2 = 2(i+1) + 1$ e:
         $$s' = s + t' = (i + 1)^2 + 2(i + 1) + 1 = (i + 2)^2$$
         mantendo-se o invariante ao regressar a `SKIP`.
    2. **Condição exata de *overflow*:** Seja $m = \lfloor\sqrt{n}\rfloor$. O ciclo executa o corpo para $i = 0, 1, \dots, m-1$. Na última iteração ($i = m-1$), a maior soma calculada é $s' = (m+1)^2$. Ocorre *overflow* sse:
       $$(m+1)^2 \ge 2^w = K^2 \iff m + 1 \ge K \iff m \ge K - 1 \iff n \ge (K - 1)^2$$
    3. **Segurança para $B = (K-1)^2$:** Se $0 \le n < B = (K-1)^2$, então $m = \lfloor\sqrt{n}\rfloor \le K - 2$. Assim, em todas as iterações, $s' \le (m+1)^2 \le (K-1)^2 < K^2 = 2^w$ (e $t' \le 2K - 3 < 2^w$). Logo `ERROR` é inacessível e, à saída em `STOP` ($s > n$), vale $r^2 \le n < (r+1)^2$.
    4. **Insegurança para $B + 1$:** Para a entrada admissível $n=B=(K-1)^2<B+1$, tem-se $m=K-1$ e, na $(K-1)$-ésima iteração ($i=K-2$), $s'=(K-1+1)^2=K^2=2^w$, provocando overflow e atingindo ERROR.
    """)


@app.cell
def _(ERROR, declare, get_B_max, init, mostra, trans):
    # 3.1 BMC — PROVA DE QUE PARA B = B_max + 1 O ERRO É ALCANÇÁVEL (w = 8)
    def erro(state):
        return state['pc'] == ERROR

    def nao_erro(state):
        return Not(erro(state))

    def bmc_always(declare, init, trans, prop, K):
        for k in range(1, K + 1):
            s = Solver()
            estados = [declare(i) for i in range(k)]
            s.add(init(estados[0]))
            for i in range(k - 1):
                s.add(trans(estados[i], estados[i + 1]))
            s.add(Not(prop(estados[k - 1])))
            if s.check() == sat:
                print(f'  Contra-exemplo mínimo encontrado com {k} estados:')
                mostra(s.model(), estados)
                return False
        print(f'  Sem contra-exemplo nos primeiros {K} estados')
        return True

    print(f'\n3.1) BMC com B = B_max + 1 ({get_B_max() + 1}):')
    bmc_always(declare, lambda st: init(st, B_val=get_B_max() + 1), trans, nao_erro, 36)
    return (nao_erro,)


@app.cell
def _(
    BODY,
    INIT,
    SKIP,
    STOP,
    declare,
    get_B_max,
    init_lim,
    nao_erro,
    trans,
    w,
):
    # 3.2 K-INDUÇÃO — PROVA DE SEGURANÇA E CORREÇÃO PARA B = B_max (w = 8)
    # decidi criar 2 solvers em vez de dar reset as assertions
    def kinduction_always(declare, init, trans, inv, k):
        # Caso Base
        s_base = Solver()
        states = [declare(i) for i in range(k)]
        s_base.add(init(states[0]))
        for i in range(k - 1):
            s_base.add(trans(states[i], states[i + 1]))
        s_base.add(Or([Not(inv(st)) for st in states]))
        if s_base.check() == sat:
            print(f'  Falha no caso base (k={k})')
            return False

        # Passo Indutivo
        s_step = Solver()
        states = [declare(i) for i in range(k + 1)]
        s_step.add(And([trans(states[i], states[i + 1]) for i in range(k)]))
        s_step.add(And([inv(states[i]) for i in range(k)]))
        s_step.add(Not(inv(states[k])))
        if s_step.check() == sat:
            print(f'  Falha no passo indutivo (k={k})')
            return False

        print(f'  Propriedade válida por {k}-indução!')
        return True

    def ext(v):
        return ZeroExt(w, v)  # w -> 2w bits (aritmética exata sem overflow)

    def inv_seguro(st):
        # Invariante reforçado em 2w bits: prova ausência de overflow e assert r^2 <= n < (r+1)^2
        B_max = BitVecVal(get_B_max(), 2 * w)
        n_e, r_e, s_e, t_e = ext(st['n']), ext(st['r']), ext(st['s']), ext(st['t'])

        rel_vars = And(
            ULT(n_e, B_max),
            t_e == 2 * r_e + 1,
            s_e == (r_e + 1) * (r_e + 1),
        )

        cond_pc = And(
            Or(
                st['pc'] == INIT,
                st['pc'] == SKIP,
                And(st['pc'] == BODY, ULE(s_e, n_e)),
                And(st['pc'] == STOP, ULT(n_e, s_e)),
            ),
            ULE(r_e * r_e, n_e),
        )

        return And(nao_erro(st), rel_vars, cond_pc)

    print(f'\n3.2) Segurança e correção (assert r^2 <= n < (r+1)^2) para B = B_max ({get_B_max()}):')
    kinduction_always(declare, init_lim, trans, inv_seguro, 2)
    return inv_seguro, kinduction_always


@app.cell
def _(declare, get_B_max, init_lim, inv_seguro, kinduction_always, trans):
    print('\n3.3) Validação por k-indução (BitVec) para vários w:')
    for bits in (2, 4, 6, 8, 16):
        w_1 = bits
        ok = kinduction_always(declare, init_lim, trans, inv_seguro, 2)
        print(f'  w = {w_1:2d} | B_max = {get_B_max():<20d} | Válido: {ok}')
    w_1 = 8  # repõe o valor do inicio
    return (w_1,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. Prova de Terminação

    ### Metodologia 1: *Look-ahead* de 2 passos
    Considera-se a função variante sobre os estados:
    $$V(n, s) = \begin{cases} n - s + 1 & \text{se } s \le n \\ 0 & \text{se } s > n \end{cases} \quad \in \mathbb{N}$$
    A partir de qualquer estado alcançável em `SKIP` (satisfazendo `inv_seguro`), após 2 transições (`SKIP -> BODY -> SKIP` ou `SKIP -> STOP`), o programa ou atinge um estado terminal (`STOP` / `ERROR`), ou regressa a `SKIP` com $s' = s + t + 2 > s$ (pois $t \ge 1$), garantindo $V(\text{estado}_{k+2}) < V(\text{estado}_k)$. Como $V \ge 0$ é bem-fundada, o ciclo termina sempre.

    ### Metodologia 2: Função de *Ranking* codificada em CHCs
    Reutilizando o sistema *forward* das CHCs que define os estados alcançáveis $\mathit{Skip}$ e $\mathit{Body}$, acrescenta-se a cláusula de decrescimento estrito de $\rho(n,s) = V(n,s)$ em cada iteração completa sem *overflow*:
    $$\forall n,r,s,t.\ \ \mathit{Body}(n,r,s,t) \land \neg\mathrm{ovf}(s,t) \to \rho(n, s+t+2) < \rho(n, s)$$
    Quando o Spacer devolve `sat`, fica provado que $\rho$ decresce estritamente em todos os estados alcançáveis (para tal, o Spacer apenas precisa de inferir o invariante linear $t \ge 1 \land s \ge 1$, escalando para qualquer $w$ em `Int`).
    """)


@app.cell
def _(ERROR, SKIP, STOP, declare, inv_seguro, trans, w_1):
    # 4.1 Terminação por Look-ahead de 2 passos (código original preservado)
    def variante(st):
        return If(ULE(st['s'], st['n']), st['n'] - st['s'] + 1, BitVecVal(0, w_1))  # v = n-s+1 se s<=n, senão 0 (sem sinal, limitado inferiormente por 0).

    def k_lookahead_termination(V, k):
        s = Solver()
        es = [declare(i) for i in range(k + 1)]
        s.add(es[0]['pc'] == SKIP, inv_seguro(es[0]))
        s.add(And([trans(es[i], es[i + 1]) for i in range(k)]))  # estado arbitrário na cabeça do ciclo, satisfazendo o invariante (provado em 3.2)
        terminou = Or(es[-1]['pc'] == STOP, es[-1]['pc'] == ERROR)
        decresceu = ULT(V(es[-1]), V(es[0]))
        s.add(Not(Or(terminou, decresceu)))
        if s.check() != unsat:
            print(f'  falha ao provar terminação (lookahead k={k})')
            return False
        print(f'  terminação provada com lookahead de {k} passos!')
        return True
    print('\n4.1) Terminação (variante v, lookahead de 2 passos a partir de SKIP):')
    k_lookahead_termination(variante, 2)


@app.cell
def _(TeoriaCHC, solve_horn):
    # 4.2 Terminação via Função de Ranking codificada em CHCs
    def chc_ranking(th, B_val):
        n, r, s, t = th.vars()
        V = [n, r, s, t]
        Skip = Function('Skip', th.sort, th.sort, th.sort, th.sort, BoolSort())
        Body = Function('Body', th.sort, th.sort, th.sort, th.sort, BoolSort())

        def rho(n_, s_):
            return If(th.le(s_, n_), n_ - s_ + th.c(1), th.c(0))
        init_c = And(th.lt(n, th.c(B_val)), r == th.c(0), s == th.c(1), t == th.c(1))
        if th.kind == 'int':
            init_c = And(init_c, n >= 0)
        t_next = t + th.c(2)
        s_next = s + t_next
        return [ForAll(V, Implies(init_c, Skip(n, r, s, t))), ForAll(V, Implies(And(Skip(n, r, s, t), th.le(s, n)), Body(n, r, s, t))), ForAll(V, Implies(And(Body(n, r, s, t), Not(th.ovf(s, t))), Skip(n, r + th.c(1), s_next, t_next))), ForAll(V, Implies(And(Body(n, r, s, t), Not(th.ovf(s, t))), th.lt(rho(n, s_next), rho(n, s))))]
    print('\n4.2) Terminação via Função de Ranking em CHCs:')
    for bits_1 in (4, 8, 16, 32):
        b_lim = (2 ** (bits_1 // 2) - 1) ** 2
        res, _, dt = solve_horn(chc_ranking(TeoriaCHC('int', bits_1), b_lim))
        print(f'  Int w={bits_1:2d}: {res} ({dt:.2f}s)')
    for bits_1 in (4, 6, 8):
        b_lim = (2 ** (bits_1 // 2) - 1) ** 2
        res, _, dt = solve_horn(chc_ranking(TeoriaCHC('bv', bits_1), b_lim))  # numa iteração completa (sem overflow), rho decresce estritamente
        print(f'  BV  w={bits_1:2d}: {res} ({dt:.2f}s)')


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Uso de LLM**:
    Para esta projeto pedimos ao Gemini que nos ajudasse na resoluçao do projeto, ja com a implementaçao do SFOTS.
    A conversa está disponível [aqui](https://share.gemini.google/7c8ol8BEsmV1). Limitámo-nos a inspirar-nos na solução proposta e alterámo-la de acordo com o
    que pretendíamos para este trabalho.
    """)


if __name__ == "__main__":
    app.run()
