# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import sys
    import z3
    from CHC import Ts, HtmlStr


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
        return [z3.Bool(f'{self.get_var_name(i)}_{k}') for i in range(len(self.pre_vars()))]

    def inst(self, fml, pre, post=None):
        pares = list(zip(self.pre_vars(), pre))
        if post is not None:
            pares += list(zip(self.post_vars(), post))
        return z3.substitute(fml, *pares)


@app.function
def anel(N, regenera=False):
    S = Anel(N, regenera)

    # 1) variáveis: por cada processo, w_i, c_i, t_i
    for i in range(N):
        S.w[i] = S.add_var(z3.BoolSort(), name=f'w{i}')
        S.c[i] = S.add_var(z3.BoolSort(), name=f'c{i}')
        S.t[i] = S.add_var(z3.BoolSort(), name=f't{i}')

    # 2) estado inicial (só variáveis pre-estado, ou seja, índice [0])
    cond = []
    for i in range(N):
        cond.append(z3.Not(S.w[i][0]))
        cond.append(z3.Not(S.c[i][0]))
        cond.append(S.t[i][0] if i == 0 else z3.Not(S.t[i][0]))
    S.Init = z3.And(*cond)

    # 3) transições
    constroi_tr(S)

    # 4) S.Bad
    constroi_erro(S)

    return S


@app.function
def moldura(S, alteradas):
    """Tudo o que a regra não altera fica igual (v_out == v)."""
    ids = {v_out.get_id() for v_out in alteradas}
    return z3.And(*[v_out == v for v, v_out in S.pre_post_vars()
                    if v_out.get_id() not in ids])


@app.function
def regra_pedir(S, i):
    w, w_out = S.w[i]
    c, c_out = S.c[i]
    condicao = z3.And(z3.Not(w), z3.Not(c))
    efeito = w_out
    return z3.And(condicao, efeito, moldura(S, [w_out]))


@app.function
def regra_entrar(S, i):
    w, w_out = S.w[i]
    c, c_out = S.c[i]
    t, t_out = S.t[i]
    condicao = z3.And(w, t)
    efeito = z3.And(z3.Not(w_out), c_out)
    return z3.And(condicao, efeito, moldura(S, [w_out, c_out]))


@app.function
def regra_sair(S, i):
    w, w_out = S.w[i]
    c, c_out = S.c[i]
    t, t_out = S.t[i]
    tm, tm_out = S.t[(i + 1) % S.N]  # t_{i+1 mod N}
    condicao = c
    efeito = z3.And(z3.Not(c_out), z3.Not(t_out), tm_out)
    return z3.And(condicao, efeito, moldura(S, [c_out, t_out, tm_out]))


@app.function
def regra_passar(S, i):
    w, w_out = S.w[i]
    c, c_out = S.c[i]
    t, t_out = S.t[i]
    tm, tm_out = S.t[(i + 1) % S.N]  # t_{i+1 mod N}
    condicao = z3.And(z3.Not(w), z3.Not(c), t)
    efeito = z3.And(z3.Not(t_out), tm_out)
    return z3.And(condicao, efeito, moldura(S, [t_out, tm_out]))


@app.function
def regra_regenerar(S, i):
    w, w_out = S.w[i]
    t, t_out = S.t[i]
    condicao = z3.And(w, z3.Not(t))
    efeito = t_out
    return z3.And(condicao, efeito, moldura(S, [t_out]))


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
    S.Tr = z3.Or(*[f for _, _, f in S.casos])


@app.function
def constroi_erro(S):
    pares = []
    for i in range(S.N):
        for j in range(i + 1, S.N):
            pares.append(z3.And(S.c[i][0],S.c[j][0]))
    S.Bad = z3.Or(*pares)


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
    return z3.And(*[var == val for var, val in zip(S.pre_vars(), valores)])


@app.function
def z3_para_estado(modelo, variaveis):
    res = []
    i = 0
    t = []
    for v in variaveis:
        valorz3 = modelo.eval(v, model_completion=True)
        valor = z3.is_true(valorz3)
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
        s = z3.Solver()
        s.add(estado_para_z3(S, e), S.Tr)
        obtidos = set()
        while s.check() == z3.sat:
            m = s.model()
            obtidos.add(z3_para_estado(m,post))
            s.add(z3.Or([v != m.eval(v, model_completion=True) for v in post]))
        esperados = esperados = set(sucessores(e, N, regenera))
        if obtidos != esperados:
            return e, obtidos - esperados, esperados - obtidos
    return True


@app.cell
def _():
    for N in (2, 3):
        for reg in (False, True):
            print(N, reg, valida_tr(N, reg))


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # *K*-indução
    """)


@app.cell
def _():
    return


if __name__ == "__main__":
    app.run()
