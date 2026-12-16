# /// script
# dependencies = ["marimo", "pysmt", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    from pysmt.shortcuts import Int
    from pysmt.typing import INT, REAL
    from pancreas_automato import app as app_automato

    ALARME = Int(-1)
    SUSP = Int(0)
    BASAL = Int(1)
    BOLUS = Int(2)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Como dado na ficha 12, vamos desenhar o autómato híbrido.

    Começamos por importar as bibliotecas do pySMT na setup cell e, como o pySMT não permite ainda definir um tipo enumerado para implementar os modos do pâncreas artificial, vamos usar três valores inteiros para os representar.
    """)


@app.cell(hide_code=True)
async def _():
    resultado = await app_automato.embed()
    resultado.output


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Podemos agora declarar as variáveis do FOTS correspondente ao pâncreas artificial da seguinte forma.
    """)


@app.cell
def _(Symbol):
    def declare(i):
        s = {}
        s['G'] = Symbol('G'+str(i),REAL)
        s['I'] = Symbol('I'+str(i),REAL)
        s['t'] = Symbol('t'+str(i),REAL)
        s['m'] = Symbol('m'+str(i),INT)
        return s

    return


@app.cell
def _(And, Equals, Real):
    def init(s):
        return And(
            Equals(s['m'], BASAL),
            Equals(s['t'], Real(0)),
            And(
                s['G'] >= 100,
                s['G'] <= 180
            ),
            And(
                s['I'] >= 0,
                s['I'] <= 20
            )
        )

    return


@app.cell
def _(And, Equals, INIT, OFF, ON, Or, Real):
    #TODO : Apenas template da ficha 12, alterar!
    def trans(s,p):
        init_off = And(
            Equals(s['x'], p['x']),
            Equals(s['t'], p['t']),
            Equals(s['m'], INIT),
            Equals(p['m'], OFF),
        )
        off_on = And(
            s['x'] < Real(19),
            Equals(s['x'], p['x']),
            Equals(s['t'], p['t']),
            Equals(s['m'], OFF),
            Equals(p['m'], ON),
        )

        on_off = And(
            Equals(s['x'], p['x']),
            Equals(s['t'], p['t']),
            Equals(s['m'], OFF),
            Equals(p['m'], ON),
        )

        on_off = And(
            s['x'] >= Real(21),
            Equals(s['x'], p['x']),
            Equals(s['t'], p['t']),
            Equals(s['m'], ON),
            Equals(p['m'], OFF),
        )

        off_timed = And(
            Equals(s['m'], OFF),
            Equals(p['m'], s['m']),
            p['t'] > s['t'],

            p['x'] - s['x'] <= -(Real(18) / Real(5)) * (p['t'] - s['t']),
            s['x'] >= Real(18),
            p['x'] >= Real(18) 
        )

        on_timed = And(
            Equals(s['m'], ON),
            Equals(p['m'], s['m']),
            p['t'] > s['t'],

            p['x'] - s['x'] >= (Real(3) / Real(5)) * (p['t'] - s['t']),
            s['x'] >= Real(22),
            p['x'] >= Real(22) 
        )

        return Or(init_off, off_on, on_off, off_timed, on_timed)

    return


if __name__ == "__main__":
    app.run()
