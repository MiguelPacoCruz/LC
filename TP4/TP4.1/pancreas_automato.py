# /// script
# requires-python = ">=3.14"
# dependencies = [
#     "marimo>=0.24.2",
# ]
# ///

import marimo

__generated_with = "0.26.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Pâncreas artificial — Alínea 1: o autómato híbrido

    Notação: $G_p = G - \frac{a}{b} I$ (glicose prevista) e
    $\alpha \equiv G < 50 \lor G > 300$ (guarda do ALARME).
    A entrada $r \in [0, r_{max}]$ é não determinista.

    **Fluxo comum** a BASAL, BOLUS e SUSP (só muda $u$):

    $$\dot G = r - a\,I \qquad \dot I = u - b\,I \qquad \dot t = 1$$

    No FOTS, um passo temporizado é o passo de Euler com período $\Delta$.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    diagrama = r"""
    flowchart LR
        init(( )) -->|"G ∈ [100,180], I ∈ [0,20]<br/>t := 0"| BASAL

        BASAL["<b>BASAL</b><br/>u = u_b<br/>Ġ = r − a·I<br/>İ = u_b − b·I<br/>ṫ = 1<br/><i>inv:</i> Gp ≥ Ls ∧ G ≤ 180 ∧ G ≥ 50"]
        BOLUS["<b>BOLUS</b><br/>u = u_B<br/>Ġ = r − a·I<br/>İ = u_B − b·I<br/>ṫ = 1<br/><i>inv:</i> Gp ≥ Ls ∧ G > 140 ∧ t &lt; T_B<br/>∧ G ≥ 50 ∧ G ≤ 300"]
        SUSP["<b>SUSP</b><br/>u = 0<br/>Ġ = r − a·I<br/>İ = − b·I<br/>ṫ = 1<br/><i>inv:</i> (G ≤ 100 ∨ t &lt; T_S)<br/>∧ G ≥ 50 ∧ G ≤ 300"]
        ALARME["<b>ALARME</b><br/>(absorvente)"]

        BASAL -->|"Gp &lt; Ls<br/>t := 0"| SUSP
        BASAL -->|"G &gt; 180 ∧ Gp ≥ Ls<br/>t := 0"| BOLUS
        BOLUS -->|"Gp &lt; Ls<br/>t := 0"| SUSP
        BOLUS -->|"t ≥ T_B ∨ G ≤ 140"| BASAL
        SUSP -->|"G &gt; 100 ∧ t ≥ T_S"| BASAL

        BASAL -.->|"α"| ALARME
        BOLUS -.->|"α"| ALARME
        SUSP -.->|"α"| ALARME
    """
    mo.mermaid(diagrama)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Invariantes e urgência

    As transições discretas são urgentes, por isso o invariante de cada modo
    é a **negação das guardas de saída** (o tempo só avança enquanto nenhuma
    guarda está ativa), juntamente com $50 \le G \le 300$ (a negação de
    $\alpha$):

    | modo | invariante |
    |---|---|
    | BASAL | $G_p \ge L_s \;\land\; G \le 180 \;\land\; 50 \le G$ |
    | BOLUS | $G_p \ge L_s \;\land\; G > 140 \;\land\; t < T_B \;\land\; 50 \le G \le 300$ |
    | SUSP | $(G \le 100 \lor t < T_S) \;\land\; 50 \le G \le 300$ |
    | ALARME | sem transições de saída (absorvente) |

    Em BASAL, $G \le 180$ vem de $\neg(G > 180 \land G_p \ge L_s)$ combinado
    com $G_p \ge L_s$, e já implica $G \le 300$.

    ## Notas

    - **Estado inicial:** modo BASAL, $t = 0$, $G \in [100, 180]$, $I \in [0, 20]$.
    - **Não determinismo de $\alpha$:** as arestas para ALARME são tomadas
      de qualquer modo exceto ALARME, e sobrepõem-se às outras guardas.
    - **Sobreposição em BOLUS:** as guardas para SUSP e para BASAL podem
      estar ativas em simultâneo, e a escolha entre elas é não determinista.
    - **Sem reset de $t$** nas transições BOLUS→BASAL e SUSP→BASAL, porque
      BASAL não usa $t$.
    """)
    return


if __name__ == "__main__":
    app.run()
