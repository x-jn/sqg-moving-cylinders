# Moving cylinders and partial regularity for supercritical dissipative SQG

Jianuo Xu · [Hexagon 2612.08305](https://hexagonmath.org/2612.08305) · [PDF](output/pdf/sqg-moving-cylinders.pdf) · [TeX source archive](dist/sqg-moving-cylinders-tex.zip) · [CC BY 4.0](LICENSE)

For dissipation of order $2/3 \leq \beta < 1$, the space-time singular set of a bounded suitable lift has zero Hausdorff measure in dimension $5-3\beta$ and local upper box dimension at most $5-3\beta$. Almost every time slice has locally vanishing upper Minkowski content in dimension $4-3\beta$. The time exceptional set also admits a quantitative estimate.

The argument follows averages of the velocity as the scale changes. It bounds the cost of failed regularity tests by the dissipation and controls how moving cylinders cover the singular set in the ordinary space-time metric. These are partial regularity estimates. They leave open whether any smooth initial datum develops a singularity.

Read [the introduction](partial/introduction.tex) for the relation to earlier results and [Section 10](partial/lifts.tex) for the solution class used in Lean. The [theorem map](THEOREMS.md) distinguishes the formal statements from their analytic applications.

## Reproduction

Use elan, Python 3.9 or newer and the committed Lake manifest. The first command fetches the Mathlib cache. Run from the repository root.

```sh
lake exe cache get
python3 scripts/check.py
lake comparator
```

The default build includes [Solution.lean](Solution.lean). The check script also tests [applications and axiom reports](validation/Check.lean). See [verification details](VERIFICATION.md) for the local Comparator environment and the separate specification.

With pdfLaTeX available, run `python3 scripts/paper.py`. This builds [main.tex](partial/main.tex) and repeats the build from the standalone ZIP in a clean directory. Alternatively unzip the archive and run `pdflatex -no-shell-escape main.tex` twice in the extracted directory.

## Authorship and license

Jianuo Xu posed the problem and directed the project. OpenAI Codex with GPT-6 generated most of the mathematical arguments, exposition and Lean code and assisted with review. No independent human verification of the proofs is claimed. The original material is licensed under CC BY 4.0. External dependencies retain their respective licenses.
