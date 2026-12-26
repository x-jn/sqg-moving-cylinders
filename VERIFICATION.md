# Local verification on 26 December 2026 UTC

The release sources were checked in an isolated project on arm64 macOS with Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`), Lake 5.0.0-src+6be762c and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The public tree contains the tested Lean files and manifest. The source archive is the submission package.

| Command | Exit | Observation |
| --- | ---: | --- |
| `lake --no-build build +Mathlib:olean` | 0 | Mathlib cache available |
| `lake build` | 0 | 6,237 jobs including the library and Solution |
| `python3 scripts/check.py` | 0 | Independent specification comparison, build and applications passed |
| `lake env lean validation/Check.lean` | 0 | 31 distinct axiom reports, including every entry point |
| `lake build Challenge` | 0 | Four expected placeholder warnings in the isolated specification |
| `lake comparator` | 2 | Linux namespace sandbox unavailable on this host |
| `lake comparator --inadvisably-no-sandbox` | 0 | All four targets accepted with the Lean default kernel |
| `python3 scripts/paper.py` | 0 | 12 TeX files, 14 cited entries, 84 unique labels, identical 26-page PDFs from source and archive |

The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The four placeholders in [Challenge.lean](Challenge.lean) supply independent comparison targets. No solution imports Challenge. [scripts/spec.py](scripts/spec.py) checks the specification against the definitions used in the proofs. The tests include the endpoint $\beta=2/3$, positive viscosity at $\beta=3/4$, and examples with zero and constant scalar fields.

The unsandboxed command was used only on trusted local sources. These results describe the local kernel and comparison checks. They do not certify agreement of the informal and formal arguments or constitute external review.

## SHA-256

```text
3d358d73a9395ffcd37e07a4ede665b30e45b71637006f6c7ad631f71ca27371  lake-manifest.json
7fc5b8a94793ffa4deca6b69e2b8fa5c17e5fc773884862b45909d2da9ca0f9c  dist/sqg-moving-cylinders-tex.zip
88d280d60ff98a9faa415224a14f3221f232280977685401f9eab9964376102c  output/pdf/sqg-moving-cylinders.pdf
```
