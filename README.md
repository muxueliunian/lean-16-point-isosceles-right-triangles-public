# Isosceles right triangles on sixteen points

**Reading the 12-page R2 manuscript? Use [`Parity16.lean`](Parity16.lean#L35).** The [R2 verification guide](docs/PARITY-en.md) maps §§1–10 to the Lean declarations. The [`parity-r2` tag](https://github.com/muxueliunian/lean-16-point-isosceles-right-triangles-public/tree/parity-r2) identifies the version cited in the manuscript.

**Result.** Sixteen distinct points in the real plane determine at most **97** isosceles right triangles. Equality determines a single configuration up to similarity, including reflections. Each unordered triple counts once. Triangles may share vertices and sides.

## What to check

| Question | R2 source |
| --- | --- |
| What exactly is counted? | [Definitions using squared side lengths](src/VerifyParity16.lean#L9) and [`VerifyParity16.result`](src/VerifyParity16.lean#L63) |
| Where is the main theorem? | [`Triangles16.Parity.maximum_sixteen_unique`](Parity16.lean#L35) |
| Does equality hold in both directions? | [`Triangles16.Parity.classify`](Parity16.lean#L21) |
| Can any two maximizers be matched by a similarity of the entire plane? | [`similar_extremizers`](Parity16.lean#L42) and [the bijection condition](src/VerifyParity16.lean#L25) |

The R2 proof uses a lattice colouring, bounds on quarter-turns and an analysis of equality. It has 68 project modules, including 47 supporting modules from `Hand16` and four shared geometric foundations. It does not import the old catalogue of point sets. Some source comments refer to an eight-page draft of the same argument. Lean checks the mathematical declarations. The manuscript expands the reasoning and includes two pages of arithmetic, with some intermediate steps presented differently.

## Verify R2

The R2 manuscript uses the proof in this repository. A clean local rebuild with precompiled Mathlib dependencies compiled all **68 of 68** project modules from source. The statement check and **115 axiom reports** passed. The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The full run took 498.0 seconds on 21 December 2026.

Use Lean 4.33.1 and Mathlib v4.33.1. Name the target explicitly. For compatibility, plain `lake build` still selects the earlier catalogue proof. In a prepared Lake environment run

```sh
lake build Parity16
lake env lean src/VerifyParity16.lean
```

For a clean compilation with Python 3.10+ and prebuilt dependencies in `.lake/packages`, use the [isolated rebuild script](src/rebuild_parity.py).

```sh
python -B src/rebuild_parity.py --plan
python -B src/rebuild_parity.py --jobs 2
```

The plan checks the import graph only. The second command compiles from source in a new directory and checks 115 axiom reports. Pass `--packages PATH` for another package directory. The [guide](docs/PARITY-en.md) includes dependency setup, the proof map and optional checks.

## Which proof am I looking at?

| Version | Entry point | Verification |
| --- | --- | --- |
| **Current R2 manuscript** | [`Parity16.lean`](Parity16.lean) | 68 modules · [`VerifyParity16.lean`](src/VerifyParity16.lean) · [`rebuild_parity.py`](src/rebuild_parity.py) |
| Earlier catalogue proof | [`Triangles16.lean`](Triangles16.lean) | 198 modules · [`Verify16.lean`](src/Verify16.lean) · [`rebuild.py`](src/rebuild.py) |

The [198-module cloud report](docs/CLOUD.md), `check.ps1` and the [original documentation](CATALOGUE.md) belong to the earlier proof. Both routes prove the same mathematical result. The statement audit for R2 reformulates the result and uses the parity proof.

**中文导读**　十二页 R2 论文对应 [Parity16 主定理](Parity16.lean#L35)和[题意核对](src/VerifyParity16.lean#L63)，共 68 个模块。请按上面的命令核验。旧版 198 模块的云端记录只覆盖[早期枚举证明](CATALOGUE.md)。

## License

[MIT License](LICENSE)
