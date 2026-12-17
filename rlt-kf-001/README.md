# RLT-KF-001A/B: Normal Form of the white-noise relay

Independent verification of Theorem 3.2 and Corollary 3.3 of the thesis, as exact algebra over the real numbers. Roadmap: [`../RLT-KF-001.md`](../RLT-KF-001.md). Results and limits: [`REPORT.md`](REPORT.md). What each Lean statement corresponds to: [`CORRESPONDENCE.md`](CORRESPONDENCE.md).

Every result is about the printed variance formula. That the formula is the stationary variance of the stochastic relay is a premise.

## Reproduce from a clean clone

Linux x86_64 with git, Python 3.10+, [uv](https://docs.astral.sh/uv/) and [elan](https://github.com/leanprover/elan). About 10 GB of disk for Mathlib.

```sh
git clone --branch rlt-kf-001 https://github.com/thinkthoughts/Bounded-Failure-Window
cd Bounded-Failure-Window
python3 rlt-kf-001/scripts/reproduce.py /tmp/kf001 --core      # source, Part G, Lean, controls, exports
```

The last line is `REPRODUCTION PASS (scope core, …)`. Logs, exit codes and digests are in `/tmp/kf001`.

The RLT steps need three more programs, each built from pinned sources:

```sh
git clone https://github.com/thinkthoughts/rlt-rv && git -C rlt-rv checkout e3d413b
git clone --branch rlt-oxi-001 https://github.com/thinkthoughts/oxilean
rustup toolchain install 1.97.0
sh rlt-rv/sdk/scripts/install.sh --prefix "$HOME/kf-sdk" --bin-dir "$HOME/kf-sdk-bin"
(cd oxilean && RUSTUP_TOOLCHAIN=1.97.0 bash rlt-oxi-001/baseline.sh "$HOME/kf-oxi" --skip-tests)
PYTHON="$HOME/kf-sdk/venv/bin/python" sh rlt-rv/backends/nanoda/build.sh pinned "$HOME/kf-nanoda"

export RLT_SDK_PYTHON="$HOME/kf-sdk/venv/bin/python"
export RLT_SDK_OXILEAN_VERIFY="$HOME/kf-oxi/oxilean-verify"
export RLT_SDK_NANODA_PERDECL="$HOME/kf-nanoda/rlt-oxi-nanoda-perdecl"
python3 Bounded-Failure-Window/rlt-kf-001/scripts/reproduce.py /tmp/kf001-full
```

Lean alone: `cd rlt-kf-001/lean && lake exe cache get && lake build`.

## Contents

| Path | Content |
|---|---|
| `sources/` | passages of the thesis by line range and digest, and their check |
| `symbolic/partg_independent.py` | Part G by exact polynomial arithmetic, standard library only |
| `lean/Challenge.lean` | **the statements on one page**, admitted: start a review here |
| `lean/RltKf001/NormalForm.lean` | definitions and proofs |
| `lean/RltKf001/NegativeControls.lean` | refutations of altered statements, by counterexample |
| `lean/RltKf001/Audit.lean` | axiom audit; a violation fails the build |
| `controls/` | scripts that must fail, each for a registered reason; `PrintAxioms.lean` |
| `rlt/` | RLT SDK registration, RLT-RV requirements, submission and runners |
| `scripts/reproduce.py` | every step, one log each |
| `evidence/` | the recorded clean-clone run |

## Pins

| Component | Pin |
|---|---|
| Thesis repository | `99ff3d16c88d8a65b24cc32129a87c2230d97be3` |
| Lean | `leanprover/lean4:v4.37.0`, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Mathlib | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (tag v4.37.0); its dependencies in `lean/lake-manifest.json` |
| SymPy, mpmath, NumPy, SciPy | 1.14.0, 1.3.0, 2.5.3, 1.18.1, as in upstream Appendix E |
| RLT SDK, RLT-RV | 0.1.0.dev3, 0.4.0+sdk003, at rlt-rv `e3d413b8` |
| RLT kernel | `06763c72114953a9b1f2251b8e7d993aae9674a6` |
| OxiLean | 0.1.7, source `906967a92fe89636fbf6c03b4baba748c0d30345` |
| Nanoda | `7aa17cf6d5aca6a298db935f5a317076db2d1e25`, variant `pinned` |

Code in this directory is offered under the repository's MIT license; the text under CC BY 4.0.
