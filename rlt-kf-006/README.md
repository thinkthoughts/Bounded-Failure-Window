# RLT-KF-006: Corollary 7.3, optimal failure sets along causal orderings

If each member of a sweep can be made causally from the next, the optimal error is non-increasing along the sweep, and its failure set is empty, everything, or a lower ray. This directory proves it in Lean from Definition 7.1, settles whether plateaus need a hypothesis, treats every type of domain, and says which time-dependent errors obey the corollary.

Read first: [`REPORT.md`](REPORT.md). Registration, made before the proofs: [`REGISTRATION.md`](REGISTRATION.md). Statement by statement: [`CORRESPONDENCE.md`](CORRESPONDENCE.md). Questions for the author: [`AUTHOR_QUESTIONS.md`](AUTHOR_QUESTIONS.md).

## Independent VPS acceptance: PASS (24/24, engines)

Independent VPS clean replay (Dan Hawkley, December 30, 2026 Mountain Time; timestamp December 31 UTC): **24/24 PASS, scope engines**, pinned source `16bc82e9c3cc003510b70d21fec5bd9dd3d33e0e`, zero local changes. [Sealed VPS evidence](https://github.com/thinkthoughts/Bounded-Failure-Window/tree/374d0420c3cff217c5752306ce6e7c77db8d18ef/rlt-kf-006/evidence/vps-acceptance); all 56 published file hashes independently checked against the manifest. Manifest SHA-256: `108bb8436a9cb05b0f54ca192b3389cee9cd9fe2ff29840a732dfc31965ebce9`. Author reading of the twelve questions remains pending; full SDK/RV is NOT_RUN/deferred. Physical validation is outside this result.

### Reproduction command

About 25 to 35 minutes on two cores, 13 GB of disk, 6 GB of free memory, Python 3.10 or later. The backend paths default to those of the earlier acceptances.

```sh
( set -euo pipefail; export RLT_SDK_PYTHON="${RLT_SDK_PYTHON:-$HOME/.local/share/rlt-sdk-dev3/venv/bin/python}" RLT_SDK_OXILEAN_VERIFY="${RLT_SDK_OXILEAN_VERIFY:-$HOME/.local/share/rlt-backends/oxilean/oxilean-verify}" RLT_SDK_NANODA_PERDECL="${RLT_SDK_NANODA_PERDECL:-$HOME/rlt-sdk-003-acceptance.Oedt2K/nanoda-pinned/rlt-oxi-nanoda-perdecl}"; for f in "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL"; do test -x "$f" || { echo "missing backend: $f"; exit 2; }; done; W=$(mktemp -d "$HOME/kf006-acceptance.XXXXXX"); cd "$W"; git clone -q --branch rlt-kf-006 https://github.com/thinkthoughts/Bounded-Failure-Window src; git -C src -c advice.detachedHead=false checkout -q --detach 16bc82e9c3cc003510b70d21fec5bd9dd3d33e0e; git -C src rev-parse HEAD > source-commit.txt; date -u > timestamp-utc.txt; { uname -a; python3 -V; free -g; } > environment.txt; sha256sum "$RLT_SDK_PYTHON" "$RLT_SDK_OXILEAN_VERIFY" "$RLT_SDK_NANODA_PERDECL" > backend-sha256.txt; rc=0; python3 src/rlt-kf-006/scripts/reproduce.py "$W/run" 2>&1 | tee run.log || rc=$?; find source-commit.txt timestamp-utc.txt environment.txt backend-sha256.txt run.log run/summary.json run/backends.json run/engine-replay.json run/logs -type f 2>/dev/null | sort | xargs sha256sum > SHA256SUMS || true; echo "exit $rc; source $(cat source-commit.txt); evidence in $W"; exit $rc )
```

Accept when all of these hold:

1. the log shows 24 steps PASS;
2. its last line reads `REPRODUCTION PASS (scope engines, commit 16bc82e9c3cc, 0 local changes)`;
3. the closing line begins `exit 0`.

It keeps logs and digests in a new `kf006-acceptance` directory in your home. A step that is killed, times out or is not run makes the overall line `INCONCLUSIVE`: no verdict. With `--core`, `reproduce.py` leaves out the two engine steps.

Lean alone: `cd rlt-kf-006/lean && lake exe cache get && lake build RltKf006`.

## Contents

| Path | Content |
|---|---|
| `lean/ChallengeJ.lean` | **the 30 statements on one page**, admitted: start a review here |
| `lean/RltKf006/Defs.lean` | failure sets and classes, the causal order, errors in time, cyclostationarity, H2′ |
| `lean/RltKf006/Shape.lean` | monotone curves: classes, plateaus, equality, openness |
| `lean/RltKf006/Ends.lean` | nine types of domain; window components |
| `lean/RltKf006/Order.lean` | Theorem 7.2, **Corollary 7.3**, its reverse, the precision sweep |
| `lean/RltKf006/Phase.lean` | cyclostationary sweeps: worst phase, best phase, averages |
| `lean/RltKf006/Realise.lean` | every non-increasing curve is realised |
| `lean/RltKf006/Controls.lean` | counterexamples to altered hypotheses |
| `controls/` | 5 scripts that must fail, each for a registered reason |
| `independent/sweep_independent.py` | independent computation, standard library only |
| `rlt/` | direct engine replay; prepared RLT registrations |
| `evidence/` | sealed developer and independent VPS runs |

## Pins

Thesis PDF `d5e9e884…` at `99ff3d16`; baseline `c1abcf0c`; Lean v4.37.0 (`8ace68f1`); Mathlib `b19a33db`; the accepted packages 001A/B, 001C, 001D, 003 and 004 by path; OxiLean 0.1.7 (`906967a9`); Nanoda `7aa17cf6`, variant `pinned`. Full RLT SDK workspace, RLT statement digests and RLT-RV are deferred by agreement: NOT_RUN.

Code in this directory is offered under the repository's MIT license; the text under CC BY 4.0.
