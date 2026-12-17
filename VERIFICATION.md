# Verification status

All runs were private, on a university cluster (x86-64 Linux), with the pinned Lean 4.35.0 toolchain and Mathlib `56a0058`. The last
four rows used identical inputs. The private job script, which carries
cluster account details, is not included here.

| Check | Job | Result |
| --- | --- | --- |
| Source requirements (module header, line cap) | 17246012 | Passed for 143 Lean files |
| Clean build of `Challenge` and `Solution` from nothing | 17246012 | Passed, 3,390 Lake jobs, 3 m 53 s on 12 cores |
| Exact type of the Solution theorem | 17246012, 17245879 | Passed against a literal restatement, importing `Solution` alone |
| Axioms of the Solution theorem | 17246012, 17245879 | `propext`, `Classical.choice`, `Quot.sound` only |
| Challenge placeholder alone | 17246012, 17245879 | Reports `sorryAx`, as it must |
| `leanchecker` replay of every package module | 17245880 | Passed: exit 0, 142 of 142 modules, 1 m 37 s, peak 47 GB |
| Bundled Comparator (`lake comparator`, sandboxed) | 17246012 | **Passed: "Your solution is okay!"** con-ron accepted 58,408 declarations in verified mode, NanoDa accepted, the Lean kernel accepted |

The whole of job 17246012 (toolchain download, clean build, checks and
Comparator) took 15 m 7 s wall and about 3 CPU hours on 12 cores, with a
peak of 19.4 GB. That is inside the limits of Palomar's standard runner
(16 CPUs, 32 GiB, 5.5 hours, one hour for con-ron).

## What this does and does not establish

The statement in `Challenge.lean` is proved in `Solution.lean` from the three
standard axioms, and three kernels (Lean, NanoDa, con-ron) accept the proof.
This was a private run of the same tool Palomar uses. It is not a Palomar
registration and nobody outside this project has replayed it.

The files under `Spencer/` are a mechanical conversion of a Lean 4.33.1
development with nine proof-term edits for renamed or re-signed Mathlib
lemmas; no statement was edited. All mathematical review so far is by AI
agents. The statement is asymptotic: it gives no explicit `η` or `N`.
