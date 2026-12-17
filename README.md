# Large sign matrices have discrepancy above $\sqrt{81/50}\,\sqrt n$

For a real $n\times n$ matrix $A$ let $\mathrm{disc}(A)=\min_{x\in\{-1,1\}^n}\|Ax\|_\infty$,
and let $S_n$ be the largest value of $\mathrm{disc}(A)/\sqrt n$ over $n\times n$
matrices with entries $\pm1$. This package proves

$$\liminf_{n\to\infty} S_n > \sqrt{81/50}=\frac{9}{5\sqrt2}\approx 1.2728 .$$

The exported form: there are $\eta>0$ and $N$ such that every order $n\ge N$
has a sign matrix $A$ with $\|Ax\|_\infty>(\sqrt{81/50}+\eta)\sqrt n$ for every
signing $x$. Sign matrices have entries in $[-1,1]$, so the same bound holds for
the liminf of $D_n$, the corresponding quantity over $[-1,1]^{n\times n}$ in the
remarks on constant [10c](https://teorth.github.io/optimizationproblems/constants/10c.html)
of the optimization constants collection.

This is an asymptotic statement. It gives no value for $N$ or $\eta$, says
nothing about any single order, and does not change the lower bound
$5/\sqrt8$ on the constant itself.

[Challenge](Challenge.lean) states the target with Mathlib notions only and
one comparison placeholder. [Solution](Solution.lean) proves
`Spencer10c.eventual_sign_lower_bound_sqrt_81_div_50` without importing Challenge.
The 141 modules under [Spencer](Spencer) hold the proof.
[PORT.sha256](PORT.sha256) pairs each of them with the hash of its source
in the original Lean 4.33.1 development.

## The argument

Start from any Hadamard matrix and double repeatedly, each time joining two
copies after independent uniform signed row permutations. A first moment over
signings shows that with high probability no signing keeps all row sums small.
The cost of a signing is controlled by a local probability rate for the
empirical law of the normalized row sums. An entropy-power bound obtained from
a geometric Brascamp–Lieb inequality and an escape estimate bounds that rate
from below. The last step, which fixes the constant, tests the two-row
coupling with two extremal atoms and a continuous positive integral kernel.
Dense orders reach all sufficiently large $n$ by padding.

The modules under `Spencer/Global` prove an all-order upper bound $2.771$ by
the method of Alex Gu. It is used only to know that $S_n$ is bounded, which
the real-valued liminf in the intermediate statement needs. The exported
statement does not mention it.

## Credit

Evan Sinclair Smith directed the research. OpenAI Codex agents developed and
formalized the proof and reviewed it. Anthropic Claude ported it to Lean
4.35.0 and the module system and prepared this package. All review so far
is by AI agents. There is no external referee.

[Reis and Song](https://arxiv.org/abs/2609.34471) and
[Alex Gu](https://github.com/teorth/optimizationproblems/pull/843) obtained
explicit asymptotic bounds above one from randomized perturbations of Hadamard
constructions. Gu's value is $1.00251$. This proof keeps Gu's first moment
over signings and dense Hadamard orders.

Several ideas have precedents in work on other discrepancy questions.
The [15 November matching note](https://github.com/luckyseoul/quadratic-minmax-limit/blob/25cc75f7288a410c40b35106ec6426061a0b661b/evidence/NOTE_2026-11-15_RANDOM_MATCHING_CRYSTALS.md)
in the luckyseoul repository uses recursive Hadamard doubling and random matching.
Rob Sneiderman with Astra 6.3, in
[Strict asymptotic bounds for quadratic sign discrepancy](https://github.com/Robby955/mo-413935-research/blob/f67692ecd8ff441cd98453bc5b0e680009cfe39b/paper/strict_bounds.tex)
and [Counting close matches in quadratic sign discrepancy](https://github.com/Robby955/mo-413935-research/blob/4a92ca40e810cf069dd40d13b98ad92f7c7a27ee/paper/close_matches.tex),
uses random Hadamard merges, permutation types, smoothed entropy and Gaussian limits.
The [13 December signed-shuffle note](https://github.com/luckyseoul/quadratic-minmax-limit/blob/b66961ffb9407b8272ff1f6ecfc93bcdda9eb72f/evidence/NOTE_2026-12-13_GAUSSIAN_SHUFFLE_BOUND.md)
in the same repository states a $0.995$ switching bound. By our own deduction,
which the note's author has not checked, that statement for arbitrary leaves
would imply discrepancy at least $(200/199)\sqrt n$ for Hadamard matrices at
dense orders, which is above $1.00251$. Those drafts have not been reviewed
here. No priority is claimed for the shuffle construction or
for the existence of a gap above one.

## Port

The Lean 4.33.1 sources were converted mechanically. Each file gained the
`module` keyword, public imports and one exposed public section. Twelve
edits were needed for the newer Mathlib and Lean. None changes a statement.
Four replace `Finset.prod_le_prod` and `Finset.prod_le_one` by their new names
`Finset.prod_le_prod₀` and `Finset.prod_le_one₀`. One raises the elaboration
budget of an integer table in `Spencer/Global/BivarResidual.lean`. The other
seven, under `Spencer/Asymptotic`, adapt proof terms to changed signatures of
`ProbabilityMeasure.map`, `Measure.map_smul`,
`tendstoInMeasure_of_tendsto_eLpNorm` and to the removal of
`Measure.isProbabilityMeasure_map`.

## Reproduction

Use the pinned Lean 4.35.0 toolchain and manifest on Linux with bubblewrap.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge Solution
bash scripts/verify-comparator.sh
```

See [VERIFICATION.md](VERIFICATION.md) for what has and has not been run.
A local source check or direct compilation alone does not establish a
registry verification result.

## License

Copyright 2026 Evan Sinclair Smith. Original contributions are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) and [third-party licenses](licenses/README.md)
for upstream credit and terms.
