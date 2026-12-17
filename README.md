# A four-state Mpemba effect missed by all four triplet tests

[Lean proofs](lean/) · [Scope and assumptions](lean/SCOPE.md) · [Axiom checks for 11 declarations](lean/VERIFICATION.md) · [Replay instructions](lean/REPLAY.md)

For a bath at positive temperature, can the transition rates on every three-level subset exclude faster relaxation from a hotter initial state? These reversible four-state chains give counterexamples to that proposed test. Every triplet fails its rate condition. Yet the hotter preparation has a smaller absolute projection onto the slowest decaying mode, so it lies closer to equilibrium at sufficiently late times. The zero-temperature theorem has different hypotheses.

Eliminating the ground level helps explain the discrepancy. In the slow eigenvector equation the effective couplings among the remaining levels depend on the slow eigenvalue itself. Checking triplets of the original rates misses this dependence. See Section 6 of the [paper](paper/main.tex).

<!-- mathematical-illustration -->
## How can a hotter system overtake a cooler one?

Prepare two copies of a system at different temperatures, then put both in the same colder bath. Each copy can occupy four energy levels. In the example below, the hotter copy’s distribution over those levels starts farther from equilibrium. Watch the gap change sign as the two distributions relax.

At late times, what matters is how much of the slowest decaying pattern each copy started with. The hotter copy has less. Petkov certifies this ordering even though all four ways of choosing three levels fail the proposed rate test. That gives a counterexample to the positive-temperature conjecture of Avitan, Factor and Gelbwaser-Klimovsky. Their zero-temperature theorem still stands.

![The hotter distribution goes from about 3 percent farther from equilibrium to about 1.2 percent closer as the relative distance crosses zero.](docs/intuition/motion.gif)

The crossing near $t=0.662$ comes from numerical evolution of the rational example in total variation distance, while the exact certificate establishes the late-time ordering.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Start with the rational example

Use Python 3.10 or later with the standard library. Run from the repository root.

```sh
python -B paper/anc/check_rational_four_state.py
```

The [rational input](paper/anc/rational_witness.json) uses energy levels $U(0,1,13,150)$. All Boltzmann weights are integer powers of rational numbers. The [checker](paper/anc/check_rational_four_state.py) verifies detailed balance and each triplet inequality, brackets the three nonzero eigenvalues, then bounds the slow left eigenvector by Cramer's rule. The receipt gives `status` equal to `PASS` and a relative amplitude gap between 0.0122379 and 0.0122380.

## Reproduce the other examples

```sh
python -B paper/anc/check_four_state.py
python -B paper/anc/check_robust_four_state.py
```

Write $b_h$ and $b_c$ for the hot and cold projections with the normalization used in each example. The intervals below enclose $|b_c|-|b_h|$. Their positive signs determine the ordering.

| Manuscript result | Computation | Expected gap interval |
| --- | --- | --- |
| Theorem 1 | [First family](paper/anc/check_four_state.py), rational intervals | [0.000278140493, 0.000278354761] |
| Theorem 3 | [Robust example](paper/anc/check_robust_four_state.py) with [input](paper/anc/robust_witness.json), enclosed exponentials | [0.002149647005, 0.002149647790] |
| Proposition 4 | [Rational variant](paper/anc/check_rational_four_state.py), exact fractions | [0.0021536654, 0.0021536656] |

The first family writes `paper/anc/four-state-receipt.json` beside the script. The other two print JSON and accept optional input and output paths. Each script raises an exception on failure even when run with `python -B -O`. The checks concern these explicit witnesses and their late-time slow mode. They do not determine the prevalence of the effect or a universal crossing time.

## Source and attribution

Samuil Petkov, Department of Physics, École normale supérieure, Université PSL. [*A four-state Markovian Mpemba effect in which every triplet test fails*](https://hexagonmath.org/abs/2611.00660v1), Hexagon 2611.00660v1, November 2026. [PDF](https://hexagonmath.org/pdf/2611.00660v1) · [Deposited source](https://hexagonmath.org/src/2611.00660v1) · [ORCID](https://orcid.org/0009-0009-9889-253X)

The files under [paper/](paper/) reproduce the published source without changes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Verify these files against [SHA256SUMS](SHA256SUMS) with `sha256sum -c SHA256SUMS` from the repository root. The hashes match the [Hexagon file record](https://hexagonmath.org/api/v1/works/2611.00660v1/source).
