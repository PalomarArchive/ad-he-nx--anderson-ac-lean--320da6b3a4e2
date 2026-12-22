# Random Schrödinger operators and the existence of absolutely continuous spectrum in the Anderson model

**Adam Henriksson** · [Preprint and Lean archive](https://zenodo.org/records/25510154) · [Proof sources and credits](Attribution/CHANGES.md)

For $d\ge 3$, consider $H=A+\lambda V$ on $\ell^2(\mathbb Z^d)$, where $A$ is nearest-neighbour adjacency and the $V_x$ are independent with a common bounded, compactly supported density. Each sufficiently small fixed $\lambda>0$ gives, almost surely, purely absolutely continuous spectrum on an explicit open interval $J$. Every nonempty open subinterval of $J$ has positive spectral mass at the origin.

For $0<e_2<1/100$ and mean $a_\mu$, the interval is

$$
J=\lambda a_\mu+
\begin{cases}
-6+(e_2/2,e_2) & d=3,\\
-2d+(1/200,1/100) & d\ge4.
\end{cases}
$$

With the support in $[-R,R]$ and the density bounded by $B$, **one coupling threshold works for all such laws**. The probability-one event may depend on the law and the fixed coupling. The support may be disconnected.

## What the proof uses

Revealing one more binary digit of a uniform variable divides the conditional variance by four. For a general density, the proof sets aside a component of arbitrarily small mass and constructs a sequence of finite observations of the remaining component with the same variance reduction. The construction controls the size of every increment. It supplies the randomness needed for the finite-volume argument.

The proof then constructs diagonal perturbations on periodic lattices and transfers the resulting lower bounds on the imaginary part of the Green function to the infinite lattice. The [uniform moment estimate](General/UniformGram.lean), [martingale construction](General/UniformSplit.lean), [finite-volume bounds](General/UniformFinite.lean) and [restoration of scale and mean](General/UniformRestore.lean) track the dependence on $R$ and $B$.

## Formal statements

[AndersonChallenge.lean](AndersonChallenge.lean) states the six targets using Mathlib alone. [AndersonSolution.lean](AndersonSolution.lean) imports the proofs through [General.lean](General.lean). The paper’s three main results correspond to these declarations in the deposited proof.

| Paper | Proof in the archive | Scope |
| --- | --- | --- |
| Theorem 1 | [`Anderson.ac_interval`](General/Complete.lean) | The explicit translated interval for a fixed law. |
| Proposition 5 | [`Anderson.raw_proposition_five`](General/Preprint.lean) | Common certificate bounds across the energy window, with pointwise convergence in energy. |
| Corollary 6 | [`Anderson.corollary_six`](General/CorollarySix.lean) | One coupling threshold for all laws satisfying the two bounds. |

The six Palomar comparisons below use the namespace `AndersonPalomar`. The fixed-law and uniform spectral comparisons allow arbitrary probability spaces.

| Paper | Declaration | Conclusion |
| --- | --- | --- |
| Theorem 1 | `translated_interval` | The displayed interval for a fixed law, obtained by specializing Corollary 6. |
| Theorem 1 | [`weak_disorder`](General/WeakDisorder.lean) | Existence of an interval for arbitrary independent realizations, including a nonzero vector with globally absolutely continuous spectral measure. |
| Proposition 5 | `measurable_event` | Measurability of the finite certificate event for either hopping sign. |
| Proposition 5 | [`raw_proposition_five`](General/Preprint.lean) | For mean zero and variance one, a common set of certificate bounds works throughout the window. At each energy the success probability tends to one. |
| Proposition 5 | [`raw_eventual_half`](General/Preprint.lean) | At each energy the probability is eventually at least one half. The starting scale can depend on the energy. |
| Corollary 6 | [`uniform_weak_disorder`](General/CorollarySix.lean) | A single threshold precedes the choice of site law, probability space and independent realization. |

The operator is specified by its action at each lattice site. A vector’s spectral measure is the unique finite measure with the prescribed moments. Every such measure is absolutely continuous after restriction to $J$. The formal statement also gives spectral inclusion of $J$ and the origin-mass conclusion separately.

## Verification

The [deposited project](https://zenodo.org/records/25510154) pins Lean **4.34.1** and Mathlib [`d13f23b`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). This port pins Lean **4.35.0** and Mathlib [`56a0058`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). See [porting notes](PORTING.md) and the [file inventory](provenance/sources.tsv).

With Git, elan and Python 3.11 or later, run from the project root on a 64-bit machine.

```bash
python3 scripts/check-lean-sources.py
python3 scripts/check-project.py
lake exe cache get
LEAN_NUM_THREADS=3 lake build
lake env lean -j1 Verification/Statements.lean
python3 scripts/check-axioms.py
```

The [statement checks](Verification/Statements.lean) expand the quantifiers in Theorem 1, Proposition 5 and Corollary 6. They also check the case $R=B=1$.

The six `sorry` placeholders in the challenge mark the statements for comparison. The solution has a separate import tree. [Audit.lean](Audit.lean) checks the six solutions and 66 further declarations selected by the original verification files. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap enabled, run `bash scripts/verify-comparator.sh` for local comparison and kernel replay. The [manual preflight](.github/workflows/preflight.yml) runs the full Palomar checks with [comparator.json](comparator.json) when the person launching it confirms the responsible author or maintainer role. With the box unchecked, only the source checks run. The [metadata](formalization.yaml) records the correspondence to the paper and the scope of the checks.

The [verification record](PORTING.md#local-verification) distinguishes the checks on this release from the prior compilation and kernel replay of the unchanged proof code. The local replay used prebuilt exports without nested Bubblewrap. The official preflight remains pending.

## Attribution and licence

The proof extends the uniform-disorder argument of OpenAI and adapts [Yao Xu’s Lean formalization](https://github.com/cadamcat/anderson-ac-lean4/tree/27247591f6ccabad193e530c2babcffe4fc7fd96). The finite certificates use OpenAI’s definitions. The spectral analysis incorporates work from LeanPool, Spectra and Tau Ceti. The [source credits](THIRD_PARTY.md) identify the upstream revisions, notices and licences.

The Lean code is distributed under the [Apache License 2.0](LICENSE). The preprint acknowledges AI assistance with the research, programs and draft, with the principal AI contribution to the proof from GPT-6.3 Astra.

## Versions

[v1](https://zenodo.org/records/25262470) · [v2](https://zenodo.org/records/25422745) · [v3](https://zenodo.org/records/25437845) · [v4](https://zenodo.org/records/25507150) · [v5](https://zenodo.org/records/25508446) · [v6](https://zenodo.org/records/25510154)
