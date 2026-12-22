# Porting and verification notes

## Inputs

This port uses the preprint [*Random Schrödinger operators and the existence of absolutely continuous spectrum in the Anderson model*](https://zenodo.org/records/25510154) and the accompanying Lean archive from the 22 December 2026 deposit. The SHA-256 digests below identify both files.

| Input | SHA-256 |
| --- | --- |
| Preprint PDF | `80670e04ef35862db7cba3580f664e4f8298803b222407a4096a0182d6e00293` |
| Original Lean ZIP | `4004fdd2795f8afdf5f7c01c9590661694d2f51a6e3f32a9495c97b3f2067817` |

All 1,190 entries in the supplied `SHA256SUMS` matched before adaptation. [Verification/Statements.lean](Verification/Statements.lean) reproduces the deposited statement checks with the `module` header required by Palomar. Run it separately after building the project. The original verification driver and kernel replay commands remain available in the deposit.

| | Deposited development | Palomar port |
| --- | --- | --- |
| Lean | `leanprover/lean4:v4.34.1` | `leanprover/lean4:v4.35.0` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Lake target | `General` | `AndersonChallenge` and `AndersonSolution` |

Palomar’s minimum toolchain for this submission format is Lean 4.35.0-rc2. The port uses the stable 4.35.0 release and its matching Mathlib revision. [The manifest](lake-manifest.json) pins the dependency graph.

## Changes to the library

The [inventory](provenance/sources.tsv) records the source path, original SHA-256, ported SHA-256 and change category for every library file. All 1,177 original library paths are present. `unchanged` denotes byte equality. `module-visibility` denotes a mechanical module header, public imports and an exposed public section. `compatibility` covers the further edits described below. `new` identifies the finite probability helper.

- Lean’s module system requires the public definitions in downstream statements to be accessible. The port exposes the necessary definitions, preserves local proof lemmas where possible and adds explicit Mathlib imports where a formerly transitive import was needed.
- The [finite uniform distribution](AndersonAC/FiniteUniform.lean) is a `PMF.ofFintype` with mass `1 / Fintype.card α` at each point. It preserves the probability mass function used for fair bits and random orderings before passing to measures.
- The complex Poisson kernels and the resolvent transform use Mathlib’s public defining lemmas. Other updates make positivity, integration and norm arguments explicit or remove tactics that run after all goals close.
- In [the prefix induction](General/ConcreteTracePrefix.lean), the coarse coefficient estimate now multiplies the gap inequality by the nonnegative factor $1-\theta$ explicitly. The final linear inequality uses only this bound and $\theta\le 5/8$. This limits memory use in the arithmetic tactics.
- The deposited statements are spread across modules. Lean numbers auxiliary proofs locally, including the witnesses behind numeric literals. In the single challenge file, the four `run_cmd` lines clear only Lean’s `auxLemmasExt` cache at the corresponding module boundaries. This makes the generated names agree without changing any declaration, hypothesis or proof. The uniform reference measure from OpenAI’s module is included before the window definitions for the same reason.
- The challenge restates the definitions needed to interpret the six targets independently of the solution. The proof of `translated_interval` extracts support and density bounds and specializes `Anderson.uniform_weak_disorder`. The remaining wrappers apply the corresponding deposited theorems.

## Local verification

**Checks on this release.** The library incorporates the revised comments from all 174 affected Lean files. A source comparison against the locally tested port found no change to the executable Lean code in the solution import tree, the challenge or the axiom audit. The refreshed inventory records both the input and ported file digests. The source requirements, metadata and Comparator configuration passed the readers from [PalomarSubmission at d066dab](https://github.com/PalomarRegistry/PalomarSubmission/tree/d066dabad07f4926a9cc6e51c0a69424d3305af0).

The additional statement checks in [Verification/Statements.lean](Verification/Statements.lean) are outside both comparison trees. Their expanded hypotheses and conclusions were compared with the definitions of [`IntervalClaim`](General/Band.lean), [`Raw.Version`](General/ConcreteProgramRaw.lean) and [`CorollarySix`](General/UniformRestore.lean). This release has not had a fresh Lean build or kernel replay.

**Prior checks on the same proof code.** All 1,179 modules in the solution import tree and the separate challenge compiled locally with Lean 4.35.0, using the official Mathlib cache for the pinned revision. The local build invoked Lean in dependency order with one thread per module, implicit variables disabled and asynchronous elaboration disabled. The six challenge placeholders are outside the solution import tree.

The [axiom reports](provenance/axioms.txt) cover all six compared statements and the 66 additional declarations. All 72 reports list only `propext`, `Classical.choice` and `Quot.sound`.

Comparator matched the six targets in the [configuration](comparator.json) using Lean 4.35.0 exports of the challenge and solution. The export list was computed with the pinned pipeline and the 26 primitive targets from that toolchain. Con-Ron accepted 85,348 declarations, and NanoDa and the Lean kernel also accepted the solution.

**Local replay limitation.** Bubblewrap could not open a `NETLINK_ROUTE` socket in this environment. The local run used `lake comparator` on prebuilt exports with its inner sandbox disabled. The repository’s [verification script](scripts/verify-comparator.sh) retains the default sandbox. The official full preflight and registry review remain pending. These machine checks concern the formal statements and their proofs. They do not constitute peer review of the manuscript.

## Reproducing the checks

Use the [commands in the README](README.md#verification). To run the registry’s source, comparison and metadata readers locally, install the Python requirements from the [pinned pipeline](https://github.com/PalomarRegistry/PalomarSubmission/tree/d066dabad07f4926a9cc6e51c0a69424d3305af0) in a separate environment and run the following command with a trusted checkout.

```bash
python3 scripts/check-project.py --registry /path/to/PalomarSubmission
```

The project check verifies the inventory, import closure, dependency pins, challenge limits and declaration lists. The axiom audit includes the 66 distinct declarations from the original axiom reports. The project-specific checks complement the full Palomar workflow. Posting an entry to the registry and obtaining a review are separate steps.
