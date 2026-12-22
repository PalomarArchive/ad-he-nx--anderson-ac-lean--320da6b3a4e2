# Sources and attribution

## Paper and proof

[*Random Schrödinger operators and the existence of absolutely continuous spectrum in the Anderson model*](https://zenodo.org/records/25510154) · [Version history](README.md#versions)

The manuscript is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying Lean archive includes the [Apache License 2.0](LICENSE).

The original [source credits and modifications](Attribution/CHANGES.md) accompany the port. The mathematical starting points are Barry Simon’s *Schrödinger operators in the twenty-first century* (2000), Example 2.1 and Problem 1, and OpenAI’s [*Absolutely continuous spectrum for weak-disorder Anderson models in dimensions at least three*](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Absolutely-Continuous-Spectrum-for-Weak-Disorder-Anderson-Models-in-Dimensions-at-Least-Three-September-23-2026/paper.pdf) (23 September 2026). The extension here treats bounded, compactly supported densities.

| Source | Contribution |
| --- | --- |
| [Yao Xu, anderson-ac-lean4](https://github.com/cadamcat/anderson-ac-lean4/tree/27247591f6ccabad193e530c2babcffe4fc7fd96) | Lean formalization of OpenAI’s uniform-disorder result. This project adapts the finite-volume and spectral arguments and uses the operator and spectral-measure definitions. See the [authorship statement](https://github.com/cadamcat/anderson-ac-lean4/blob/27247591f6ccabad193e530c2babcffe4fc7fd96/AUTHORS.md), [licence](https://github.com/cadamcat/anderson-ac-lean4/blob/27247591f6ccabad193e530c2babcffe4fc7fd96/LICENSE) and [third-party credits](https://github.com/cadamcat/anderson-ac-lean4/blob/27247591f6ccabad193e530c2babcffe4fc7fd96/THIRD_PARTY.md). |
| [OpenAI, math](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean) | Certificate definitions, torus conventions and polar integration. See the [original notice](Attribution/OAI-LICENSE). |
| [LeanPool](https://github.com/LeanPool/lean-pool/tree/e41941e04db5ee7cce773e64203765566b04a416) and Spectra | Functional calculus and projection-valued measures through Xu’s development. The source files retain the notices for Kitware, Inc. and the Spectra Formalization Project, including the credits to Jon Crall, Claude Opus 5 and Adam Bornemann. See the [Spectra notice](Attribution/Spectral-LICENSE). |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/1892f4f4d83ca0f67f88a6add28b2cea82747f32) | Herglotz–Nevanlinna representation and supporting lemmas, through Xu’s development. |

See [PORTING.md](PORTING.md) for the changes specific to this version. All copyright notices in the proof sources are retained.

## Verification tools

The source scanner and comparison runner come from [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6), under its [Apache 2.0 licence](licenses/Apache-PalomarTemplate.txt). The workflow uses [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/d066dabad07f4926a9cc6e51c0a69424d3305af0). The project and axiom checks adapt scripts from [ad-he-nx/babai-invariant-groups-lean](https://github.com/ad-he-nx/babai-invariant-groups-lean/tree/44a9ccb68ce8661bb326ede32d7da15c287978e5) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The adaptations include a new inventory, declaration list and audit parser. Mathlib and the other external dependencies retain their respective licences.

## AI assistance

The preprint credits AI assistance with the research, programs and draft, with the principal AI contribution to the proof from GPT-6.3 Astra. OpenAI Codex (GPT-6) assisted with the Lean port, comparison statements and proofs, local checks and submission materials.
