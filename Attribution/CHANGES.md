# Source credits and modifications

This distribution adapts code under the [Apache License 2.0](../LICENSE). The source files retain their copyright and authorship notices.

- [Yao Xu's anderson-ac-lean4](https://github.com/cadamcat/anderson-ac-lean4/tree/27247591f6ccabad193e530c2babcffe4fc7fd96) supplies the selected `AndersonAC` modules and proofs adapted in `General`. Xu formalized the uniform-disorder argument of OpenAI, [*Absolutely Continuous Spectrum for Weak-Disorder Anderson Models in Dimensions at Least Three*](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Absolutely-Continuous-Spectrum-for-Weak-Disorder-Anderson-Models-in-Dimensions-at-Least-Three-September-23-2026/paper.pdf) (September 23, 2026).
- [OpenAI's mathematics library](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean) supplies the Anderson certificate definitions in `OAI` and the polar integration argument adapted in `AndersonAC/S3/PolarIntegration.lean`. See [OAI-LICENSE](OAI-LICENSE).
- [LeanPool](https://github.com/LeanPool/lean-pool/tree/e41941e04db5ee7cce773e64203765566b04a416) supplies the bounded Borel functional calculus and projection-valued measure ported through Xu's project into `AndersonAC/Spectral`. The files credit Kitware, Inc. and the Spectra Formalization Project, including Adam Bornemann. See [Spectral-LICENSE](Spectral-LICENSE).
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/1892f4f4d83ca0f67f88a6add28b2cea82747f32) supplies the Herglotz–Nevanlinna representation and supporting lemmas ported through Xu's project into `AndersonAC/BoundaryFinite/Nevanlinna.lean`.
- [Mathlib](https://github.com/leanprover-community/mathlib4) and its supporting packages are external dependencies pinned by [the Lake manifest](../lake-manifest.json).

References to numbered TeX source files in the adapted modules follow the OpenAI manuscript. Paths in the source credits refer to the repositories linked above.

The adaptations in `AndersonAC` narrow imports, expose bounds for the initial Fourier estimates and scalar updates, and parameterize the site distribution in the spectral averaging and infinite-volume arguments. In particular, the modules under `S9` and related directories propagate the one-site density bound through the expected rank estimate and spectral conclusion. Comments have been edited to reflect the modules included here.

The proofs in `General` adapt Xu's matrix updates, stopping rules, geometric comparisons and finite-volume construction to bounded compactly supported densities. They use a two-component decomposition, martingale increments with prescribed conditional variances, preliminary deletions, and measurable completion of the partial diagonal during clearing. The spectral argument restores the original scale, energy shift and hopping sign.
