module

public import General.CorollarySix
public import General.Complete
public import General.Preprint
public import General.WeakDisorder

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Theorem 1 is `Anderson.ac_interval`. It gives an interval of purely
absolutely continuous spectrum for a fixed site law. Proposition 5 is
`Anderson.raw_proposition_five`, and Corollary 6 is `Anderson.corollary_six`.

The versions for independent site variables on an arbitrary probability
space are `Anderson.weak_disorder` and `Anderson.uniform_weak_disorder`.
The latter gives the endpoints and a common coupling threshold. -/
