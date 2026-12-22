module

public import AndersonAC.S9Inf.FiniteInfiniteComparison
public import AndersonAC.S9Shell.CubeShell

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
namespace AndersonAC.SolS9
/- The comparison proof was generalized to take the site law as a parameter. -/
variable [siteLaw : OAI.Anderson.SiteLaw]

theorem finite_infinite_resolvent_comparison_proof :
    AndersonAC.SolS9Inf.FiniteInfiniteComparisonStatement :=
  AndersonAC.SolS9Inf.finite_infinite_comparison_of_shell
    AndersonAC.SolS9Inf.latticeCubeShell_proof

end AndersonAC.SolS9
