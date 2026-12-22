module

public import AndersonAC.BoundaryFinite.BoundaryFinite

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Proof of the boundary package interface. -/

namespace AndersonAC.Blueprint.Packages

theorem boundary : BoundaryInput := AndersonAC.Boundary.boundary_proof_full

end AndersonAC.Blueprint.Packages
