module

public import AndersonAC.S3WCube.Weighted
public import AndersonAC.S78Local.WeightedLocalEnergy
public import AndersonAC.S78Deviation.Deviation

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The weighted cube estimate in §3 gives both local energy bounds. -/
set_option autoImplicit false
noncomputable section

namespace AndersonAC.SolS78

theorem weighted_local_energy_proof (d : ℕ) (hd : 3 ≤ d) :
    type_of% (AndersonAC.SolS78Local.weighted_local_energy_of_cube_endpoint d hd
      (AndersonAC.AgentS3.weighted_cube_proof hd)) :=
  AndersonAC.SolS78Local.weighted_local_energy_of_cube_endpoint d hd
    (AndersonAC.AgentS3.weighted_cube_proof hd)

theorem localDeviationInput_proof : LocalDeviationInput :=
  AndersonAC.SolS78Deviation.localDeviationInput_of_weightedCube
    (fun _ hd => AndersonAC.AgentS3.weighted_cube_proof hd)

end AndersonAC.SolS78

#print axioms AndersonAC.SolS78.weighted_local_energy_proof
#print axioms AndersonAC.SolS78.localDeviationInput_proof
