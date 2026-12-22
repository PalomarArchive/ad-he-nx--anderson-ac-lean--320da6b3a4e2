module

public import General.ConcreteDecayTrial
public import General.ConcreteDecayGeometry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Construction of the deterministic spatial input for a trial.
The ambient lattice and initial damping constants determine the
geometric constants. They are independent of the trial residuals. -/
noncomputable section
namespace Anderson.Scheduling.CT
open AndersonAC AndersonAC.S78 AndersonAC.S6 AndersonAC.AgentS78Geo

variable {Ω : Type} [MeasurableSpace Ω] {d m j : ℕ} {L : Finset (Torus d m)}
  {B : Finset L} {t c K c₀ K₀ : ℝ} {r : Ω → L → ℂ} {g0 : Ω → Matrix L L ℂ}
  {order : L ≃ Fin (Fintype.card L)} {q : StoppedTrial (Ω := Ω) B t r g0 order}

theorem PhysicalTrial.geometry (hp : PhysicalTrial q c₀ K₀)
    (hd : 1 ≤ d) (hm : 0 < m) (hc₀ : 0 < c₀) (ht : 0 < t) (ht1 : t ≤ 1)
    (hc : c ≤ SolS6.localizationRate d c₀) (hk : (2 : ℝ)^d ≤ K)
    (hk' : 4 / (3 * c₀) ≤ K) (hmet : LocalMetric q j)
    (hell : (1 / 256) * t ^ (-4 : ℤ) ≤ inspectionRadius j ∧
      inspectionRadius j ≤ 2 * t ^ (-4 : ℤ))
    (hrad : ∃ center, ∀ b ∈ B, physicalDist L center b ≤ t ^ (-(9:ℝ))) :
    TrialGeometry q d c K 9 (physicalDist L) (collapsed q) (inspectionRadius j) := by
  have hemb : Function.Injective (fun a : L => a.val) := Subtype.val_injective
  refine
    { dist_nonneg := fun a b => Nat.cast_nonneg _
      dist_symm := fun a b => by rw [physicalDist,physicalDist,physicalDistance,physicalDistance,
        SimpleGraph.dist_comm]
      dist_triangle := ?_
      dist_self := fun a => by simp [physicalDist,physicalDistance]
      ell_lower := hell.1
      ell_upper := hell.2
      core_ball := hrad
      shells := ?_
      volume := ?_
      metric := hmet
      range_geometry := fun k ω h _ => hp.exterior hm hc₀ ht k ω h
      resolvent_decay := ?_ }
  · intro a b e
    unfold physicalDist physicalDistance
    exact_mod_cast (SolS78.nnGraph_connected_proof (d := d) (m := m)).dist_triangle
  · intro i n
    have h := shell_card hm hd i.val n
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right hk (by positivity)))
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun a : L => a.val) ?_ (fun a _ b _ h => hemb h)
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  · intro i R hR
    have h := ball_card i.val R hR
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right hk (by positivity)))
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun a : L => a.val) ?_ (fun a _ b _ h => hemb h)
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  · intro k ω h _ i l
    have hK : 0 ≤ K := le_trans (by positivity) hk
    refine (hp.decay hm hc₀ ht ht1 k ω h.le i l).trans ?_
    have hcoll : 0 ≤ collapsed q k ω i l := terminalDistance_nonneg _ _ _ _
    apply mul_le_mul (div_le_div_of_nonneg_right hk' (Real.sqrt_nonneg _)) _
      (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) ht.le) hcoll

end Anderson.Scheduling.CT
