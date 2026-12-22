module

public import General.ConcreteComparison
public import AndersonAC.AgentS78.Comparators

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Physical comparison at the first sweep. Use the same uniform constants as
the homogeneous Fourier construction, before passing to pointwise
existence of a starting state. The proof uses no assumptions about later
deletions or the random sample.
-/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson AndersonAC.S45
open scoped Matrix

namespace Comparison
variable {d m : ℕ} {g E t : ℝ} {r : ℂ}

private theorem center_eq (d m : ℕ) (E : ℝ) :
    center d m E = S3.freeHopping (d := d) (L := sideLength m) - (E : ℂ) • 1 := by
  have hh : periodicHamiltonian (d := d) (m := m) 0 (fun _ => ⟨0, by norm_num⟩) =
      S3.freeHopping (d := d) (L := sideLength m) := by
    funext x y
    simp [periodicHamiltonian, S3.freeHopping, torusBasisVector, S3.basisStep]
    rfl
  rw [center, hh]

private theorem matrix_eq (d m : ℕ) (E t : ℝ) (r : ℂ) :
    homogeneous d m E t r =
      S3.initialMatrix (d := d) (L := sideLength m) E t r := by
  rw [as_shift, ScalarPoint.shift, center_eq, S3.initialMatrix, add_smul, sub_add_eq_sub_sub]

theorem free_energy (hg : 0 < g) (hu : IsUnit (homogeneous d m E (initial g m) r)) :
    qform ((freeState d m g E r).D (initial g m)) =
      S78.endpointEnergy (AgentS78.initialEndpoint d m E (initial g m) r)
        (fun _ => r) (initial g m) := by
  have ht : 0 < initial g m := by unfold initial height; positivity
  have hs : (center d m E).IsSymm := by
    rw [center_eq]
    exact (Matrix.IsSymm.ext fun i j => S3H.freeHopping_symm j i).sub (Matrix.isSymm_one.smul _)
  have he : (homogeneous d m E (initial g m) r).IsSymm := by
    rw [as_shift, ScalarPoint.shift]
    exact hs.sub (Matrix.isSymm_one.smul _)
  let u := freeState d m g E r
  have hu' : u.g.IsSymm := by
    change ((homogeneous d m E (initial g m) r)⁻¹)ᵀ = _
    rw [Matrix.transpose_nonsing_inv, he.eq]
    rfl
  have hward : u.ward (initial g m) := by
    refine no_reserve_ward (center d m E) (fun _ => r) (fun _ => 0) _ ht
      (center_hermitian d m E) u rfl hu' ?_
    have hmat : center d m E -
        Matrix.diagonal (stepValue (fun _ => r) (fun _ => 0) (initial g m)) =
        homogeneous d m E (initial g m) r := by
      rw [as_shift, ScalarPoint.shift]
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [h, stepValue]
    rw [hmat]
    exact Matrix.nonsing_inv_mul _ (hu.map Matrix.detMonoidHom)
  have heq : (AgentS78.initialEndpoint d m E (initial g m) r).g = u.g := by
    change _ = (homogeneous d m E (initial g m) r)⁻¹
    rw [matrix_eq]
    rfl
  funext f
  rw [AgentS78.S45_qform_D u _ hu' hward, S78.endpointEnergy, S78.wardEnergy,
    S78.normalizedInverse, heq]
  rfl

theorem comparable_of_stage {cP CP cL CL C₀ K : ℝ} (hg : 0 < g) (hs : g ≤ 1) (hm : 0 < m)
    (hu : IsUnit (homogeneous d m E (initial g m) r))
    (hcP : 0 < cP) (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀)
    (hK : max C₀ CL ≤ K)
    (hK' : (min cL (1 / (2 * (CP * CP))) / 2)⁻¹ ≤ K)
    (hdamp : S78.IsDampedEndpoint (AgentS78.initialEndpoint d m E (initial g m) r)
      (fun _ => r) (initial g m))
    (hstage : S78.StageBounds d m (startDepth g) (startDepth g) (Scales.factor g)
      cP CP cL CL C₀ (AgentS78.initialEndpoint d m E (initial g m) r) (fun _ => r)) :
    formComparable (qform ((freeState d m g E r).D (initial g m)))
      (spatialEnergy id (initial g m ^ 2) (S78.gradientEnergy (S78.nnGraph d m))) K := by
  let s := AgentS78.initialEndpoint d m E (initial g m) r
  have ha : s.active = Finset.univ := rfl
  have hn : s.active.Nonempty := ⟨0, Finset.mem_univ _⟩
  have ht : 0 < initial g m := by unfold initial height; positivity
  have he : S78.stageScale (Scales.factor g) (startDepth g) m = initial g m := start_scale g m
  have hd : S78.IsDampedEndpoint s (fun _ => r)
      (S78.stageScale (Scales.factor g) (startDepth g) m) := by
    rw [he]
    exact hdamp
  have H := AgentS78.initial_comparison_of_stageBounds hm (Scales.factor_range hg hs)
    s (fun _ => r) hd hn hcP hcL hCL hC₀ hstage
  rw [he, ha, ← sq, ← graph_energy_eq] at H
  rw [free_energy hg hu]
  intro f
  have hnn := graph_energy_nonneg d m (sq_pos_of_pos ht) f
  obtain ⟨lo, hi⟩ := H f
  constructor
  · rw [← div_eq_inv_mul] at lo
    exact (div_le_div_of_nonneg_left hnn (lt_max_of_lt_left hC₀) hK).trans lo
  · exact hi.trans (mul_le_mul_of_nonneg_right hK' hnn)

end Comparison

/-- Only the two deterministic free resolvent estimates are used. -/
theorem uniformComparison_of_resolvent
    (hB : S3.BottomResolventStatement) (hLD : S3.LargeSymbolDecayWStatement)
    {d : ℕ} {e₂ : ℝ} (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    UniformComparison d e₂ := by
  obtain ⟨cut, cP, CP, cL, CL, C₀, hcut, hcP, _, hcL, hCL, hC₀, H⟩ :=
    AgentS78.initial_stage_strong hB hLD hd e₂ he
  let K := max 1 (max (max C₀ CL) ((min cL (1 / (2 * (CP * CP))) / 2)⁻¹))
  refine Comparison.of_reference cut K hcut (le_max_left _ _) ?_
  intro g hg hs hn m hm E hE
  obtain ⟨ρ, _, hr⟩ := H _ hn m hm _ (Scales.factor_range hg hs)
  obtain ⟨hdamp, hstage, _, hi, hfix, _⟩ := hr E hE
  have ht : S78.stageScale (Scales.factor g) (startDepth g) m = initial g m := start_scale g m
  rw [ht] at hdamp hstage hi hfix
  have hp := hcP.trans_le (hstage.1 0 (Finset.mem_univ _)).2.1
  have hu : IsUnit (homogeneous d m E (initial g m) (ρ E)) := by
    rw [Comparison.matrix_eq]
    exact ⟨⟨_, _, hi.1, hi.2⟩, rfl⟩
  refine ⟨ρ E, hp, hu, ?_, Comparison.comparable_of_stage hg hs (by omega) hu
    hcP hcL hCL.le hC₀ (le_max_of_le_right (le_max_left _ _))
      (le_max_of_le_right (le_max_right _ _)) hdamp hstage⟩
  intro i
  change (homogeneous d m E (initial g m) (ρ E))⁻¹ i i = _
  rw [Comparison.matrix_eq]
  exact hfix i

end Anderson.Scheduling

