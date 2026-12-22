module

public import General.PortDual

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The two spatial comparisons on a live set follow from the
full-torus upper comparison. The extension estimate uses the actual
decomposition provided by each tile of the cover. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem spatial_upper {U : Type} [Fintype U] (site : U → I) {b : ℝ} (hb : 0 < b)
    {Λ : Form I} (hΛ : ∀ v, 0 ≤ Λ v) (f α : U → ℝ) (v : I → ℝ)
    (hf : ∀ i, f i = α i + v (site i)) :
    spatialEnergy site b Λ f ≤ l2sq α + Λ v / b := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro a ⟨β,u,_,rfl⟩
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (div_nonneg (hΛ u) hb.le)
  · exact ⟨α,v,hf,rfl⟩

theorem form_on_live {M : RMat I} {L : Finset I} {N : RMat L} {ε b H : ℝ}
    (hM : constantKernel M) (h : Comparison M L N ε) (he : 0 ≤ ε ∧ ε ≤ 1/2)
    (hb : 0 < b) (hH : 0 < H) {Λ : Form I} (hΛ : ∀ v, 0 ≤ Λ v)
    (hc : formComparable (qform M) (spatialEnergy id b Λ) H)
    (x : L → ℝ) :
    qform N x ≤ (2*H) * spatialEnergy (Subtype.val : L → I) b Λ x := by
  apply (div_le_iff₀' (by positivity : 0 < 2 * H)).mp
  apply le_csInf
  · exact ⟨_,x,0,fun _ => by simp,rfl⟩
  rintro a ⟨α,v,hf,rfl⟩
  let f := fun i => zeroLoad L α i + v i
  have hext (i : L) : f i.val = x i := by simp [f,zeroLoad,hf]
  have ha := spatial_upper id hb hΛ f (zeroLoad L α) v (fun _ => rfl)
  rw [load_two] at ha
  have hu := (hc f).2.trans (mul_le_mul_of_nonneg_left ha hH.le)
  rw [div_le_iff₀' (by positivity)]
  linarith [direct_compare hM h he x f hext]

theorem form_on_extension {d : ℕ} {t b H : ℝ} {dist : I → I → ℝ}
    (G : TileCover (P := I) (I := I) d t b H dist) (hi : G.site = id)
    (hb : 0 < b) (hΛ : ∀ v, 0 ≤ G.energy v) (j : Fin G.count)
    (L : Finset I) (y : Fin (G.dim j) → ℝ) :
    spatialEnergy (Subtype.val : L → I) b G.energy
      (((G.coords j).B.submatrix (Subtype.val : L → I) id) *ᵥ y) ≤ H * l2sq y := by
  obtain ⟨α,v,he,ha⟩ := G.local_split j y
  rw [hi] at he
  refine (spatial_upper _ hb hΛ _ (fun i : L => α i.val) v (fun i => he i.val)).trans ?_
  have hn : l2sq (fun i : L => α i.val) ≤ l2sq α := by
    unfold l2sq
    rw [Finset.sum_coe_sort L (fun i => ‖α i‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  linarith

end Anderson.Sweep
