module

public import General.PortComparison
public import General.PhysicalShell

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The coordinates of a local cube span every charge on its ports.
Consequently the inner-site count is bounded by the coordinate
dimension. No separate volume allowance for inner sites is required. -/
noncomputable section
namespace Anderson.Scheduling
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {d m : ℕ} {b t H g : ℝ}

theorem port_count {Q : LocalCube I I} {n : ℕ} (a : LocalCoordinates Q b n) :
    Q.ports.card ≤ n := by
  have hh : Function.Surjective a.alpha.mulVecLin := by
    intro z
    obtain ⟨w,hw,_⟩ := a.complete z 0 (by simp [neutral])
    exact ⟨w,hw⟩
  have h := LinearMap.finrank_le_finrank_of_surjective hh
  simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using h

theorem inner_count {dist : I → I → ℝ}
    (G : TileCover (P := I) (I := I) d t b H dist) (i : Fin G.count) :
    (G.inner i).card ≤ G.dim i :=
  (Finset.card_le_card (G.inside i).2).trans (port_count (G.coords i))

theorem cover_energy {dist : I → I → ℝ}
    (G : TileCover (P := I) (I := I) d t b H dist) (hH : 0 < H) (v : I → ℝ) :
    0 ≤ G.energy v := by
  have h := G.kernel_energy 1 zero_lt_one le_rfl 0 v
  have hz : 0 ≤ H * (power 1 (-(d:ℝ)) * l2sq (0 : I → ℝ) +
      power 1 (-(d:ℝ)-2) * G.energy v) := by
    apply le_trans _ h
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hh := nonneg_of_mul_nonneg_right hz hH
  simpa [power,l2sq] using hh

theorem volume_rate (d : ℕ) (hg : 0 < g) (hs : g ≤ 1) (hm : startDepth g ≤ m) :
    power (initial g m) (-6 * (d:ℝ)) ≤ 4^(6*d) * (width d g : ℝ) := by
  obtain ⟨ht,_,hu⟩ := initial_bracket hg hs hm
  have he : -6 * (d:ℝ) = -((6*d : ℕ):ℝ) := by push_cast; ring
  unfold width
  change (initial g m) ^ (-6 * (d:ℝ)) ≤ _
  rw [he,Real.rpow_neg ht.le,Real.rpow_natCast,← inv_pow]
  apply le_trans (pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hu.le (6*d))
  push_cast
  rw [← pow_mul,← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun n : ℕ => (4:ℝ)^n) (by ring))

end Anderson.Scheduling
