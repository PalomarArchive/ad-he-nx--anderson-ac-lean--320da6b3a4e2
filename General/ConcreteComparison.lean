module

public import General.FreeComparison
public import General.ConcreteComparisonUnique

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Comparison of the initial quadratic forms on the actual one-port torus.
The initial comparison constant is independent of the later choice of
layout and threshold. A single physical fixed point suffices for all
upper half-plane solutions of the self-consistency equation.
-/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson AndersonAC.S45
open scoped Matrix

/-- All sufficiently small couplings and sufficiently large tori, uniformly
in energy and in the layout equipped with the graph gradient energy. -/
def UniformComparison (d : ℕ) (e₂ : ℝ) : Prop :=
  ∃ (cut : ℕ) (K : ℝ), 1 ≤ cut ∧ 1 ≤ K ∧
  ∀ {H g C : ℝ} {m : ℕ} {E : ℝ} {r : ℂ},
    K ≤ H → 0 < g → g ≤ 1 → cut ≤ startDepth g → 4 * startDepth g ≤ m →
    E ∈ energyWindow d e₂ → 0 < r.im →
    IsUnit (homogeneous d m E (initial g m) r) →
    (∀ i, (freeState d m g E r).g i i = r) →
    ∀ G : PortCover d m g H C,
      G.boxes.energy = S78.gradientEnergy (S78.nnGraph d m) → FreeComparison G E r

namespace Comparison
variable {d m : ℕ} {g E t : ℝ} {r s : ℂ}

def center (d m : ℕ) (E : ℝ) : CMat (Torus d m) :=
  periodicHamiltonian 0 (fun _ => ⟨0, by norm_num⟩) - (E : ℂ) • 1

theorem center_hermitian (d m : ℕ) (E : ℝ) : (center d m E).IsHermitian :=
  (SolS9.periodicHamiltonian_isHermitian_proof d m 0 (fun _ => ⟨0, by norm_num⟩)).sub
    (by simp [Matrix.IsHermitian])

theorem as_shift (d m : ℕ) (E t : ℝ) (r : ℂ) :
    homogeneous d m E t r = ScalarPoint.shift (center d m E) t r := by
  ext i j
  by_cases h : i = j <;> simp [homogeneous, center, ScalarPoint.shift, h]

theorem fixed_unique (hr : 0 < r.im) (hs : 0 < s.im)
    (hu : IsUnit (homogeneous d m E (initial g m) r))
    (hv : IsUnit (homogeneous d m E (initial g m) s))
    (hfix : ∀ i, (freeState d m g E r).g i i = r)
    (hfix' : ∀ i, (freeState d m g E s).g i i = s)
    (hg : 0 < g) : r = s := by
  have ht : 0 < initial g m := by unfold initial height; positivity
  apply ScalarPoint.unique (center_hermitian d m E) ht _ _ (hfix 0) (hfix' 0) hr hs
  · rw [← as_shift]
    exact Matrix.nonsing_inv_mul _ (hu.map Matrix.detMonoidHom)
  · rw [← as_shift]
    exact Matrix.mul_nonsing_inv _ (hv.map Matrix.detMonoidHom)

theorem graph_energy_eq (d m : ℕ) (b : ℝ) :
    spatialEnergy id b (S78.gradientEnergy (S78.nnGraph d m)) =
      S78.spatialEnergy (S78.nnGraph d m) Finset.univ b := by
  funext f
  simp only [spatialEnergy, S78.spatialEnergy, id_eq, Finset.mem_univ, forall_const,
    l2sq, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]

theorem graph_energy_nonneg (d m : ℕ) {b : ℝ} (hb : 0 < b) (f : Torus d m → ℝ) :
    0 ≤ spatialEnergy id b (S78.gradientEnergy (S78.nnGraph d m)) f := by
  apply Real.sInf_nonneg
  rintro a ⟨α, v, _, rfl⟩
  have h₁ : 0 ≤ l2sq α := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ S78.gradientEnergy (S78.nnGraph d m) v := by
    unfold S78.gradientEnergy
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
    split <;> positivity
  exact add_nonneg h₁ (div_nonneg h₂ hb.le)

theorem of_reference {e₂ : ℝ} (cut : ℕ) (K : ℝ) (hc : 1 ≤ cut) (hk : 1 ≤ K)
    (h : ∀ g, 0 < g → g ≤ 1 → cut ≤ startDepth g →
      ∀ m : ℕ, 4 * startDepth g ≤ m → ∀ E ∈ energyWindow d e₂,
      ∃ s : ℂ, 0 < s.im ∧ IsUnit (homogeneous d m E (initial g m) s) ∧
      (∀ i, (freeState d m g E s).g i i = s) ∧
      formComparable (qform ((freeState d m g E s).D (initial g m)))
        (spatialEnergy id (initial g m ^ 2) (S78.gradientEnergy (S78.nnGraph d m))) K) :
    UniformComparison d e₂ := by
  refine ⟨cut, K, hc, hk, ?_⟩
  intro H g C m E r hH hg hs hcut hm hE hr hu hfix G hgrad
  obtain ⟨s, hp, hv, hf, hcomp⟩ := h g hg hs hcut m hm E hE
  have he := fixed_unique hr hp hu hv hfix hf hg
  subst s
  rw [FreeComparison, hgrad]
  have ht : 0 < initial g m := by unfold initial height; positivity
  intro f
  have hnn := graph_energy_nonneg d m (sq_pos_of_pos ht) f
  obtain ⟨h₁, h₂⟩ := hcomp f
  exact ⟨(div_le_div_of_nonneg_left hnn (zero_lt_one.trans_le hk) hH).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right hH hnn)⟩

end Comparison
end Anderson.Scheduling

