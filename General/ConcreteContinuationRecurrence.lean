module

public import AndersonAC.AgentS6.TrialStep

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Propagating a column of the final inverse through the heat updates.
The remaining perturbation loses exactly one coordinate at each update.
At stopping, only the core is left in the perturbation. -/
noncomputable section
namespace Anderson.Sweep.HeatChange
open Matrix AndersonAC AndersonAC.S6

variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSpace Ω] {t : ℝ} {B : Finset I}
  {a : Ω → I → ℂ} {G : Ω → Matrix I I ℂ} {order : I ≃ Fin (Fintype.card I)}

def Column (A : Finset I) (g : Matrix I I ℂ) (δ v : I → ℂ) (j : I) : Prop :=
  ∀ i ∈ A, v i = g i j - ∑ k ∈ A, g i k * (δ k * v k)

theorem Column.remove {A : Finset I} {g g' : Matrix I I ℂ} {δ v : I → ℂ} {j x : I}
    (h : Column A g δ v j) (hx : x ∈ A) (hj : j ∈ A.erase x)
    (hu : 1 + δ x * g x x ≠ 0)
    (he : ∀ i ∈ A.erase x, ∀ k ∈ A.erase x,
      g' i k = g i k - δ x * g i x * g x k / (1 + δ x * g x x)) :
    Column (A.erase x) g' δ v j := by
  let W (i : I) := ∑ k ∈ A.erase x, g i k * (δ k * v k)
  have hc (i) (hi : i ∈ A) : v i = g i j - (g i x * (δ x * v x) + W i) := by
    rw [h i hi,← Finset.add_sum_erase _ _ hx]
  intro i hi
  let z := δ x * g i x / (1 + δ x * g x x)
  have hz (k) (hk : k ∈ A.erase x) : g' i k = g i k - z * g x k := by
    rw [he i hi k hk]
    unfold z
    ring
  have hw : (∑ k ∈ A.erase x, g' i k * (δ k * v k)) = W i - z * W x := by
    unfold W
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz k hk]
    ring
  rw [hw,hz j hj]
  have h₁ := hc i (Finset.mem_of_mem_erase hi)
  have h₂ := hc x hx
  have h₃ : z * (1 + δ x * g x x) = δ x * g i x := div_mul_cancel₀ _ hu
  linear_combination h₁ - z * h₂ + v x * h₃

variable (q : StoppedTrial (Ω := Ω) B t a G order) (ω : Ω)

theorem latest (k : ℕ) (hk : k ≤ q.stop ω)
    (i j : (q.state k ω).active) :
    (q.state k ω).hatG i j = trialInverse t (a ω) (q.state k ω) i j := by
  cases k with
  | zero => rw [q.start_entries,q.initial_inverse]
  | succ k =>
    obtain ⟨_,_,_,_,_,hm⟩ := q.heat k ω hk
    rw [hm, dite_eq_left i.property, dite_eq_left j.property]
    abel

theorem heat_column (ht : 0 < t) (ha : ∀ i, 0 < (a ω i).im) (δ v : I → ℂ) (j : I)
    (hj : ∀ k ≤ q.stop ω, j ∈ (q.state k ω).active)
    (hδ : ∀ k < q.stop ω, δ (q.pivot k ω) =
      (q.residual k ω:ℂ) + (t:ℂ)*a ω (q.pivot k ω))
    (h : Column Finset.univ (G ω) δ v j)
    (k : ℕ) (hk : k ≤ q.stop ω) :
    Column (q.state k ω).active (q.state k ω).hatG δ v j := by
  induction k with
  | zero => rw [q.initial_active,q.start_entries]; exact h
  | succ k ih =>
    have hstep := q.heat k ω hk
    obtain ⟨hx,hunit,hu⟩ := AgentS6.trial_heat_step ht (a ω) ha hstep
    obtain ⟨_,_,he,_⟩ := hstep
    have hk' : k ≤ q.stop ω := Nat.le_of_succ_le hk
    have hx' := latest q ω k hk' ⟨q.pivot k ω,hx⟩ ⟨q.pivot k ω,hx⟩
    rw [he]
    refine (ih hk').remove hx (he ▸ hj (k+1) hk) ?_ ?_
    · rw [hδ k hk]
      exact fun he => hunit (by rw [← hx']; exact he)
    · intro i hi l hl
      have hi' := Finset.mem_of_mem_erase hi
      have hl' := Finset.mem_of_mem_erase hl
      have hi₀ : i ∈ (q.state (k+1) ω).active := he.symm ▸ hi
      have hl₀ : l ∈ (q.state (k+1) ω).active := he.symm ▸ hl
      have h₁ := hu ⟨i,hi₀⟩ ⟨l,hl₀⟩ hi' hl'
      rw [← latest q ω _ hk,← latest q ω _ hk',← latest q ω _ hk',
        ← latest q ω _ hk',← latest q ω _ hk'] at h₁
      rw [hδ k hk]
      exact h₁

end Anderson.Sweep.HeatChange
