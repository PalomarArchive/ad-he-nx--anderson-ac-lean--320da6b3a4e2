module

public import General.SignLaw
public import General.BlockOrder

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Concrete fallback signs from the scheduling tape. A separate cell
is available for every retry. The main field is unchanged. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC.Monitor
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Law} {p : ℝ} (W : Split P p)

def coin (k : ℕ) := slotCode 2 (2*k) 0

theorem coin_injective : Function.Injective coin :=
  by intro i j h; have := (slotCode_eq.mp h).2.1; omega

def sides (k : ℕ) : Fin 2 ≃ Fin (capacity (coin k) + 1) :=
  finCongr (by rw [coin,capacity_eq (by decide : 0 < 2)])

def plus (k : ℕ) : Set (Trial capacity ι) :=
  {ω | ω.1 (coin k) = sides k 0}

def flip (k : ℕ) : Trial capacity ι → Trial capacity ι :=
  exchange (coin k) (sides k 0) (sides k 1)

theorem flip_coin (k : ℕ) :
    (flip (ι := ι) k) ⁻¹' plus k = (plus k)ᶜ := by
  ext ω
  change permutations (b := capacity) (coin k) (sides k 0) (sides k 1) (coin k) (ω.1 (coin k)) =
    sides k 0 ↔ ω.1 (coin k) ≠ sides k 0
  rw [permutations,Function.update_self]
  obtain ⟨i,hi⟩ := (sides k).surjective (ω.1 (coin k))
  rw [← hi]
  have hne : sides k 1 ≠ sides k 0 := (sides k).injective.ne (by decide)
  fin_cases i <;> simp [Equiv.swap_apply_left,Equiv.swap_apply_right,hne]

open scoped Classical in
def sign (k : ℕ) (v : ℝ) (ω : Trial capacity ι) :=
  if ω ∈ plus k then Real.sqrt v else -Real.sqrt v

theorem sign_preserves {A : Set (Trial capacity ι)}
    (hA : MeasurableSet A) (hp : 0 < (W.random (ranks capacity) _).real A)
    (k : ℕ) (ha : flip k ⁻¹' A = A) (v : ℝ) :
    MeasurePreserving (sign k v) (W.conditioned (ranks capacity) A) (twoPoint v) := by
  classical
  haveI := W.conditioned_prob (ranks capacity) hp
  have ht : MeasurePreserving (flip k) (W.random (ranks capacity) ι)
      (W.random (ranks capacity) ι) := exchange_measure W _ _ _
  have hr := ht.restrict_preimage hA
  rw [ha] at hr
  have hP : MeasurableSet (plus (ι := ι) k) := by
    have hm : Measurable (fun ω : Trial capacity ι => ω.1 (coin k)) :=
      (measurable_pi_apply _).comp measurable_fst
    exact hm (measurableSet_singleton _)
  exact two_point_of_swap (μ := W.conditioned (ranks capacity) A) (hr.smul_measure _) hP (flip_coin k) v

theorem sign_response {A : Set (Trial capacity ι)}
    (hA : MeasurableSet A) (hp : 0 < (W.random (ranks capacity) _).real A)
    (k : ℕ) (ha : flip k ⁻¹' A = A) (g : ℝ) (j m : ℕ)
    (ξ : Trial capacity ι → ℝ) (hξ : EqOn ξ (sign k (level g j m)) A) :
    W.Response (ranks capacity) g m A ξ j (level g j m) :=
  .sign rfl _ (sign_preserves W hA hp k ha _) hξ

end Anderson.Scheduling
