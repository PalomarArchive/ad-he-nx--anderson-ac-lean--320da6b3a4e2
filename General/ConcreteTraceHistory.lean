module

public import General.ConcreteTraceWave
public import AndersonAC.AgentS78.Construction.PrefixSteps

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A finite sequence of physical stages with no loss of constants at
concatenation. A single bound on the initial scale controls every
application of the affine sweep comparison. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep AndersonAC S78 AgentS78

variable {d m n₀ j : ℕ} {u E cP CP cL CL C₀ L : ℝ} {p : ℕ → Potential (Torus d m)}
  {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem initial_weaken (hp : 0 < cP) (hP : cP ≤ CP) (hl : 0 < cL) (hL : 0 < CL)
    (ht : 0 ≤ stageScale u n₀ m) (h : InitialBounds d m n₀ n₀ u cP CP cL CL C₀ s r) :
    InitialBounds d m n₀ n₀ u (cP/2) (2*CP) (cL/2) (2*CL) C₀ s r := by
  obtain ⟨hb,hr,hk,hker,hsize,hmetric,hcomp⟩ := h
  refine ⟨?_,hr,hk,hker,hsize,hmetric,?_⟩
  · intro i hi
    obtain ⟨hf,ha,h₁,h₂⟩ := hb i hi
    exact ⟨hf,by linarith,by linarith,by linarith⟩
  · intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := hcomp y hy
    have hΛ := inverseEnergy_nonneg_zero Finset.univ (gradientEnergy (nnGraph d m))
      (by simp [gradientEnergy]) y
    have hb := mul_nonneg ht ht
    have h₄ : CL ≤ 2*CL := by linarith
    have h₅ : cL/2 ≤ cL := by linarith
    exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ hb) hΛ).trans h₁,
      h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₄ hb) hΛ)),
      h₃.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₄ ht) hΛ))⟩

def History (p : ℕ → Potential (Torus d m)) (E cP CP cL CL C₀ L u : ℝ) (n₀ K : ℕ)
    (s : ℕ → Endpoint (Torus d m)) (r : ℕ → Torus d m → ℂ) : Prop :=
  InitialBounds d m n₀ n₀ u cP CP cL CL C₀ (s n₀) (r n₀) ∧
  Kn (s n₀) (stageScale u n₀ m) ≤ 1/4 ∧
  (∀ j, n₀ ≤ j → j ≤ K → Boundary (p j) E (cP/2) (2*CP) (stageScale u j m) (s j) (r j)) ∧
  ∀ j, n₀ ≤ j → j < K →
    Nonempty (StageStep d m L (stageScale u j m) (stageScale u (j+1) m)
      (s j) (s (j+1)) (r j) (r (j+1)))

theorem begin_history (hp : 0 < cP) (hP : cP ≤ CP)
    (hpos : Positioned (p n₀) E (stageScale u n₀ m) s r)
    (hb : InitialBounds d m n₀ n₀ u cP CP cL CL C₀ s r)
    (hk : Kn s (stageScale u n₀ m) ≤ 1/4) (L : ℝ) :
    ∃ S R, History p E cP CP cL CL C₀ L u n₀ n₀ S R := by
  let z := fun i => if i ∈ s.active then r i else Complex.I * (cP:ℂ)
  have he (i) (hi : i ∈ s.active) : z i = r i := ite_eq_left hi
  have hb' := initial_congr he hb
  refine ⟨fun _ => s,fun _ => z,hb',hk,?_,fun _ _ _ => by omega⟩
  intro j hj hj'
  obtain rfl := le_antisymm hj hj'
  refine ⟨⟨hpos.active,hpos.matrix,damped_congr he hpos.damped⟩,
    fun i hi => (hb'.1 i hi).1,hb'.2.1,hb'.2.2.2.1,hb'.2.2.2.2.1,hb'.2.2.2.2.2.1,?_⟩
  intro i hi
  simp only [z,ite_eq_right hi,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,Complex.ofReal_re,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg hp.le]
  constructor <;> linarith

variable {S : ℕ → Endpoint (Torus d m)} {R : ℕ → Torus d m → ℂ} {K : ℕ}

theorem History.append (h : History p E cP CP cL CL C₀ L u n₀ K S R)
    (hle : n₀ ≤ K)
    (ha : Boundary (p (K+1)) E (cP/2) (2*CP) (stageScale u (K+1) m) s r)
    (hs : Nonempty (StageStep d m L (stageScale u K m) (stageScale u (K+1) m) (S K) s (R K) r)) :
    ∃ S' R', History p E cP CP cL CL C₀ L u n₀ (K+1) S' R' := by
  let S' := fun i => if i = K+1 then s else S i
  let R' := fun i => if i = K+1 then r else R i
  have hS (i) (hi : i ≤ K) : S' i = S i := ite_eq_right (by omega)
  have hR (i) (hi : i ≤ K) : R' i = R i := ite_eq_right (by omega)
  refine ⟨S',R',?_,?_,?_,?_⟩
  · rw [hS n₀ hle,hR n₀ hle]; exact h.1
  · rw [hS n₀ hle]; exact h.2.1
  · intro i hi hj
    rcases Nat.eq_or_lt_of_le hj with he|hl
    · subst i; simpa only [S',R',ite_true] using ha
    · rw [hS i (by omega),hR i (by omega)]
      exact h.2.2.1 i hi (by omega)
  · intro i hi hj
    rw [hS i (by omega),hR i (by omega)]
    by_cases h₁ : i = K
    · subst i; simpa only [S',R',ite_true] using hs
    · rw [hS (i+1) (by omega),hR (i+1) (by omega)]
      exact h.2.2.2 i hi (by omega)

def History.toPrefix (h : History p E cP CP cL CL C₀ L u n₀ K S R)
    (hu : u ∈ Set.Ioc (1/4:ℝ) 1) (hL : 1 ≤ L) (hn : 1 ≤ n₀) (hK : K ≤ m)
    (ht : L * stageScale u n₀ m ^ (0.10 * S78.delta) ≤ 1/4) :
    PrefixStageInputs d m n₀ K u (8*L+4) :=
  prefix_of_steps hu hL hn hK S R ht
    (fun j hj hj' => Classical.choice (h.2.2.2 j hj hj'))
    (fun j hj hj' => (h.2.2.1 j hj hj').position.damped)
    (fun j hj hj' => (h.2.2.1 j hj hj').fixed)
    (fun j hj hj' => (h.2.2.1 j hj hj').rows)
    (fun j hj hj' => (h.2.2.1 j hj hj').kernel)
    (fun j hj hj' => (h.2.2.1 j hj hj').count)
    (fun j hj hj' => (h.2.2.1 j hj hj').metric)

end Anderson.Scheduling.Recenter
