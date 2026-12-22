module

public import General.SweepChain

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A two-port sweep on the *true* Schur block.

The matrix S includes the real changes to be installed in this sweep.  An
unused ordinary port subtracts both the change and its share of damping.
A reserve port keeps its damping throughout.  Every partial inverse is
therefore defined, independently of any estimates on recorded errors.
The equations accommodate the unequal weights in an ordinary sweep and
the equal weights of the final residual sweep. -/

noncomputable section
namespace Anderson.Sweep

open Matrix AndersonAC AndersonAC.S45
open scoped Matrix

structure SplitSweep (I : Type) where
  S : CMat I
  r : I → ℂ
  ξ : I → ℝ
  t : ℝ
  θ : ℝ

namespace SplitSweep

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

structure Physical (C : ℝ) : Prop where
  ht : 0 < D.t
  range : 1/4 ≤ D.θ ∧ D.θ ≤ 3/4
  symmetric : D.S.IsSymm
  hermitian : D.S.IsHermitian
  constant : 1 ≤ C
  broad : ∀ i, ‖D.r i‖ ≤ C ∧ 1/C ≤ (D.r i).im

def share (b : Bool) : ℝ := if b then D.θ else 1 - D.θ
def weight (b : Bool) := Real.sqrt (Real.sqrt (D.share b))
def ref (x : I × Bool) : ℂ := (D.weight x.2 : ℂ)^2 * D.r x.1
def mass (R : Finset I) (i : I) := if i ∈ R then (1:ℝ) else D.θ
def scale (R : Finset I) (i : I) := (D.mass R i : ℂ) * D.r i
def offset (R : Finset I) (i : I) := if i ∈ R then Real.sqrt (1-D.θ) * D.ξ i else 0
def cost (R : Finset I) := stepValue (D.scale R) (D.offset R) D.t
def full (R : Finset I) := D.S - Matrix.diagonal (D.cost R)
def base (R : Finset I) : S45.State I := ⟨(D.full R)⁻¹, D.scale R⟩

def ports (R : Finset I) : Finset (I × Bool) :=
  Finset.univ.filter fun x => x.2 = true ∨ x.1 ∈ R

theorem mem_ports (R : Finset I) (x : I × Bool) :
    x ∈ ports R ↔ x.2 = true ∨ x.1 ∈ R := by simp [ports]

theorem ports_all : ports (Finset.univ : Finset I) = Finset.univ := by
  ext x
  simp [mem_ports]

theorem ports_erase (R : Finset I) (x : I) :
    ports (R.erase x) = (ports R).erase (x,false) := by
  ext ⟨i,b⟩
  cases b <;> simp [mem_ports]

def live (R : Finset I) : LiveState (I × Bool) where
  live := ports R
  g := mask (ports R) (fun x y =>
    (D.weight x.2 : ℂ) * D.weight y.2 * (D.full R)⁻¹ x.1 y.1)

theorem entry {R : Finset I} {x y : I × Bool} (hx : x ∈ ports R) (hy : y ∈ ports R) :
    (D.live R).g x y = (D.weight x.2 : ℂ) * D.weight y.2 * (D.full R)⁻¹ x.1 y.1 := by
  simp [live,mask,pad,S45.restrict,hx,hy]
  rfl

theorem masked (R : Finset I) :
    (D.live R).g = mask (D.live R).live (D.live R).g := by
  ext i j
  by_cases hi : i ∈ ports R <;> by_cases hj : j ∈ ports R <;>
    simp [live,mask,pad,S45.restrict,hi,hj]

variable {D} {C : ℝ} (h : D.Physical C)
namespace Physical

include h

theorem share_bounds (b : Bool) : 1/4 ≤ D.share b ∧ D.share b ≤ 3/4 := by
  have := h.range
  cases b <;> simp only [share, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith

theorem weight_two (b : Bool) : D.weight b ^ 2 = Real.sqrt (D.share b) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem weight_four (b : Bool) : D.weight b ^ 4 = D.share b := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h.weight_two,
    Real.sq_sqrt (by linarith [(h.share_bounds b).1] : 0 ≤ D.share b)]

theorem weight_bounds (b : Bool) : 1/2 ≤ D.weight b ^ 2 ∧ D.weight b ^ 2 ≤ 1 := by
  rw [h.weight_two]
  constructor
  · rw [show (1/2 : ℝ) = Real.sqrt (1/4) by
      rw [show (1/4 : ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (h.share_bounds b).1
  · exact Real.sqrt_le_one.mpr (by linarith [(h.share_bounds b).2])

theorem broad_ports (x : I × Bool) :
    ‖D.ref x‖ ≤ 2*C ∧ 1/(2*C) ≤ (D.ref x).im := by
  obtain ⟨hn,hp⟩ := h.broad x.1
  obtain ⟨hl,hu⟩ := h.weight_bounds x.2
  have hc : 0 < C := zero_lt_one.trans_le h.constant
  rw [ref, ← Complex.ofReal_pow, Complex.im_ofReal_mul, norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hu).trans (hn.trans (by linarith)), ?_⟩
  calc
    _ = (1/2)*(1/C) := by ring
    _ ≤ _ := mul_le_mul hl hp (by positivity) (sq_nonneg _)

theorem unit (R : Finset I) : IsUnit (D.full R) := by
  have hc : 0 < C := zero_lt_one.trans_le h.constant
  have ht := h.ht
  have hb (i : I) : D.t * ((1/4)*(1/C)) ≤ (D.cost R i).im := by
    have hm : 1/4 ≤ D.mass R i := by
      unfold mass
      split
      · norm_num
      · exact h.range.1
    rw [cost,change_im,scale,Complex.im_ofReal_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hm (h.broad i).2 (by positivity) (by linarith)) ht.le
  simpa [full] using SolS9.damped_isUnit _ h.hermitian 1 (D.t * ((1/4)*(1/C)))
    (by norm_num) (by positivity) (D.cost R) hb

theorem base_symm (R : Finset I) : (D.base R).g.IsSymm := by
  have hs : (D.full R).IsSymm := h.symmetric.sub (Matrix.isSymm_diagonal _)
  change ((D.full R)⁻¹)ᵀ = (D.full R)⁻¹
  rw [Matrix.transpose_nonsing_inv,hs.eq]

theorem base_ward (R : Finset I) : (D.base R).ward D.t :=
  no_reserve_ward D.S (D.scale R) (D.offset R) D.t h.ht h.hermitian _ rfl (h.base_symm R)
    (Matrix.nonsing_inv_mul _ ((D.full R).isUnit_iff_isUnit_det.mp (h.unit R)))

theorem symm (R : Finset I) : ((D.live R).state D.ref).g.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change (D.live R).g j.val i.val = (D.live R).g i.val j.val
  rw [D.entry i.property j.property,D.entry j.property i.property]
  have hs : (D.full R)⁻¹ j.val.1 i.val.1 = (D.full R)⁻¹ i.val.1 j.val.1 :=
    (h.base_symm R).apply _ _
  rw [hs,mul_comm (D.weight j.val.2 : ℂ)]

end Physical
end SplitSweep
end Anderson.Sweep
