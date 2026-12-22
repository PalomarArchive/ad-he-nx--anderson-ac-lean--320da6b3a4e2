module

public import General.BranchCover

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Exact chronological addresses for ordinary, clearing and final
attempts. Each scale has three consecutive intervals of one torus
volume. Unused addresses can be assigned the empty event. -/
noncomputable section
namespace Anderson.Scheduling.Schedule
open AndersonAC.S78

variable {d m : ℕ}

abbrev Address (d m : ℕ) := (ℕ × Fin 3) × Torus d m

def decode (d m : ℕ) : ℕ ≃ Address d m :=
  (Nat.divModEquiv (Fintype.card (Torus d m))).trans
    (Equiv.prodCongr (Nat.divModEquiv 3) (Fintype.equivFin _).symm)

def atSite (j : ℕ) (k : Fin 3) (x : Torus d m) : ℕ :=
  (decode d m).symm ((j,k),x)

theorem atSite_eq (j : ℕ) (k : Fin 3) (x : Torus d m) :
    atSite j k x = (j*3+k.val) * Fintype.card (Torus d m) + (Fintype.equivFin _ x).val := rfl

theorem earlier {j j' : ℕ} {k k' : Fin 3} (x y : Torus d m)
    (h : j < j' ∨ (j = j' ∧ k < k')) : atSite j k x < atSite j' k' y := by
  have hh : j*3+k.val+1 ≤ j'*3+k'.val := by omega
  have hf := (Fintype.equivFin _ x).isLt
  rw [atSite_eq,atSite_eq]
  have hu := Nat.mul_le_mul_right (Fintype.card (Torus d m)) hh
  rw [Nat.add_mul,one_mul] at hu
  omega

def lane : BirthType → Fin 3
  | .tile => 0
  | .clearing => 1

theorem lane_inj : Function.Injective lane := by
  intro i j
  cases i <;> cases j <;> simp [lane]

def index (d m : ℕ) : BirthLabel (Torus d m) ↪ ℕ where
  toFun a := atSite a.scale (lane a.kind) a.anchor
  inj' := by
    rintro ⟨j,k,x⟩ ⟨j',k',x'⟩ h
    have hh := (decode d m).symm.injective h
    obtain ⟨hk,hx⟩ := Prod.mk.inj hh
    obtain ⟨hj,hl⟩ := Prod.mk.inj hk
    have hh := lane_inj hl
    change j = j' at hj
    change k = k' at hh
    change x = x' at hx
    subst j' k' x'
    rfl

theorem decoded (a : BirthLabel (Torus d m)) :
    decode d m (index d m a) = ((a.scale,lane a.kind),a.anchor) :=
  (decode d m).apply_symm_apply _

def last (d m : ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Torus d m => atSite m 2 i)

theorem last_iff (n : ℕ) : n ∈ last d m ↔ (decode d m n).1 = (m,2) := by
  constructor
  · intro hn
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hn
    simp [atSite]
  · intro hh
    refine Finset.mem_image.mpr ⟨(decode d m n).2,Finset.mem_univ _,?_⟩
    rw [atSite,← hh,Prod.mk.eta,Equiv.symm_apply_apply]

theorem last_bound (d m : ℕ) :
    ((last d m).card : ℝ) ≤ ((m:ℝ)+1) * (4:ℝ)^(20*d*m) := by
  have h : (last d m).card ≤ 4 ^ (20*d*m) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ,OAI.Anderson.torus_card,OAI.Anderson.sideLength,
      ← pow_mul,show 20*m*d = 20*d*m by ring]
  have hh : ((last d m).card : ℝ) ≤ (4:ℝ)^(20*d*m) := by exact_mod_cast h
  exact hh.trans (le_mul_of_one_le_left (by positivity) (by simp))

end Anderson.Scheduling.Schedule
