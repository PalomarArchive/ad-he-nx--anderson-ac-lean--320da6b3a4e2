module

public import General.TagDecision
public import General.Deletion
public import General.FormInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Any pattern of provisional, committed, or rejected initial tiles.
The only pathwise premise at a positive prefix is the list of four
ambient budgets through that prefix. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC.S45 OAI.Anderson

variable {d m : ℕ} {g : ℝ}

def GoodPrefixes (ω : Trial capacity (Torus d m)) (g A : ℝ)
    (D : Data (Torus d m)) : Prop :=
  ∀ (ok : Block d m g → Prop) (n : ℕ), n ≤ visitCount d m g →
    (∀ k ≤ n, D.Recorded (logOrder ω ok) k) →
    let S := kept (logOrder ω ok) n
    Prestate D.t (4*A) (pull S (Data.lattice d m)) (pull S (Data.coarse d m D.t))
      ((D.live S).state D.r)

theorem all_prefixes {A : ℝ} (hA : 1 ≤ A) :
    ∃ t₀ > 0, ∀ {d m : ℕ} {g : ℝ}, 1 ≤ d → 0 < g → g ≤ 1 →
    2 ≤ startDepth g → 4*startDepth g ≤ m →
    ∀ (ω : Trial capacity (Torus d m)) (D : Data (Torus d m)), D.t < t₀ →
    D.Initial A (Data.lattice d m) (Data.coarse d m D.t) → GoodPrefixes ω g A D := by
  obtain ⟨u,hu,H⟩ := Data.deletion_prestate hA
  refine ⟨u,hu,?_⟩
  intro d m g hd hg hs hn hm ω D ht hinit ok n h hrec
  have hf := logOrder_fresh ω ok (by omega)
  have hc := (prefix_bounds ω ok hd hg hs hn hm n h).1
  have hp := Fintype.card_pos (α := Torus d m)
  exact H _ D ht _ _ hinit _ n (fun j hj => hf j (hj.trans_le h))
    hrec (Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le hc))) hc

end Anderson.Scheduling
