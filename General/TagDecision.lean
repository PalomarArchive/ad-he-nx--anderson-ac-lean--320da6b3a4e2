module

public import General.Visit

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Exact rollback accounting. A rejected tile contributes no committed
deletions, even if its trial inspected marks. A passing tile has only
untagged survivors. The prefix geometry also applies to a provisional
tile by setting its numerical flag to true until its test is finished. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set Split Sweep AndersonAC.S78
open scoped Classical

variable {d m : ℕ} {g : ℝ} (ω : Trial capacity (Torus d m)) (ok : Block d m g → Prop)

def accepted (j : Block d m g) : Prop := ok j ∧ ω ∉ preTag m g j.val

def committed (x : Torus d m) : Prop := accepted ω ok (home g x) ∧ ω.2 x ∈ tagged (rarity d)

def logOrder (k : ℕ) : Option (Torus d m) :=
  if committed ω ok (visit d m g ω.1 k) then some (visit d m g ω.1 k) else none

theorem logOrder_iff (k : ℕ) (x : Torus d m) :
    logOrder ω ok k = some x ↔ visit d m g ω.1 k = x ∧ committed ω ok x := by
  rw [logOrder]
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => ⟨he,he ▸ h⟩,fun h => h.1⟩
  · rename_i h
    exact ⟨fun he => by contradiction,fun ⟨he,hx⟩ => False.elim (h (he.symm ▸ hx))⟩

theorem logOrder_fresh (hm : startDepth g ≤ m) :
    FreshOrder (logOrder ω ok) (visitCount d m g) := by
  intro i hi x he j hj hf
  have ha := (logOrder_iff ω ok i x).mp he
  have hb := (logOrder_iff ω ok j x).mp hf
  exact hj.ne (visit_inj hm ω.1 (hj.trans hi) hi (hb.1.trans ha.1.symm))

def activeAfter : Finset (Torus d m) := kept (logOrder ω ok) (visitCount d m g)

theorem terminal_iff (hm : startDepth g ≤ m) (x : Torus d m) :
    x ∈ (activeAfter ω ok)ᶜ ↔ committed ω ok x := by
  rw [activeAfter,erased_iff]
  constructor
  · rintro ⟨k,_,he⟩
    exact ((logOrder_iff ω ok k x).mp he).2
  · intro hx
    obtain ⟨k,hk,he⟩ := visit_all hm ω.1 x
    exact ⟨k,hk,(logOrder_iff ω ok k x).mpr ⟨he,hx⟩⟩

theorem survivor_cases (hm : startDepth g ≤ m) (x : Torus d m) :
    x ∈ activeAfter ω ok ↔ ¬accepted ω ok (home g x) ∨ ω.2 x ∉ tagged (rarity d) := by
  have h := terminal_iff ω ok hm x
  rw [Finset.mem_compl,committed] at h
  tauto

theorem prefix_bounds (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (n : ℕ) (h : n ≤ visitCount d m g) :
    Fintype.card (Torus d m) ≤ 2 * (kept (logOrder ω ok) n).card ∧
    8 * ((kept (logOrder ω ok) n)ᶜ).card ≤ Fintype.card (Torus d m) ∧
    ∀ x y, (98/100:ℝ) * physicalDistance d m x y - reach d g m ≤
      terminalDistance (nnGraph d m) (kept (logOrder ω ok) n)ᶜ x y := by
  refine path_control hd hg hs hn hm ω.2 (logOrder ω ok) ?_ n h
  intro k _ x hx
  have hc := ((logOrder_iff ω ok k x).mp hx).2
  exact ⟨hc.2,hc.1.2⟩

end Anderson.Scheduling
