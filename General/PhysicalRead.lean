module

public import General.Correspondence
public import General.InstrumentRead

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The monitor samples coincide with observations of the true ledger
at each pivot, including the zero increment at an untagged site. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 AndersonAC.Monitor
open AndersonAC.AgentS45
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {T : ∀ j : Block d m g, PreScore j C}
variable {E : ℝ} {r : ℂ} {ω : Sample d m} {D : Data (Torus d m)}
variable {j : Block d m g} (M : Design j C)

theorem read_entry (hm : startDepth g ≤ m) (h : MatchAt T E r ω D)
    (ha : ω ∉ (T j).rejected) (i : Fin M.s) {k : ℕ} (hk : k < width d g) :
    M.panel.read T E r i k ω ((tileOrder j).nextSite k ω.1)
      ((tileOrder j).installed (location d m).toEmbedding g k ω) =
    (M.instrument i).observe M.B (D.entry (actual T ω) (offset j k)) := by
  let u := (tileOrder j).nextSite k ω.1
  let x := location d m u
  let L := kept (actual T ω) (offset j k)
  have he : remaining T j k ω = L := by
    unfold remaining
    rw [committed_order T j ω ha]
  have hx : x ∈ L := by
    rw [← he]
    exact unused_live T j hm hk.le ω u ((tileOrder j).mem _ (by rw [tileOrder_size j hm]; exact hk) _)
  have hh : home g x = j := by
    have hh' := slot_home j ω hm hk
    rw [visit_offset _ _ hk] at hh'
    exact hh'
  have hp := ordered_slot T j ω hm ha hk
  change actual T ω (offset j k) = (if ω.2 x ∈ tagged (rarity d) then some x else none) at hp
  unfold Panel.read
  rw [if_pos hk,he]
  change ((M.instrument i).screen M.B L (M.A L)).value (initial g m)
     (stateAt T j E r k L ω) x (Panel.enabled j ω u) (g * mark x ω) = _
  by_cases ht : ω.2 x ∈ tagged (rarity d)
  · rw [if_pos ht] at hp
    have hen : Panel.enabled j ω u := ⟨hh,ht⟩
    rw [D.entry_ticket _ hp hx,← h.scale,← h.values x ht,h.state j ha k hk]
    exact (M.instrument i).screen_ticket M.B L _ _ _ _ hx hen _
  · rw [if_neg ht] at hp
    have hn : ¬Panel.enabled j ω u := fun h' => ht h'.2
    rw [D.entry_none _ hp,Instrument.observe_zero,Screen.value,dif_pos hx,if_neg hn]

theorem sample_entry (hm : startDepth g ≤ m) (h : MatchAt T E r ω D)
    (ha : ω ∉ (T j).rejected) (i : Fin M.s) {k : ℕ} (hk : k < width d g)
    (hrun : M.panel.safeAt T E r k ω) :
    (M.panel.score T E r hm).sample i (k+1) ω =
    (M.instrument i).observe M.B (D.entry (actual T ω) (offset j k)) := by
  have hk' : k < (tileOrder j).sites.card := by rw [tileOrder_size j hm]; exact hk
  have hr : (M.panel.score T E r hm).run k ω = true :=
    (M.panel.drive_iff T E r k ω).mpr hrun
  unfold PreScore.sample
  simp only [rawOf,if_pos (And.intro hk' hr)]
  exact read_entry M hm h ha i hk

end Anderson.Scheduling
