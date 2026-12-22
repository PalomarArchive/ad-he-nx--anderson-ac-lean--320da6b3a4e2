module

public import General.ClearLane
public import General.ConcreteComparisonLocal
public import General.ConcreteComparisonResidual

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform choices for the heat trials. The initial scale can be
chosen independently of the size and of the real energy. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC.S78 CT

variable {P : Law} {d m j : ℕ} {g S : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g}

structure Eligible (p : Parameters W T U) : Prop where
  rate : p.c = p.cP
  bound : p.K = p.C
  lag : p.qlag = heatLag
  positive : 0 < p.cP
  upper : p.CP ≤ p.C
  deep : 9 ≤ startDepth g
  small : initial g m ≤ Metric.smallLevel
  threshold : initial g m < pivotScale d p.cP p.C

theorem Eligible.window {p : Parameters W T U} (h : Eligible p)
    (hj : startDepth g ≤ j) (hs : 2*(j+1) ≤ m) : Rescue.Window d m j g p.cP p.C :=
  ⟨by linarith [p.hd],p.hg,p.hs,h.deep,p.hm,hj,hs,h.small,h.positive,
    lt_of_le_of_lt (Metric.level_le_start p.hg (hj.trans (Nat.le_succ j)) m) h.threshold⟩

def SingleTrial : Prop :=
  ∀ {P : Law} {d m : ℕ} {g S : ℝ} {W : Split P (rarity d)}
    {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} (p : Parameters W T U),
    Eligible p → ∀ j, startDepth g ≤ j → j < m → ∀ z, p.NextTrial j z

theorem SingleTrial.branches (h : SingleTrial) (e₂ : ℝ) : TicketBranches e₂ := by
  intro d hd P _ _ W A p a cP CP cL CL C₀ C H S _ _ _ hcP hCP _ _ _ hC hC' hlo _ _ hS _
  have hle := hCP.trans hC'
  refine ⟨cP,C,heatLag,pivotScale d cP C,0,hcP,by linarith,hle,heatLag_tendsto,
    pivotScale_pos d hcP hle,?_⟩
  intro g m hg hs hn hm ht hl hr hc _ E _ r T U _
  let params : Parameters W T U := ⟨E,cP,CP,cL,CL,C₀,C,H,cP,C,heatLag,by omega,hg,hs,
    by omega,hm,by linarith,hlo,hS,hc,hr⟩
  have he : Eligible params := ⟨rfl,rfl,rfl,hcP,hC',by omega,hl,ht⟩
  exact params.tickets (fun j hj hjm =>
    params.clear_of_next hcP hC' (h params he j hj hjm))

end Anderson.Scheduling.Schedule.Replay
