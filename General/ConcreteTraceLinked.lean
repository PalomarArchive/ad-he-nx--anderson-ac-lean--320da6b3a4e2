module

public import General.ConcreteTraceKeeps
public import General.ConcreteComparisonTickets
public import General.ConcreteDecayLinks

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! All committed jobs of a clearing lane satisfy the required
physical Schur identities when each individual address carries the
measurable trial matching its local data. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Script
open MeasureTheory Scales Split AndersonAC S78 Sweep
open scoped Classical
variable {P : Law} {d m j : ℕ} {S g E cP CP cL CL C₀ C : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} {X : Script d m g}

set_option maxHeartbeats 2000000 in
theorem linked_of_agrees (hd : 2 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hk : d ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (hj : startDepth g ≤ j) (hjm : j < m)
    (hcP : 0 < cP) (hC : 0 < C) (hCP : CP ≤ C) (hlo : 1/C ≤ cP)
    (h : ∀ z, Agrees W T U X E cP C j z) :
    LinkedAt W T U E cP CP cL CL C₀ C hd hg hk hm j hj hjm X.J X.R := by
  filter_upwards [ae_all_iff.mpr h] with ω hall
  intro old sw r t t' p Y hp hb hr hsw _ a hrdy
  let z := Y.lane.anchor a
  let L := live W T U X j z ω
  let V := values W T U X j z ω
  let s := Y.state E t' r sw a.castSucc
  have he : L = (Y.phase a.castSucc).live := by
    change L = Y.lane.active a.castSucc
    rw [Metric.Lane.active,Y.lane.cut_before]
    rfl
  have heV : V = (Y.phase a.castSucc).V := by
    funext x
    change (if x ∈ L then _ else _) = _
    rw [he]
    rfl
  have hsub : L ⊆ p.live := Metric.current_sub W T U X.J X.R j _ ω
  have hpos : Positioned (Y.phase a.castSucc) E t' s r :=
    Y.positioned hsw (level_pos hg _ _) hcP (fun i => (hr i).1) _
  have hgate (L' : Sites d m) (hl : L' = L) :=
    hrdy.selected (level_pos hg j m) hC hlo hcP hCP (L := p.live) (V₀ := p.V) rfl rfl
      (show L' ⊆ p.live by rw [hl]; exact hsub) hp
      (fun i hi => (hb.1 i hi).1) hr (hl.trans he) heV hpos
  obtain ⟨hz,hg₀⟩ := Y.lane.good a
  obtain ⟨k,hk₀,hU,hB,hchoose,ha,hG,hdone,hloc,hval⟩ :=
    hall z hz hg₀ (hgate L rfl).1
  let D := X.D (j+1) z
  obtain ⟨_,ha',hG'⟩ := hgate (D.U k) hU
  have hrecord := D.on_branch hk₀
  refine Metric.linked W T U X.J X.R ω hd hg hk hm hj hjm a s r (D.q k)
    (hU.trans he) hB hchoose ?_ ?_ hdone hloc hval hrecord hs
    (trialRecord_count X.D X.replaceAt X.J ω)
  · intro i l
    exact (congrArg (fun M => M i l) hG).trans (hG' i l)
  · intro i
    exact (congrFun ha i).trans (ha' i)

end Anderson.Scheduling.Schedule.Replay.Script
