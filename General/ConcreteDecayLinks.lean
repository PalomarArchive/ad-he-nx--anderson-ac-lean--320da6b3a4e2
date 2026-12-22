module

public import General.ConcreteDecayAdmission
public import General.ConcreteProgramPhysical

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A successful logged inspection gives the actual physical update
between consecutive states of a route. The equality of query values
is only used at the realized sample and before its stopping time. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT Sweep
open scoped Classical

variable {P : Law} {d m j : ℕ} {g H : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g)
variable (J : Journal d m) (R : Record d m) (ω : Sample d m)
variable {U : Sites d m} {B : Finset U} {r₀ : Sample d m → U → ℂ}
  {G : Sample d m → Matrix U U ℂ} {order : U ≃ Fin (Fintype.card U)}

set_option maxHeartbeats 1500000 in
theorem linked (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (hj : startDepth g ≤ j) (hjm : j < m)
    (a : Fin (laneAt W T V J R ω hj hjm).length)
    (s : Endpoint (Torus d m)) (r : Torus d m → ℂ)
    (q : S6.StoppedTrial B (level g (j+1) m) r₀ G order)
    (hU : U = (laneAt W T V J R ω hj hjm).active a.castSucc)
    (hB : B.Nonempty)
    (hchoose : ∀ b : U, b ∈ B ↔ b.val ∈ group (j+1) (snapshot W T V J R j ω)
      ((laneAt W T V J R ω hj hjm).anchor a))
    (hG : ∀ i k : U, G ω i k = s.g i k)
    (ha : ∀ i : U, r₀ ω i = r i)
    (hdone : q.outcome ω = .done)
    (hloc : Located q ω (j+1))
    (hval : ∀ l < q.stop ω, q.residual l ω =
      W.reveal.clearing g (j+1-startDepth g) (seeds (q.pivot l ω).val ω))
    (hrecord : R.inspect (j+1) ω ((laneAt W T V J R ω hj hjm).anchor a) =
      edits q (q.stop ω) ω)
    (hs : g ≤ 1) (hcount : CountBound J R g ω) :
    let X := route W T V J R ω hd hg hk hm hj hjm
    Linked ω (X.phase a.castSucc) (X.phase a.succ) (level g (j+1) m) r s := by
  intro X
  let z := X.lane.anchor a
  let F := X.lane.excluded (X.lane.cut a.castSucc)
  have hz : z ∈ F := Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(X.lane.cut_before a).le⟩)
  have hp : Prefix X.lane.A X.lane.L X.lane.M F z (j+1) U B (level g (j+1) m) :=
    prefix_of_mask hz hU hB hchoose (fun c hc =>
      hcount _ (by omega) hjm c (fun h => hc (Finset.mem_union_left _ h)))
  have he : X.lane.change a = trialGroup q ω := by
    refine Eq.trans (footprint_congr (j+1) X.lane.A X.lane.L X.lane.M
      (M' := recordEdits q ω X.lane.M z) (z := z) ?_)
      (hp.footprint q ω (by omega) X.lane.subset hz hU hloc)
    rw [recordEdits,Function.update_self]
    exact hrecord
  refine ⟨U,B,r₀,G,order,q,hU,?_,X.unchanged a,hG,ha,?_,hdone,
    (hp.coreBound (by omega) hg hs (by omega)).2⟩
  · change X.lane.active a.succ = _
    exact (X.lane.next a).trans (congrArg₂ (fun S T : Sites d m => S \ T) hU.symm he)
  intro l hl
  have hx : (q.pivot l ω).val ∈ edits q (q.stop ω) ω :=
    Finset.mem_image.mpr ⟨l,Finset.mem_range.mpr hl,rfl⟩
  have hsub : U ⊆ X.lane.L := by rw [hU]; exact Finset.sdiff_subset
  have hmbr := hp.edits_external q ω hsub hloc hx
  obtain ⟨hlive,hext⟩ := Finset.mem_sdiff.mp hmbr
  obtain ⟨hu,hv⟩ := (middle_track W T V J R ω hd hg hk hm hj hjm).coupled _ hlive hext
  have hchange : (q.pivot l ω).val ∈ X.lane.change a := by
    rw [he]
    exact Finset.mem_union_right _ hx
  obtain ⟨h₁,h₂⟩ := X.changed a _ hchange
  refine h₂.trans (Eq.trans ?_ (congrArg₂ (· + ·) h₁.symm (hval l hl).symm))
  change g * W.sample (ω.2 (q.pivot l ω).val) =
    (middle W V J R j ω (states W T V J R j ω)).V (q.pivot l ω).val +
      W.reveal.clearing g (j+1-startDepth g) (ω.2 (q.pivot l ω).val).2.2
  rw [hv,W.reveal.install_clearing]
  simp [Split.sample,hu]

end Anderson.Scheduling.Schedule.Replay.Metric
