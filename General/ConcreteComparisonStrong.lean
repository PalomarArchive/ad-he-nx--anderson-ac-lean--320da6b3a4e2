module

public import General.ConcreteComparisonTransport

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform initial conditions after actual preliminary deletion.
All cutoffs, including the ones for both inverse-form controls, are
independent of the volume, energy and sample. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson AndersonAC.S45
open Schedule.Replay.Metric

namespace Recenter

variable {d m : ℕ} {g E A C p : ℝ} {r : ℂ} {P : Law} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i C} {ω : Sample d m} {D : Data (Torus d m)}

theorem start_frozen {J B : ℝ} (hA : 1 ≤ A) (hJ : A ≤ J)
    (hm : startDepth g ≤ m) (hD : PhysicalData (g := g) (A := A) W E r p ω D)
    (ho : Output A T ω D) (hmarg : Margins D.initialState D.t)
    (hP : rowNorm (((D.live (firstState T ω).live).state D.r).P D.t) ≤ 4 * J * logFactor D.t)
    (ht : Small J B D.t) :
    Frozen J D.t (snapshot D (firstState T ω).live) D.r := by
  let L := (firstState T ω).live
  have hn : L.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    ((Fintype.card_pos (α := Torus d m)).trans_le ho.active))
  have hd := hD.2.2.2.2.2
  have hf : FreshOrder (actual T ω) (visitCount d m g) :=
    logOrder_fresh ω (numerics T ω) hm
  exact snapshot_frozen hn ht (eligible hA hJ ht hf hd.ready (ho.records _ le_rfl) hmarg
    hd.broad ho.estimate.1 ho.estimate.2.1 hP) ho.estimate

end Recenter

set_option maxHeartbeats 1500000 in
theorem initialBounds_of_resolvent
    (hB : S3.BottomResolventStatement) (hLD : S3.LargeSymbolDecayWStatement)
    {d : ℕ} {e₂ : ℝ} (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    {A : ℝ} (hA : 1 ≤ A) (C : ℝ) :
    ∃ (cP CP cL CL C₀ δ : ℝ), 0 < cP ∧ cP ≤ CP ∧ 0 < cL ∧ 0 < CL ∧ 4/cP^2+1 ≤ C₀ ∧ 0 < δ ∧
    ∀ {g : ℝ} {m : ℕ}, 0 < g → g < δ → 4 * startDepth g ≤ m →
    ∀ E ∈ energyWindow d e₂, ∀ {P : Law} (W : Split P (rarity d))
      (r : ℂ) (p : ℝ) (T : ∀ i : Block d m g, PreScore i C)
      (ω : Sample d m) (D : Data (Torus d m)),
    PhysicalData (g := g) (A := A) W E r p ω D → Output A T ω D →
    Seed E g cP CP cL CL C₀ (firstState T ω) := by
  obtain ⟨cut,cP,CP,cL,CL,C₀,_,hpos,hcp,hl,hCL,_,hstart⟩ :=
    Recenter.initial_uniform hB hLD hd he hA
  obtain ⟨u,_,hfar⟩ := physical_entries d hA
  obtain ⟨v,_,hrow⟩ := rows_of_far d hA
  obtain ⟨k,_,x,hx,hr⟩ := hrow (max u v) (le_max_right _ _)
  let J := max A (max C k)
  have hJ : A ≤ J := le_max_left _ _
  have hJ' := hA.trans hJ
  have hC : C ≤ 4 * J :=
    (show C ≤ J from le_max_of_le_right (le_max_left _ _)).trans (by linarith)
  have hk : k ≤ 4 * J :=
    (show k ≤ J from le_max_of_le_right (le_max_right _ _)).trans (by linarith)
  obtain ⟨B,hB',hreset⟩ := Recenter.refresh hJ'
  obtain ⟨y,hy,hfix⟩ := hreset B le_rfl
  obtain ⟨z,hz,hsmall⟩ := Recenter.small J B
  obtain ⟨w,hw,hloss⟩ := Recenter.losses hpos B
  let a := (4 : ℝ)⁻¹ ^ (max cut 2)
  have ha : 0 < a := by unfold a; positivity
  let b := min (min x y) (min (min z w) smallLevel)
  have hb : 0 < b := lt_min (lt_min hx hy) (lt_min (lt_min hz hw) smallLevel_pos)
  refine ⟨cP/2,2*CP,cL/4,2*CL,max (2*C₀) (4/(cP/2)^2+1),min a (min 1 (b/2)),
    by positivity,by linarith,by positivity,by positivity,le_max_right _ _,by positivity,?_⟩
  intro g m hg hδ hm E hE P W r p T ω D hD ho
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ
  have hs := (lt_min_iff.mp h₂).1.le
  obtain ⟨hn,hn'⟩ := max_le_iff.mp (depth_growth (max cut 2) hg h₁.le)
  have ht : D.t < b := by
    rw [hD.2.2.1]
    exact initial_short hb hg h₂ (by omega)
  simp only [b,lt_min_iff] at ht
  obtain ⟨⟨htx,hty⟩,⟨htz,htw⟩,hts⟩ := ht
  have hi := hstart hg hs hn hm E hE W r p ω D hD
  let T' : ∀ i : Block d m g, PreScore i (4 * J) := fun i => (T i).enlarge hC
  have hf := hfar (max u v) (le_max_left _ _) (by omega) hg hs hn' hm W T' E r p ω D hD
  have hP := hr (by omega) hg hs hn' hm hk T' ω D htx hD.2.2.2.2.2 hf
    (visitCount d m g) le_rfl ho.records
  have hfrozen := Recenter.start_frozen hA hJ (by omega) hD ho hi.margins hP (hsmall D.t D.ht htz)
  obtain ⟨s',r',h'⟩ := hfix D.t D.ht hty _ _ hfrozen
  rw [hD.2.2.1] at hts
  exact Recenter.seed_of_repaired (by omega) hg (by omega) hts.le hD ho hi hpos hcp hCL
    (le_max_left _ _) (zero_le_one.trans hB') h' (hloss D.ht htw)

end Anderson.Scheduling
