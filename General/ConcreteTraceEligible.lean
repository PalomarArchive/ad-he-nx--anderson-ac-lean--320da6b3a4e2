module

public import General.ConcreteTraceIndividual

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Every physical eligibility test at this address picks precisely
the recorded trial for its partition element. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Current
open MeasureTheory Scales Split AndersonAC S78
open scoped Classical

variable {P : Law} {d m j : ℕ} {S g E cP C : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} {X : Script d m g}
  {z : Torus d m} {L : Pieces d m (j+1) (atSite (j+1) 1 z) g}

theorem nonempty (h : Current W T U X j L) (hm : startDepth g ≤ m)
    (k : L.Key) (o : Origin W T U X j (L.cell k))
    (ha : (o.accept z E cP C).Nonempty) : (o.B z).Nonempty := by
  obtain ⟨ω,hω,hg,_⟩ := ha
  have he := (o.exactOn ω hω).2.2.symm
  have hl := (congrArg Potential.live (h.desc k ω hω)).symm
  exact Metric.chosenCore_nonempty W T U X.J X.R ω j z hm he hl hg

set_option maxHeartbeats 1500000 in
theorem selection (h : Current W T U X j L) (hm : startDepth g ≤ m)
    (o : ∀ k, Origin W T U X j (L.cell k))
    (I : ∀ k : Chosen o z E cP C, Individual (o k.val) z E C)
    (hg : 0 < g) (hC : 0 < C)
    (hmatch : ∀ k : Chosen o z E cP C, ∀ ω ∈ (o k.val).accept z E cP C,
      (I k).r ω = (o k.val).a E C ω ∧
      (I k).G ω = S6.activeInverse ((o k.val).M E ω) (level g (j+1) m) ((o k.val).a E C ω) ∧
      Metric.Located (I k).q ω (j+1)) :
    Script.Selection W T U X j z (trials o z E cP C I hg hC) E cP C := by
  apply ae_of_all
  intro ω hgroup p A V a hgate
  let k := L.key ω
  have hω : ω ∈ (L.cell k).domain := L.mem ω
  obtain ⟨hl,ho,hp⟩ := (o k).exactOn ω hω
  have hs : A = (L.cell k).live := congrArg Potential.live (h.desc k ω hω)
  have he : V = (L.cell k).V ω := congrArg Potential.V (h.desc k ω hω)
  have hr (U' : Sites d m) : a U' = heatRef U' (o k).old E (level g j m) C ((o k).V ω) := by
    unfold a p
    rw [hl,ho]
  have ha : ω ∈ (o k).accept z E cP C := by
    rw [hp] at hgroup
    rw [hs,he,hr] at hgate
    exact ⟨hω,hgroup,hgate⟩
  let k' : Chosen o z E cP C := ⟨k,ω,ha⟩
  obtain ⟨hmr,hmG,hloc⟩ := hmatch k' ω ha
  refine ⟨k',ha,hs.symm,h.nonempty hm k (o k) ⟨ω,ha⟩,?_,?_,?_,hloc⟩
  · intro b
    rw [hp]
    exact (o k).B_chosen z b
  · rw [hr]
    exact hmr
  · rw [hr,he]
    exact hmG

end Anderson.Scheduling.Schedule.Replay.Current
