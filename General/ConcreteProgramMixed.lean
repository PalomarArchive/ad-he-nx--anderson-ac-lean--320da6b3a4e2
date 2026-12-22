module

public import General.ConcreteProgramHeat
public import General.PassFrom

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A continuation may interleave shuffled trials with adaptive clearing
trials. The rates combine without any independence of the trials or of
their individual decisions. The diagonal comparison is required only
after an actual successful replay of the three lanes. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History Sweep
open AndersonAC.AgentS45
open scoped Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m : ℕ} {g H C r a c Ch E : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

def process (g : ℝ) (T : ∀ b : Block d m g, PreScore b H) (J : Journal d m) :=
  joined T (J.process g) (J.link g)

def mixed (g C r : ℝ) := ∀ i, J.cells W g C i ∨ heat W J g r i

theorem mixed_estimates (hC : 1 ≤ C) :
    ∃ t > 0, ∀ g, 0 < g → g < t → g ≤ 1 → 2 ≤ startDepth g →
    ∀ m : ℕ, ∀ (T : ∀ b : Block d m g, PreScore b H) (J : Journal d m),
    ∀ a c r, 4*c ≤ eta → 0 < r → 2*c ≤ r → RareBlocks W T c → mixed W J g C r →
    ∀ i, W.LocalEstimate (ranks capacity) g a c (process g T J) i := by
  obtain ⟨t,ht,hb⟩ := W.partitioned_bound (2*d) hC
  refine ⟨t,ht,?_⟩
  intro g hg ht' hs hn m T J a c r hc hr hcr hpre hm i
  right
  intro A hA
  by_cases hi : i < count d m g
  · let j := blockAt d m g i
    have hj : number j = i := number_at hi
    have hh : MeasurableSet[blocks d m g (number j)] A := by
      rw [hj]
      change MeasurableSet[timeline g (J.process g) (J.link g) i] A at hA
      rwa [show timeline g (J.process g) (J.link g) i = blocks d m g i from if_pos hi] at hA
    have he : (process g T J).event i = (T j).rejected := by rw [← hj,process,joined_early]
    rw [he,show (process g T J).scale i = startDepth g + 1 from if_pos hi]
    exact hpre j A hh
  · change MeasurableSet[timeline g (J.process g) (J.link g) i] A at hA
    rw [timeline_after _ _ (by omega)] at hA
    simp only [process,joined,if_neg hi]
    rcases hm (i-count d m g) with h|h
    · exact hb g hg ht' c hc m _ _ (ranks capacity) A _
        (Branches.cover W (cell_branches W J h A hA))
    · exact heat_bound W J hg hs hn hr hcr h A hA

def replayMarks (hd : 2 ≤ d) (hk : d ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    (hc : (d:ℝ) ≤ Ch) : Marks d m (startDepth g) (Sample d m) where
  pending := snapshot (states W T U J R) g
  birth := flags T U J
  C := Ch
  empty := by
    intro j hj x
    ext ω
    simp [snapshot,not_lt.mpr hj]
  step := by
    intro j hj x ω h
    obtain ⟨hn,hm',hp⟩ := h
    have hd' : 1 ≤ d := by omega
    have hc' : 1 ≤ Ch := (show (1:ℝ) ≤ d by exact_mod_cast hd').trans hc
    rcases (action W T U J R hd (by omega) hk hc j hj ω).transition hd' hc' hp with
      hf | ⟨hb,hu⟩
    · exact Or.inl hf
    rcases eq_or_lt_of_le hj with he|hl
    · subst j
      rw [states_first] at hb
      exact Or.inl (first_birth U T (J.process g) (J.link g) (index d m) hd' (by omega) hc hb)
    · refine Or.inr ⟨⟨hl,by omega,hb⟩,fun hsch => ?_⟩
      obtain ⟨S,hx,hsiz,hp',hnear⟩ := hu hsch
      exact ⟨S,hx,hsiz,fun y hy => ⟨hn,hm',hp' y hy⟩,hnear⟩

def late (U : Anchors d m g) :=
  (lateLabels d m).image (place U (index d m)) ∪ Program.finalSlots d m g

theorem late_size :
    ((late U).card : ℝ) ≤ 3 * ((m:ℝ)+1) * (4:ℝ)^(20*d*m) := by
  have hh : ((late U).card : ℝ) ≤
      (((lateLabels d m).image (place U (index d m))).card : ℝ) +
        (Program.finalSlots d m g).card := by
    exact_mod_cast Finset.card_union_le _ _
  exact hh.trans ((add_le_add (late_count _) (Program.final_count _ _ _)).trans_eq (by ring))

theorem late_scale (i : ℕ) (hi : i ∈ late U) : m/2 ≤ (process g T J).scale i := by
  rcases Finset.mem_union.mp hi with h|h
  · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    rw [process,place_scale U T (J.process g) (J.link g) (index d m) (J.label_scale g)]
    exact (lateLabels_mem b).mp hb |>.1.le
  · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
    rw [process,joined_scale,J.late g hl]
    omega

def endControl (E : ℝ) (b : S9.CertificateBounds) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (states W T U J R m ω).pending = ∅ →
    (∀ x, ω ∉ J.event ((m,2),x)) →
    DiagonalControl (W.physical d m g ω) E (height g m) b (states W T U J R m ω).live

variable {b : S9.CertificateBounds}

theorem mixed_finish (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (hc : (d:ℝ) ≤ Ch) (hdiag : endControl W T U J R E b) :
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
      S9.allPrincipalInvertible (W.physical d m g ω) E →
      Survives (replayMarks W T U J R hd hk hm hc).trace (process g T J) (late U) ω →
      EndpointControl (W.physical d m g ω) E (height g m) b := by
  filter_upwards [hdiag,W.exact_matrix (ranks capacity) d m g] with ω hw he
  intro hi hs
  have hclear := cleared_at_end (replayMarks W T U J R hd hk hm hc).trace
    (process g T J) (place U (index d m)) (fun _ => Set.Subset.refl _)
    (by omega) (extra := Program.finalSlots d m g) hs
  have hp : (states W T U J R m ω).pending = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hclear x ⟨by omega,le_rfl,hx⟩
  have hh := SolS9.periodicHamiltonian_isHermitian_proof d m (g*P.R) (W.trueConfig d m ω)
  rw [he] at hh
  refine (hw hp ?_).endpoint (by unfold height; positivity) (W.physical_symm d m g ω) hh hi
  intro x
  have hl : atSite m 2 x ∈ last d m := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have hu := hs.2 _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hl,rfl⟩)))
  rw [process,joined_event] at hu
  change ω ∉ J.event (decode d m (atSite m 2 x)) at hu
  rwa [atSite,Equiv.apply_symm_apply] at hu

def trial (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (hc : (d:ℝ) ≤ Ch) (hdiag : endControl W T U J R E b)
    (hest : ∀ i, W.LocalEstimate (ranks capacity) g a c (process g T J) i) :
    W.TrialPlan (ranks capacity) g E b Ch a c 3 m where
  trace := (replayMarks W T U J R hd hk hm hc).trace
  C := rfl
  measurable := by
    intro j x
    change MeasurableSet (snapshot (states W T U J R) g j x)
    by_cases hj : startDepth g < j
    · by_cases hm' : j ≤ m
      · simpa only [snapshot,hj,hm',true_and] using known_pending W T U J R (by omega) j x
      · simp [snapshot,hm']
    · simp [snapshot,hj]
  births := occurrence_measurable U T (J.process g) (J.link g) (index d m)
  process := process g T J
  slot := place U (index d m)
  inj := place_inj U _ (index d m).injective
  index := place_scale U T (J.process g) (J.link g) _ (J.label_scale g)
  birth_in := fun _ => Set.Subset.refl _
  estimates := hest
  late := late U
  count := late_size U
  after := late_scale T U J
  endpoint := mixed_finish W T U J R hd hg hk hm hc hdiag

end Anderson.Scheduling.Schedule.Replay
