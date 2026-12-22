module

public import AndersonAC.S78Abort.Abort
public import AndersonAC.S78Pending.Pending
public import AndersonAC.S78Union.Bounds
public import AndersonAC.S78.ChronologicalBridge
public import General.Finite

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Adapted from the RunLaw and SlotProcess arguments of Yao Xu, anderson-ac-lean4,
Apache-2.0. Matrix events use an arbitrary boxed law and its actual coupling.
The estimate below tends to one at each energy. The martingale and tile
constructions supply the fields of Run in the subsequent modules.
-/
noncomputable section
namespace Anderson.History
open MeasureTheory Set Filter Topology AndersonAC AndersonAC.S78
open AndersonAC.SolS78 hiding birthBound BirthProcess
open scoped ENNReal

/-- A chronological slot process for the births of one run (08-history.tex:52–80). -/
structure SlotBirths (d m : ℕ) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  process : BirthProcess Ω
  slot : BirthLabel (Torus d m) → ℕ
  slot_injective : Function.Injective slot
  slot_scale : ∀ a, process.scale (slot a) = a.scale
  conditional : ∀ n, ∀ᵐ ω ∂μ,
    μ[(process.event n).indicator (fun _ => (1 : ℝ)) | process.history n] ω ≤
      birthBound c (process.scale n)

theorem birthBound_anti_scale {c : ℝ} (hc : 0 ≤ c) {i j : ℕ} (hij : i ≤ j) :
    birthBound c j ≤ birthBound c i := by
  unfold birthBound
  apply Real.exp_le_exp.mpr
  have : (4 : ℝ) ^ (c * (i : ℝ)) ≤ (4 : ℝ) ^ (c * (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hc)
  linarith

/-- (history-joint) for label-indexed births contained in their slot events. -/
theorem birth_joint_of_slots {d m : ℕ} {c : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (P : SlotBirths d m c μ)
    (birth : BirthLabel (Torus d m) → Set Ω)
    (hbirth : ∀ a, birth a ⊆ P.process.event (P.slot a))
    (S : Finset (BirthLabel (Torus d m))) :
    μ (⋂ a ∈ S, birth a) ≤ ENNReal.ofReal (witnessWeight c S) := by
  classical
  have hsub : (⋂ a ∈ S, birth a) ⊆ ⋂ n ∈ S.image P.slot, P.process.event n := by
    intro ω hω
    simp only [Set.mem_iInter] at hω ⊢
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    exact hbirth a (hω a ha)
  refine le_trans (measure_mono hsub) (le_trans
    (chronological_joint_for_section μ P.process c P.conditional (S.image P.slot)) (le_of_eq ?_))
  congr 1
  rw [Finset.prod_image (fun a _ b _ h => P.slot_injective h)]
  unfold witnessWeight
  exact Finset.prod_congr rfl (fun a _ => by rw [P.slot_scale])

/-- One slot event has probability at most its conditional bound. -/
theorem slot_event_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : BirthProcess Ω) (c : ℝ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ,
      μ[(B.event n).indicator (fun _ => (1 : ℝ)) | B.history n] ω ≤ birthBound c (B.scale n))
    (n : ℕ) : μ (B.event n) ≤ ENNReal.ofReal (birthBound c (B.scale n)) := by
  have h := chronological_joint_for_section μ B c hbound {n}
  simpa using h

theorem historyExponent_pos (d : ℕ) (hd : 3 ≤ d) (c : ℝ) (hc : 0 < c) :
    0 < historyExponent d c := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hnu : 0 < nu d := by unfold nu S78.delta; positivity
  have hα : 0 < historyAlpha d := by unfold historyAlpha; positivity
  unfold historyExponent
  exact lt_min (by positivity) (by positivity)

theorem birthBound_anti_exponent {a b : ℝ} (hab : a ≤ b) (j : ℕ) :
    birthBound b j ≤ birthBound a j := by
  unfold birthBound
  apply Real.exp_le_exp.mpr
  have : (4 : ℝ) ^ (a * (j : ℝ)) ≤ (4 : ℝ) ^ (b * (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg j))
  linarith

theorem run_failure_le_abortBound (d m : ℕ) (q Clate : ℝ) (hq : 0 ≤ q) (hClate : 0 ≤ Clate)
    (P L : ℝ) (hP : P ≤ (4 : ℝ) ^ (20 * d * m) * birthBound q (m / 2))
    (hL : L ≤ (Clate * ((m : ℝ) + 1) * (4 : ℝ) ^ (20 * d * m)) * birthBound q (m / 2)) :
    P + L ≤ abortBound d m q Clate := by
  have hJ : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := m) (b := 2) (by norm_num)
    have h' : (m : ℝ) < ((m / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast h
    linarith
  have hpow : (4 : ℝ) ^ (q * ((m : ℝ) / 2 - 1)) ≤ (4 : ℝ) ^ (q * ((m / 2 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hJ hq)
  have hexp : (4 : ℝ) ^ (20 * d * m) * birthBound q (m / 2) ≤
      Real.exp (20 * (d : ℝ) * (m : ℝ) * Real.log 4 - (4 : ℝ) ^ (q * ((m : ℝ) / 2 - 1))) := by
    unfold birthBound
    have h4 : (4 : ℝ) ^ (20 * d * m) = Real.exp (20 * (d : ℝ) * (m : ℝ) * Real.log 4) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      push_cast; ring_nf
    rw [h4, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hB : 0 ≤ (4 : ℝ) ^ (20 * d * m) * birthBound q (m / 2) := by
    unfold birthBound; positivity
  unfold abortBound
  have hm : 0 ≤ Clate * ((m : ℝ) + 1) := by positivity
  calc P + L ≤ (4 : ℝ) ^ (20 * d * m) * birthBound q (m / 2) +
        (Clate * ((m : ℝ) + 1)) * ((4 : ℝ) ^ (20 * d * m) * birthBound q (m / 2)) := by
          nlinarith
    _ = (1 + Clate * ((m : ℝ) + 1)) * ((4 : ℝ) ^ (20 * d * m) * birthBound q (m / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by linarith)


/-- The inputs for one volume. Slots are ordered by retained history.
Each failure has a conditional upper bound before its slot. -/
structure Run (P : Law) (d m n : ℕ) (g E : ℝ) (b : S9.CertificateBounds)
    (Ch c Clate : ℝ) (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  trueConfig : Ω → OAI.Anderson.TorusConfiguration d m
  trueConfig_measurable : Measurable trueConfig
  law : μ.map trueConfig = @OAI.Anderson.boxTorusLaw P.boxed d m
  history : PendingHistory d m n Ω
  history_C : history.C = Ch
  pending_measurable : ∀ j x, MeasurableSet (history.pending j x)
  birth_measurable : ∀ a, MeasurableSet (history.birth a)
  slots : SlotBirths d m c μ
  birth_in_slot : ∀ a, history.birth a ⊆ slots.process.event (slots.slot a)
  late : Finset ℕ
  late_card : (late.card : ℝ) ≤ Clate * ((m : ℝ) + 1) * (4 : ℝ) ^ (20 * d * m)
  late_scale : ∀ n ∈ late, m / 2 ≤ slots.process.scale n
  exceptional : Set Ω
  exceptional_null : μ exceptional = 0
  success : Set Ω
  failure_cover : successᶜ ⊆
    (⋃ x, history.pending (m / 2) x) ∪ (⋃ j ∈ late, slots.process.event j) ∪ exceptional
  certificate : success ⊆ trueConfig ⁻¹'
    S9.trueCertificateEvent d m (g * P.R) E (height g m) b

/-- History and late trials imply an exponentially small failure probability.
The constants and the start bound are independent of volume and energy. -/
theorem success_bound (d : ℕ) (hd : 3 ≤ d) (Ch c Clate : ℝ)
    (hCh : 1 ≤ Ch) (hc : 0 < c) (hClate : 0 ≤ Clate) :
    ∃ N : ℕ, ∀ (P : Law) (m n₀ : ℕ) (g E : ℝ) (b : S9.CertificateBounds)
      (Ω : Type) [MeasurableSpace Ω], N ≤ n₀ → 4*n₀ ≤ m →
      Run P d m n₀ g E b Ch c Clate Ω →
      1 - Real.exp (-(m : ℝ)) ≤ certificateProbability P d g E b m := by
  obtain ⟨Np, hNp⟩ := pending_site_bound_proof d hd c Ch hc hCh
  set q := min (historyExponent d c) c with hq_def
  have hq : 0 < q := lt_min (historyExponent_pos d hd c hc) hc
  obtain ⟨Na, hNa⟩ := uniform_abort_bound_proof d q Clate hq hClate
  refine ⟨max Np Na, ?_⟩
  intro P m n₀ g E b Ω _ hn₀ hm R
  have hNp' : Np ≤ n₀ := (le_max_left _ _).trans hn₀
  have hNa' : Na ≤ n₀ := (le_max_right _ _).trans hn₀
  haveI := R.prob
  have hJoint := birth_joint_of_slots R.slots R.history.birth R.birth_in_slot
  have hLate (n : ℕ) (hn : n ∈ R.late) :
      R.μ (R.slots.process.event n) ≤ ENNReal.ofReal (birthBound c (m / 2)) :=
    le_trans (slot_event_le R.slots.process c R.slots.conditional n)
      (ENNReal.ofReal_le_ofReal (birthBound_anti_scale hc.le (R.late_scale n hn)))
  set J := m / 2 with hJ
  have hJn : n₀ ≤ J := by omega
  have hJs : clearingScheduled J m := le_rfl
  -- pending sites at the cutoff
  have hsite : ∀ x, R.μ (R.history.pending J x) ≤ ENNReal.ofReal (birthBound q J) := by
    intro x
    refine le_trans (hNp m n₀ Ω R.μ R.history hNp' R.history_C R.pending_measurable
      R.birth_measurable hJoint J x hJn hJs) ?_
    exact ENNReal.ofReal_le_ofReal (birthBound_anti_exponent (min_le_left _ _) J)
  have hpend := cutoff_probability_bound_proof R.μ d m J (fun x => R.history.pending J x) q hsite
  have hlate := late_failure_bound_proof R.μ R.late R.slots.process.event (birthBound q J)
    (fun n hn => le_trans (hLate n hn)
      (ENNReal.ofReal_le_ofReal (birthBound_anti_exponent (min_le_right _ _) J)))
  have hBq : 0 ≤ birthBound q J := by unfold birthBound; positivity
  have hfail : R.μ R.successᶜ ≤ ENNReal.ofReal (abortBound d m q Clate) := by
    calc R.μ R.successᶜ
        ≤ R.μ ((⋃ x, R.history.pending J x) ∪ (⋃ n ∈ R.late, R.slots.process.event n) ∪
            R.exceptional) := measure_mono R.failure_cover
      _ ≤ R.μ ((⋃ x, R.history.pending J x) ∪ (⋃ n ∈ R.late, R.slots.process.event n)) +
            R.μ R.exceptional := measure_union_le _ _
      _ = R.μ ((⋃ x, R.history.pending J x) ∪ (⋃ n ∈ R.late, R.slots.process.event n)) := by
          rw [R.exceptional_null, add_zero]
      _ ≤ R.μ (⋃ x, R.history.pending J x) + R.μ (⋃ n ∈ R.late, R.slots.process.event n) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (20 * d * m) * birthBound q J) +
            ENNReal.ofReal ((R.late.card : ℝ) * birthBound q J) := add_le_add hpend hlate
      _ = ENNReal.ofReal ((4 : ℝ) ^ (20 * d * m) * birthBound q J +
            (R.late.card : ℝ) * birthBound q J) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (abortBound d m q Clate) := by
          apply ENNReal.ofReal_le_ofReal
          exact run_failure_le_abortBound d m q Clate hq.le hClate _ _ le_rfl
            (mul_le_mul_of_nonneg_right R.late_card hBq)
  have habort := hNa n₀ m hNa' hm

  let A := S9.trueCertificateEvent d m (g * P.R) E (height g m) b
  have hA : MeasurableSet A := SolS9.trueCertificateEvent_measurable_proof _ _ _ _ _ _
  have hAbs : R.μ (R.trueConfig ⁻¹' A)ᶜ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ))) :=
    (measure_mono (compl_subset_compl.mpr R.certificate)).trans
      (hfail.trans (ENNReal.ofReal_le_ofReal habort))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAbs
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  change R.μ.real (R.trueConfig ⁻¹' A)ᶜ ≤ _ at hr
  rw [measureReal_compl (hA.preimage R.trueConfig_measurable), probReal_univ] at hr
  change 1 - _ ≤ (@OAI.Anderson.boxTorusLaw P.boxed d m).real A
  rw [← R.law, Measure.real, Measure.map_apply R.trueConfig_measurable hA]
  exact sub_le_comm.mp hr

/-- Existence of successful trial mechanisms, without a postulated certificate
probability. The history starts one stage earlier if preliminary failures are
recorded in the first snapshot. -/
def Construction (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∃ Ch c Clate : ℝ, 1 ≤ Ch ∧ 0 < c ∧ 0 ≤ Clate ∧
    ∀ N : ℕ, ∃ t : ℝ, 0 < t ∧ ∀ g : ℝ, 0 < g → g < t →
      ∃ (n : ℕ) (b : S9.CertificateBounds), N ≤ n ∧
        ∀ E ∈ OAI.Anderson.energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
          ∃ (Ω : Type) (_ : MeasurableSpace Ω), Nonempty (Run P d m n g E b Ch c Clate Ω)

theorem Construction.propositionFive {e₂ : ℝ} (h : Construction e₂) : PropositionFive e₂ := by
  intro d hd P hm hv
  obtain ⟨Ch,c,Clate,hCh,hc,hl,hr⟩ := h d hd P hm hv
  obtain ⟨N, hN⟩ := success_bound d hd Ch c Clate hCh hc hl
  obtain ⟨t, ht, hsmall⟩ := hr N
  refine ⟨t, ht, fun g hg hgt => ?_⟩
  obtain ⟨n, b, hn, hrun⟩ := hsmall g hg hgt
  refine ⟨b, fun E hE => ?_⟩
  have hlim : Tendsto (fun m : ℕ => 1 - Real.exp (-(m : ℝ))) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hrun E hE, eventually_ge_atTop (4 * n)] with m hΩ hm'
    obtain ⟨Ω, _, ⟨R⟩⟩ := hΩ
    exact hN _ _ _ _ _ _ Ω hn hm' R
  · letI : OAI.Anderson.SiteLaw := P.boxed
    exact Eventually.of_forall fun m => by unfold certificateProbability; exact measureReal_le_one

theorem Construction.tup0035 {e₂ : ℝ} (he : 0 < e₂) (h : Construction e₂) : TUP0035 :=
  tup0035_of_propositionFive he h.propositionFive

end Anderson.History
