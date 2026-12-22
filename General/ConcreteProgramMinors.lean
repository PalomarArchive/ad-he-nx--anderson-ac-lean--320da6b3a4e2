module

public import General.ConcreteProgramAtomless
public import General.ConcreteProgramPhysical
public import General.ConcreteTraceMinor

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Simultaneous almost sure invertibility of all principal minors
supported on sites still fresh at trial entry. The entry matrix may
depend on every exterior coordinate, including all previous choices. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

variable {α ι β : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
    [MeasurableSpace β] {P : Law} {p g : ℝ} (W : Split P p)
    (Q : Measure α) [IsProbabilityMeasure Q]

theorem avoid_clearing (hg : 0 < g) (i : ι) (n : ℕ)
    {f : Experiment α ι → β} (hf : Measurable f)
    (hf' : ∀ z : Exterior α ι, Measurable[past n] (fun u => f (insertStream i (z,u))))
    {D : Set (β × ℝ)} (hD : MeasurableSet D)
    (hu : ∀ b, (Prod.mk b ⁻¹' D).Subsingleton) :
    ∀ᵐ ω ∂W.random Q ι, (f ω,W.reveal.clearing g n (seeds i ω)) ∉ D := by
  have ht := W.insert_preserves Q i
  have hm := (hD.preimage (hf.prodMk ((W.reveal.clearing_input g n).measurable.comp
    (W.seeds_preserve Q i).measurable))).compl
  rw [← ht.map_eq]
  refine (ae_map_iff ht.measurable.aemeasurable hm).mpr ?_
  refine (Measure.ae_prod_iff_ae_ae (hm.preimage ht.measurable)).mpr ?_
  let Φ : (β × ℝ) × ℝ → β × ℝ := fun z => (z.1.1,g * (z.2 - z.1.2))
  have hΦ : Measurable Φ := (measurable_fst.comp measurable_fst).prodMk
    (measurable_const.mul (measurable_snd.sub (measurable_snd.comp measurable_fst)))
  refine ae_of_all _ fun z => ?_
  have h : ∀ a, (Prod.mk a ⁻¹' (Φ ⁻¹' D)).Subsingleton := by
    intro a u h₁ v h₂
    exact sub_left_inj.mp (mul_left_cancel₀ hg.ne' (hu a.1
      (show g*(u-a.2) ∈ Prod.mk a.1 ⁻¹' D from h₁)
      (show g*(v-a.2) ∈ Prod.mk a.1 ⁻¹' D from h₂)))
  change ∀ᵐ u ∂streamLaw, (f (insertStream i (z,u)),
    W.reveal.clearing g n (seeds i (insertStream i (z,u)))) ∉ D
  simp only [seeds_insert]
  exact W.reveal.avoid ((hf' z).prodMk (W.reveal.adapted n)) (hD.preimage hΦ) h

end Anderson.Split

namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History Seeds
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

namespace Minors
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ok (T : Finset ι) (M : Matrix ι ι ℝ) :=
  IsUnit ((M.submatrix (fun i : T => i.val) (fun i : T => i.val)).det)

def exceptional (T : Finset ι) (x : ι) : Set (Matrix ι ι ℝ × ℝ) :=
  {z | ok (T.erase x) z.1 ∧ ¬ok T (z.1 + Matrix.diagonal (Pi.single x z.2))}

theorem ok_measurable (T : Finset ι) : MeasurableSet {M | ok T M} := by
  simp only [ok,isUnit_iff_ne_zero]
  exact (measurableSet_eq_fun
    (continuous_id.matrix_submatrix (fun i : T => i.val) (fun i : T => i.val)).matrix_det.measurable
    measurable_const).compl

theorem exceptional_measurable (T : Finset ι) (x : ι) : MeasurableSet (exceptional T x) := by
  have h : Measurable (fun z : Matrix ι ι ℝ × ℝ =>
      z.1 + Matrix.diagonal (Pi.single x z.2)) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.add_apply]
    refine Measurable.add measurable_fst.eval_matrix ?_
    by_cases hab : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq]
      by_cases ha : a = x
      · subst a
        simp only [Pi.single_eq_same]
        exact measurable_snd
      · simp only [Pi.single_eq_of_ne ha]; exact measurable_const
    · simp only [Matrix.diagonal_apply_ne _ hab]; exact measurable_const
  exact ((ok_measurable (T.erase x)).preimage measurable_fst).inter
    ((ok_measurable T).preimage h).compl

omit [Fintype ι] in
theorem exceptional_unique (T : Finset ι) (x : ι) (hx : x ∈ T) (M : Matrix ι ι ℝ) :
    (Prod.mk M ⁻¹' exceptional T x).Subsingleton :=
  fun _ hu _ hv => minor_unique M x T hx hu.1 hu.2 hv.2

def leave (M : Matrix ι ι ℝ) (ξ : ι → ℝ) (x : ι) :=
  M + Matrix.diagonal (fun y => if y = x then 0 else ξ y)

omit [Fintype ι] in
theorem leave_add (M : Matrix ι ι ℝ) (ξ : ι → ℝ) (x : ι) :
    leave M ξ x + Matrix.diagonal (Pi.single x (ξ x)) = M + Matrix.diagonal ξ := by
  rw [leave,add_assoc,Matrix.diagonal_add]
  congr 2
  funext y
  by_cases h : y = x <;> simp [h]

omit [Fintype ι] in
theorem leave_ok (M : Matrix ι ι ℝ) (ξ : ι → ℝ) (x : ι) (T : Finset ι)
    (h : ok (T.erase x) (M + Matrix.diagonal ξ)) : ok (T.erase x) (leave M ξ x) := by
  unfold ok at *
  have he : (leave M ξ x).submatrix (fun i : ↥(T.erase x) => i.val)
      (fun i : ↥(T.erase x) => i.val) = (M + Matrix.diagonal ξ).submatrix
        (fun i : ↥(T.erase x) => i.val) (fun i : ↥(T.erase x) => i.val) := by
    ext a b
    simp [leave,Matrix.diagonal_apply,(Finset.mem_erase.mp a.property).1]
  rw [he]
  exact h

end Minors

open Minors

variable {P : Law} {d m i j : ℕ} {g : ℝ} (W : Split P (rarity d))
    {U A' : Sites d m} {M0 : Sample d m → Matrix U U ℝ}

theorem readable_minors (hg : 0 < g) (hM : Measurable[info g i (liveAccess g j U A')] M0) :
    ∀ᵐ ω ∂ W.random (ranks capacity) (Torus d m), ∀ T : Finset ↥U,
      (∀ x ∈ T, x.val ∉ A') → IsUnit (((M0 ω + Matrix.diagonal
        (fun x : U => W.reveal.clearing g (j-startDepth g) (ω.2 x.val).2.2)).submatrix
        (fun i : T => i.val) (fun i : T => i.val)).det) := by
  let n := j - startDepth g
  let ξ := fun (ω : Sample d m) (x : U) => W.reveal.clearing g n (seeds x.val ω)
  have hm : Measurable M0 := hM.mono info.ambient le_rfl
  have hξ (x : U) : Measurable fun ω => ξ ω x :=
    (W.reveal.clearing_input g n).measurable.comp
      (W.seeds_preserve (ranks capacity) x.val).measurable
  apply ae_all_iff.mpr
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.Nonempty
    · obtain ⟨x,hx⟩ := he
      by_cases ha : x.val ∈ A'
      · exact ae_of_all _ fun _ h => (h x hx ha).elim
      let f : Sample d m → Matrix U U ℝ := fun ω => leave (M0 ω) (ξ ω) x
      have hf : Measurable f := by
        refine Measurable.of_eval_matrix _ fun a b => ?_
        simp only [f,leave,Matrix.add_apply]
        refine Measurable.add hm.eval_matrix ?_
        by_cases hab : a = b
        · subst b
          simp only [Matrix.diagonal_apply_eq]
          by_cases h : a = x
          · simp only [h,ite_true]; exact measurable_const
          · simp only [ite_eq_right h]; exact hξ _
        · simp only [Matrix.diagonal_apply_ne _ hab]; exact measurable_const
      have hf' : ∀ z, Measurable[past n] (fun u => f (insertStream x.val (z,u))) := by
        intro z
        let : MeasurableSpace Stream := past n
        have h₀ : Measurable[past n] (fun u => M0 (insertStream x.val (z,u))) :=
          fun _ hs => ((hM hs).2.1 _ _ ⟨x.property,ha,rfl⟩).2 z
        refine Measurable.of_eval_matrix _ fun a b => ?_
        simp only [f,leave,Matrix.add_apply]
        refine Measurable.add h₀.eval_matrix ?_
        by_cases hab : a = b
        · subst b
          simp only [Matrix.diagonal_apply_eq]
          by_cases h : a = x
          · simp only [h,ite_true]; exact measurable_const
          have hne : a.val ≠ x.val := fun he => h (Subtype.ext he)
          simp only [ite_eq_right h,ξ,seeds,insertStream,replace,ite_eq_right hne]
          exact measurable_const
        · simp only [Matrix.diagonal_apply_ne _ hab]; exact measurable_const
      have havoid := W.avoid_clearing (ranks capacity) hg x.val n hf hf'
        (exceptional_measurable T x) (exceptional_unique T x hx)
      filter_upwards [ih _ (Finset.erase_ssubset hx),havoid] with ω hsmall hgood h
      by_contra hb
      apply hgood
      refine ⟨leave_ok _ _ _ _ (hsmall (fun a ha => h a (Finset.mem_of_mem_erase ha))),?_⟩
      change ¬ok T (leave (M0 ω) (ξ ω) x + Matrix.diagonal (Pi.single x (ξ ω x)))
      rw [leave_add]
      exact hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      exact ae_of_all _ fun _ _ => by rw [Matrix.det_isEmpty]; exact isUnit_one

end Anderson.Scheduling.Schedule.Replay
