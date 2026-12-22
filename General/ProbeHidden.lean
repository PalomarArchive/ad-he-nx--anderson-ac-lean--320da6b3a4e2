module

public import General.PhysicalInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A tag and a value are separate questions. The value retains its
conditional moments until the first query of that value. -/
noncomputable section
namespace Anderson.Split.Probe
open MeasureTheory Set Seeds

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]

def hiddenSpace (i : ι) : MeasurableSpace (Experiment α ι) where
  MeasurableSet' A := Hidden i A
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl,fun z u x => not_congr (h.2 z u x)⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,fun z u x => ?_⟩
    rw [mem_iUnion,mem_iUnion]
    exact exists_congr fun n => (h n).2 z u x

theorem unqueried (i : ι) (q : Probe ι) (h : q ≠ terminal i) :
    Measurable[hiddenSpace i] (observe (α := α) q) := by
  intro B hB
  refine ⟨hB.preimage (observe_meas _),?_⟩
  intro z u x
  have he : observe q (insertStream i ((z,x),u)) = observe q (insertStream i ((z,0),u)) := by
    cases q with
    | tag j => by_cases hj : j = i <;> simp [observe,insertStream,replace,hj]
    | terminal j =>
      have hj : j ≠ i := fun e => h (congrArg terminal e)
      simp [observe,insertStream,replace,hj]
    | digit j k => by_cases hj : j = i <;> simp [observe,seeds,insertStream,replace,hj]
    | stream j => by_cases hj : j = i <;> simp [observe,seeds,insertStream,replace,hj]
  rw [mem_preimage,mem_preimage,he]

theorem fresh_mark (choose : ℕ → Experiment α ι → Probe ι)
    (hp : (protocol choose).Predictable) (i : ι) (n : ℕ)
    (E : Set (Experiment α ι)) (he : MeasurableSet[(protocol choose).learned n] E)
    (hs : E ⊆ (protocol choose).safe (fun _ q => q ≠ terminal i) n)
    (A : Set (Experiment α ι)) (ha : MeasurableSet[(protocol choose).learned n] A) :
    Hidden i (A ∩ E) := by
  have hm : Measurable[hiddenSpace i] (Prod.fst : Experiment α ι → α) := by
    intro B hB
    exact ⟨hB.preimage measurable_fst,fun _ _ _ => Iff.rfl⟩
  exact (protocol choose).selected hp (hiddenSpace i) hm.comap_le (fun _ q => q ≠ terminal i)
    (fun _ => unqueried _) n E he hs A ha

theorem tagged_scalar {P : Law} {p : ℝ} (W : Split P p)
    (Q : Measure α) [IsProbabilityMeasure Q]
    (choose : ℕ → Experiment α ι → Probe ι) (hp : (protocol choose).Predictable) (i : ι) (n : ℕ)
    (E : Set (Experiment α ι)) (he : MeasurableSet[(protocol choose).learned n] E)
    (hs : E ⊆ (protocol choose).safe (fun _ q => q ≠ terminal i) n)
    (A : Set (Experiment α ι)) (ha : MeasurableSet[(protocol choose).learned n] A)
    (hpos : 0 < (W.random Q _).real (A ∩ E)) {g : ℝ} (hg : 0 < g) (m : ℕ) :
    Sharp.ScalarLaw (W.conditioned Q (A ∩ E)) (initial g m) (1 - height g m / initial g m)
      (max 1 W.τ.R) (fun ω => g * mark i ω) :=
  W.selected_mark Q (fresh_mark choose hp i n E he hs A ha) hpos hg m

end Anderson.Split.Probe
