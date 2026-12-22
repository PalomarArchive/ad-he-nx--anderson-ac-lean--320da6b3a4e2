module

public import General.BlockPast
public import General.BlockSize
public import General.TagProtocol
public import General.Stopped

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A stopped list of matrix increments for a concrete initial tile.
The history before a draw keeps the external decisions and the retained
ranks. Locality also records that later tiles and future bits are unused. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split AndersonAC.S45 AndersonAC.AgentS45 Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {j : Block d m g}

abbrev atSlot (j : Block d m g) :=
  (tileOrder j).tagFiltration (location d m).toEmbedding

structure PreScore (j : Block d m g) (C : ℝ) where
  s : ℕ
  dim : Fin s → ℕ
  kind : Fin s → MonitorKind
  run : ℕ → Sample d m → Bool
  eval : ∀ i : Fin s, ℕ → Sample d m → SiteNum d m → ℝ → CMat (Fin (dim i))
  drive : ∀ k < (tileOrder j).sites.card, @Measurable _ Bool (atSlot j k) ⊤ (run k)
  measurable : ∀ i k x, @StronglyMeasurable ((Sample d m) × ℝ) (CMat (Fin (dim i))) _
    ((atSlot j k).prod (borel ℝ)) (fun a => eval i k a.1 x a.2)
  hermitian : ∀ i k ω x z, (eval i k ω x z).IsHermitian
  dimensions : (∑ i, (dim i : ℝ)) ≤ C * (width d g : ℝ)
  run_local : ∀ k < (tileOrder j).sites.card, ∀ x y, Agrees g (number j+1) x y → run k x = run k y
  eval_local : ∀ i k, k < (tileOrder j).sites.card → ∀ x y, Agrees g (number j+1) x y →
    eval i k x = eval i k y

namespace PreScore
variable (T : PreScore j C)

def sample (i : Fin T.s) : ℕ → Sample d m → CMat (Fin (T.dim i)) :=
  rawOf (M := (tileOrder j).sites.card) T.run (fun k ω => (tileOrder j).nextSite k ω.1)
    ((tileOrder j).installed (location d m).toEmbedding g) T.eval i

def crossing : Set (Sample d m) :=
  {ω | ∃ i N, monitorBudget (initial g m) (T.kind i) < ‖partialSum (T.sample i) N ω‖}

theorem sample_local (i : Fin T.s) (k : ℕ) {x y : Sample d m} (h : Agrees g (number j+1) x y) :
    T.sample i (k+1) x = T.sample i (k+1) y := by
  by_cases hk : k < (tileOrder j).sites.card
  · have hn := (tileOrder j).next_respects k x.1 y.1 (fun _ _ => h.1 j (Nat.lt_succ_self _) _)
    have hmem := (tileOrder j).mem k hk y.1
    have hu := (tileOrder j).anti y.1 (Nat.zero_le k) hmem
    have hh := home_of_mem (location_in_block j _ hu)
    have he := (h.2 (location d m ((tileOrder j).nextSite k y.1)) (by rw [hh]; exact Nat.lt_succ_self _)).2
    simp only [sample,rawOf,hk,true_and,T.run_local k hk x y h,T.eval_local i k hk x y h,
      Order.installed,hn,mark,Equiv.toEmbedding_apply,he]
  · simp [sample,rawOf,hk]

theorem sample_measurable (i : Fin T.s) (k : ℕ) : StronglyMeasurable (T.sample i (k+1)) := by
  by_cases hk : k < (tileOrder j).sites.card
  · have hr : MeasurableSet {ω | T.run k ω = true} :=
      (atSlot j).le k _ (T.drive k hk (t := {true}) trivial)
    have hproj : @Measurable (Sample d m) ((Sample d m) × ℝ) inferInstance
        ((atSlot j k).prod (borel ℝ))
        (fun ω => (ω,(tileOrder j).installed (location d m).toEmbedding g k ω)) := by
      have h1 : @Measurable (Sample d m) (Sample d m) inferInstance (atSlot j k) id :=
        fun s hs => (atSlot j).le k s hs
      exact h1.prodMk ((tileOrder j).installed_meas (location d m).toEmbedding g k)
    simp only [sample,rawOf,hk,true_and]
    apply StronglyMeasurable.ite hr _ stronglyMeasurable_const
    let V := (tileOrder j).installed (location d m).toEmbedding g k
    have he : (fun ω : Sample d m => T.eval i k ω ((tileOrder j).nextSite k ω.1) (V ω)) =
        fun ω => ∑ x, if (tileOrder j).nextSite k ω.1 = x then T.eval i k ω x (V ω) else 0 := by
      funext ω
      rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
    rw [he]
    refine Finset.stronglyMeasurable_fun_sum _ fun x _ => ?_
    have hset : MeasurableSet {ω : Sample d m | (tileOrder j).nextSite k ω.1 = x} :=
      (((tileOrder j).next_meas k).comp measurable_fst) (t := {x}) trivial
    exact StronglyMeasurable.ite hset ((T.measurable i k x).comp_measurable hproj)
      stronglyMeasurable_const
  · simp only [sample,rawOf,hk,false_and,if_false]
    exact stronglyMeasurable_const

theorem crossing_known : MeasurableSet[blocks d m g (number j+1)] T.crossing := by
  constructor
  · have hm (i : Fin T.s) (N : ℕ) : StronglyMeasurable (partialSum (T.sample i) N) :=
      Finset.stronglyMeasurable_fun_sum _ (fun k _ => T.sample_measurable i k)
    simp only [crossing,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (hm i n).norm.measurable)
  · intro x y he
    have hh (i : Fin T.s) (N : ℕ) : partialSum (T.sample i) N x = partialSum (T.sample i) N y :=
      Finset.sum_congr rfl fun k _ => T.sample_local i k he
    simp only [crossing,mem_setOf_eq,hh]

end PreScore
end Anderson.Scheduling
