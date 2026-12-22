module

public import General.Reveal
public import General.Seeds

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A process driven by one fresh uniform seed per depth. The set of
reachable posterior laws is finite at every fixed depth. -/
noncomputable section
namespace Anderson.Posterior
open MeasureTheory Set Pruning Seeds Filter Topology
open scoped ENNReal

variable {P : Law} {root : Cell} {n : ℕ}

namespace Node
def selector (s : Node P root n) : Selector s.prob :=
  Classical.choice (selector_exists s.prob s.prob_nonneg s.prob_sum)

def advance (s : Node P root n) (u : ℝ) : Node P root (n+1) :=
  s.after (s.selector.select u)

theorem advance_meas (s : Node P root n) (B : Set (Node P root (n+1))) :
    MeasurableSet (s.advance ⁻¹' B) := by
  have he : s.advance ⁻¹' B =
      ⋃ i : s.Choice, ⋃ (_ : s.after i ∈ B), {u | s.selector.select u = i} := by
    ext u
    simp [advance]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => s.selector.measurable i
end Node

namespace Walk
variable (s : Node P root 0)

def path : (n : ℕ) → Stream → Node P root n
  | 0, _ => s
  | n+1, u => (path n u).advance (u n)

theorem reachable (n : ℕ) : (range (path s n)).Finite := by
  induction n with
  | zero =>
    change (range (fun _ : Stream => s)).Finite
    rw [range_const]
    exact finite_singleton _
  | succ n ih =>
    refine (ih.biUnion (t := fun r => range r.after)
      (fun r _ => finite_range r.after)).subset ?_
    rintro _ ⟨u,rfl⟩
    exact mem_iUnion₂.mpr ⟨path s n u, mem_range_self u, (path s n u).selector.select (u n), rfl⟩

theorem finite_laws (n : ℕ) : (range (fun u => (path s n u).law.μ)).Finite := by
  exact ((reachable s n).image (fun r => r.law.μ)).subset
    (by rintro _ ⟨u,rfl⟩; exact ⟨_,mem_range_self u,rfl⟩)

theorem adapted (n : ℕ) (B : Set (Node P root n)) :
    MeasurableSet[past n] (path s n ⁻¹' B) := by
  induction n with
  | zero =>
    by_cases h : s ∈ B
    · have he : path s 0 ⁻¹' B = univ := eq_univ_of_forall fun _ => h
      rw [he]
      exact MeasurableSet.univ
    · have he : path s 0 ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun _ => h
      rw [he]
      exact @MeasurableSet.empty Stream (past 0)
  | succ n ih =>
    let E (r : Node P root n) := (path s n ⁻¹' {r}) ∩ {u : Stream | r.advance (u n) ∈ B}
    have he : path s (n+1) ⁻¹' B = ⋃ r ∈ range (path s n), E r := by
      ext u
      rw [mem_iUnion₂]
      constructor
      · intro hu
        exact ⟨path s n u,mem_range_self u,rfl,hu⟩
      · rintro ⟨r,_,hr,hu⟩
        have h : path s n u = r := hr
        subst r
        exact hu
    rw [he]
    refine MeasurableSet.biUnion (reachable s n).countable fun r _ => ?_
    have h₁ : MeasurableSet[past (n+1)] (path s n ⁻¹' {r}) :=
      past_mono (Nat.le_succ n) _ (ih _)
    exact h₁.inter ((r.advance_meas B).preimage (past_eval n))

theorem observable (n : ℕ) (f : Node P root n → ℝ) :
    Measurable[past n] (fun u => f (path s n u)) :=
  fun B _ => adapted s n (f ⁻¹' B)

theorem observable_int (n : ℕ) (f : Node P root n → ℝ) :
    Integrable (fun u => f (path s n u)) streamLaw := by
  obtain ⟨B,hB⟩ := ((reachable s n).image (fun r => ‖f r‖)).bddAbove
  have hm := (observable s n f).mono (past_le n) le_rfl
  exact Integrable.of_bound hm.aestronglyMeasurable B
    (ae_of_all _ fun u => hB ⟨path s n u,mem_range_self u,rfl⟩)

def M (n : ℕ) (u : Stream) : ℝ := (path s n u).law.mean

theorem M_adapted (n : ℕ) : Measurable[past n] (M s n) :=
  observable s n (fun r => r.law.mean)

theorem M_int (n : ℕ) : Integrable (M s n) streamLaw :=
  observable_int s n (fun r => r.law.mean)

theorem decreasing (u : Stream) : Antitone (fun n => (path s n u).cell.region) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (path s n u).nested ((path s n u).selector.select (u n))

theorem in_earlier (u : Stream) {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ x ∂(path s n u).law.μ, x ∈ (path s m u).cell.region :=
  (path s n u).inside.mono fun _ hx => decreasing s u hmn hx

theorem close (u : Stream) {m n : ℕ} (hmn : m ≤ n) :
    |M s n u - M s m u| ≤ (path s m u).cell.width :=
  deviation (path s m u).inside (mean_mem (in_earlier s u hmn))

theorem envelope_limit (C : ℝ) : Tendsto (envelope C) atTop (𝓝 0) := by
  have h (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have he : envelope C = fun n : ℕ =>
      C * (((n:ℝ)^2 * (1/2:ℝ)^n) + 2*((n:ℝ)^1 * (1/2:ℝ)^n) +
        ((n:ℝ)^0 * (1/2:ℝ)^n)) := by
    funext n
    unfold envelope
    ring
  rw [he]
  simpa only [mul_zero,add_zero] using
    (((h 2).add ((h 1).const_mul 2)).add (h 0)).const_mul C

variable {C : ℝ} (hC : UniformDiameter P root C)

include hC in
theorem converges (u : Stream) : ∃ x, Tendsto (fun n => M s n u) atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := ((envelope_limit C).eventually (gt_mem_nhds hε)).exists
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (close s u hn).trans_lt ((hC N (path s N u)).trans_lt hN)

def value (u : Stream) := (converges s hC u).choose

theorem tends (u : Stream) : Tendsto (fun n => M s n u) atTop (𝓝 (value s hC u)) :=
  (converges s hC u).choose_spec

theorem value_meas : Measurable (value s hC) :=
  measurable_of_tendsto_metrizable (f := M s)
    (fun n => (M_adapted s n).mono (past_le n) le_rfl)
    (tendsto_pi_nhds.mpr (tends s hC))

theorem tail (n : ℕ) (u : Stream) :
    |value s hC u - M s n u| ≤ (path s n u).cell.width := by
  apply le_of_tendsto (((tends s hC u).sub_const (M s n u)).abs)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact close s u hk

include hC in
theorem jump (n : ℕ) (u : Stream) :
    |M s (n+1) u - M s n u| ≤ envelope C n :=
  (close s u (Nat.le_succ _)).trans (hC _ _)

end Walk
end Anderson.Posterior
