module

public import General.ConcreteComparisonBudget

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A successful inspection need only agree with the physical state
when the measured lag and fourth-row guard is met. Apply the assembly
bounds on successively longer prefixes to establish that guard. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC S78 Sweep

variable {d m : ℕ} {E t b cP C c P : ℝ} {sw : Endpoint (Torus d m)}
  {r : Torus d m → ℂ}

def Route.Conditional (X : Route d m) (ω : Sample d m) (E t : ℝ)
    (r : Torus d m → ℂ) (sw : Endpoint (Torus d m)) : Prop :=
  ∀ a : Fin X.lane.length,
    HeatReady t (X.state E t r sw a.castSucc) r →
      Linked ω (X.phase a.castSucc) (X.phase a.succ) t r (X.state E t r sw a.castSucc)

def Route.Prefixes (X : Route d m) (ω : Sample d m) (E t b C c P : ℝ)
    (r : Torus d m → ℂ) (sw : Endpoint (Torus d m)) : Prop :=
  ∀ n : Fin (X.lane.length+1), (∀ a : Fin X.lane.length, a.castSucc < n →
    Linked ω (X.phase a.castSucc) (X.phase a.succ) t r (X.state E t r sw a.castSucc)) →
  ∃ I : AssemblyInput d m n.val t b r, I.C = C ∧ I.c = c ∧ I.P = P ∧
    I.state 0 = sw ∧ I.state (Fin.last n.val) = X.state E t r sw n

theorem commit_wave (d : ℕ) (hd : 3 ≤ d) (hC : 1 ≤ C) (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ t₀ > 0, ∀ {m : ℕ} {E t b cP : ℝ} {sw : Endpoint (Torus d m)}
      {r : Torus d m → ℂ} (X : Route d m) (ω : Sample d m),
      0 < t → t < t₀ → 0 < cP → (∀ i, cP ≤ (r i).im) →
      Positioned X.incoming E t sw r → X.Prefixes ω E t b C c P r sw →
      X.Conditional ω E t r sw →
      ∃ (k : ℕ) (b : ℝ) (I : AssemblyInput d m k t b r),
        I.C = C ∧ I.c = c ∧ I.P = P ∧ I.state 0 = sw ∧
        Positioned X.outgoing E t (I.state (Fin.last k)) r := by
  obtain ⟨t₀,ht₀,hready⟩ := linked_of_ready d hd hC hc hP
  refine ⟨t₀,ht₀,?_⟩
  intro m E t b cP sw r X ω ht hu hcP hr hsw hpre hcond
  let link (a : Fin X.lane.length) :=
    Linked ω (X.phase a.castSucc) (X.phase a.succ) t r (X.state E t r sw a.castSucc)
  have hall := hready (b := b) (r := r) (X.state E t r sw) link hu (by
    intro n hn
    obtain ⟨I,h₁,h₂,h₃,h₄,h₅⟩ := hpre n hn
    exact ⟨I,h₁,h₂,h₃,h₄.trans X.state_first.symm,h₅⟩) hcond
  obtain ⟨I,h₁,h₂,h₃,h₄,h₅⟩ := hpre (Fin.last X.lane.length) (fun a _ => hall a)
  refine ⟨_,b,I,h₁,h₂,h₃,h₄,?_⟩
  rw [h₅]
  exact X.positioned_last hsw ht hcP hr

end Anderson.Scheduling.Schedule.Replay.Metric
