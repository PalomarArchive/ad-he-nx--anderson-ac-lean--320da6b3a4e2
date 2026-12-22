module

public import General.ConcreteDecaySchur
public import General.ConcreteComparisonPositioned
public import General.ConcreteProgramPhysical

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The measurable data supplied to a heat trial. The reference is
selected at the old ordinary entry and restricted to the remaining
live sites. The real matrix uses the current potentials. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC S78 Sweep MeasureTheory
variable {d m : ℕ}

def heatMatrix (U : Sites d m) (E : ℝ) (V : Torus d m → ℝ) : Matrix U U ℝ :=
  (SolS78.activeSchur (Potential.grid V - (E:ℂ) • 1) U).map Complex.re

theorem heatMatrix_symm (U : Sites d m) (E : ℝ) (V : Torus d m → ℝ) :
    (heatMatrix U E V).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact congrArg Complex.re ((symm_schur ((grid_symm V).sub
    (Matrix.isSymm_one.smul (E:ℂ))) U).apply i j)

theorem coe_heatMatrix (U : Sites d m) (E : ℝ) (V : Torus d m → ℝ) :
    (heatMatrix U E V).map Complex.ofReal =
      SolS78.activeSchur (Potential.grid V - (E:ℂ) • 1) U := by
  have hh := real_schur ((grid_symm V).sub (Matrix.isSymm_one.smul (E:ℂ)))
    ((grid_hermitian V).sub (by simp [Matrix.IsHermitian])) U
  ext i j
  refine Complex.ext rfl ?_
  have hz := (hh i.val j.val).2
  simp only [S45.pad,dite_eq_left i.property,dite_eq_left j.property] at hz
  exact hz.symm

theorem heatMatrix_hops (U : Sites d m) (E : ℝ) (V : Torus d m → ℝ) :
    CT.Hops U ((heatMatrix U E V).map Complex.ofReal) := by
  rw [coe_heatMatrix]
  exact CT.schur_hops _ (grid_hop ⟨U,∅,V⟩ E) U Uᶜ (fun _ hy => Finset.mem_compl.mpr hy)

theorem measurable_heatMatrix (U : Sites d m) (E : ℝ) :
    Measurable (heatMatrix U E) := by
  have hg : Measurable fun V : Torus d m → ℝ => Potential.grid V - (E:ℂ) • 1 := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [Matrix.sub_apply, Potential.grid]
    refine Measurable.sub (Measurable.add measurable_const ?_) measurable_const
    by_cases h : i = j
    · simp only [h,ite_true]
      exact Complex.measurable_ofReal.comp (measurable_pi_apply j)
    · simp only [h,ite_false]
      exact measurable_const
  have hs := (Recenter.measurable_schur U).comp hg
  exact Measurable.of_eval_matrix _ fun _ _ => Complex.measurable_re.comp hs.eval_matrix

def heatRef (U L : Sites d m) (E t K : ℝ) (V : Torus d m → ℝ) (x : U) : ℂ :=
  Recenter.canonical E t K ⟨L,∅,V⟩ x.val

theorem measurable_heatRef (U L : Sites d m) (E : ℝ) {t K : ℝ} (ht : 0 < t) (hK : 0 < K) :
    Measurable (heatRef U L E t K) := by
  have hr := Recenter.measurable_canonical E ht hK
    (fun V : Torus d m → ℝ => ⟨L,∅,V⟩) (fun i => by by_cases h : i ∈ L <;> simp [h]) measurable_id
  exact Measurable.of_eval fun x => (measurable_pi_apply x.val).comp hr

theorem heatRef_eq {E t K cP : ℝ} {U L : Sites d m} {V : Torus d m → ℝ}
    {p : Potential (Torus d m)} {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (ht : 0 < t) (hK : 0 < K) (hlo : 1/K ≤ cP) (hL : L = p.live) (hV : V = p.V)
    (hsub : U ⊆ L) (hp : Positioned p E t s r)
    (hf : ∀ i ∈ s.active, s.g i i = r i ∧ cP ≤ (r i).im) :
    heatRef U L E t K V = fun i => r i.val := by
  subst L V
  exact funext fun i => Recenter.agrees ht hK hp
    (fun i hi => ⟨(hf i hi).1,hlo.trans (hf i hi).2⟩) i.val (hsub i.property)

theorem heatMatrix_eq {E t : ℝ} {U : Sites d m} {V : Torus d m → ℝ}
    {p : Potential (Torus d m)} {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (hU : U = p.live) (hV : V = p.V) (hp : Positioned p E t s r) :
    S6.activeInverse (heatMatrix U E V) t (fun i => r i.val) =
      S45.restrict s.g U := by
  rw [hp.active.symm] at hU
  subst U V
  rw [S6.activeInverse,S6.dampedMatrix,coe_heatMatrix,← hp.matrix,Recenter.frozen_block hp.damped]
  rfl

end Anderson.Scheduling.Schedule.Replay
