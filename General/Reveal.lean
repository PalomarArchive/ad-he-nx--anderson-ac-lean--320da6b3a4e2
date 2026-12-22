module

public import General.Fan

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A single, coherent reveal tree. It works at all depths and assigns
the next probabilities without consulting later random coordinates. -/
noncomputable section
namespace Anderson.Posterior
open MeasureTheory Set Pruning
open scoped ENNReal

structure Node (P : Law) (root : Cell) (n : ℕ) where
  law : Law
  j : ℕ
  cell : Cell
  desc : Desc root j cell
  enclosed : Enclosed P cell law
  var : law.variance = target n

namespace Node
variable {P : Law} {root : Cell} {a : ℝ} {n : ℕ}

def start (reg : RegularTree P root a) (hv : P.variance = 1) : Node P root 0 where
  law := P
  j := 0
  cell := root
  desc := .here
  enclosed := root_enclosed reg
  var := by simpa [target]

variable (s : Node P root n)

def draws : Fan s.law (InCell P root s.cell (s.law.variance / 4)) :=
  Classical.choice (variance_quarter s.desc s.enclosed).flatten

abbrev Choice := s.draws.ι

def prob (i : s.Choice) := s.draws.prob i

theorem prob_nonneg (i : s.Choice) : 0 ≤ s.prob i := s.draws.nonneg i

theorem prob_sum : ∑ i, s.prob i = 1 := s.draws.total

theorem successor_exists (i : s.Choice) :
    ∃ r : Node P root (n+1), r.law = s.draws.law i ∧ r.cell.region ⊆ s.cell.region := by
  obtain ⟨hv,j,J,hJ,hsub,hX⟩ := s.draws.good i
  have hvar : (s.draws.law i).variance = target (n+1) :=
    hv.trans (show s.law.variance / 4 = target (n+1) by rw [s.var, target_succ])
  exact ⟨⟨s.draws.law i,j,J,hJ,hX,hvar⟩,rfl,hsub⟩

def after (i : s.Choice) := (s.successor_exists i).choose

theorem after_law (i : s.Choice) : (s.after i).law = s.draws.law i :=
  (s.successor_exists i).choose_spec.1

theorem nested (i : s.Choice) : (s.after i).cell.region ⊆ s.cell.region :=
  (s.successor_exists i).choose_spec.2

theorem inside : ∀ᵐ x ∂s.law.μ, x ∈ s.cell.region := s.enclosed.inside

theorem after_inside (i : s.Choice) : ∀ᵐ x ∂(s.after i).law.μ, x ∈ s.cell.region :=
  (s.after i).inside.mono fun _ hx => s.nested i hx

theorem marginal : s.law.μ = ∑ i, ENNReal.ofReal (s.prob i) • (s.after i).law.μ := by
  simp_rw [after_law]
  exact s.draws.measure_eq

theorem expected (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂s.law.μ) = ∑ i, s.prob i * ∫ x, f x ∂(s.after i).law.μ := by
  simp_rw [after_law]
  exact s.draws.integrals f hf

theorem event (S : Set ℝ) :
    s.law.μ.real S = ∑ i, s.prob i * (s.after i).law.μ.real S := by
  simp_rw [after_law]
  exact s.draws.events S

theorem drift : ∑ i, s.prob i * ((s.after i).law.mean - s.law.mean) = 0 := by
  simp_rw [after_law]
  exact s.draws.centered (fun _ hx => hx.1)

theorem second : ∑ i, s.prob i * ((s.after i).law.mean - s.law.mean)^2 =
    3 * target n / 4 := by
  simp_rw [after_law]
  rw [← s.var]
  exact s.draws.increment_sq (fun _ hx => hx.1)

theorem jump (i : s.Choice) : |(s.after i).law.mean - s.law.mean| ≤ s.cell.width :=
  deviation s.inside (mean_mem (s.after_inside i))

theorem tail : ∀ᵐ x ∂s.law.μ, |x - s.law.mean| ≤ s.cell.width :=
  s.inside.mono fun _ hx => deviation s.inside ⟨hx.1.le, hx.2⟩

end Node

def envelope (C : ℝ) (n : ℕ) := C * ((n:ℝ)+1)^2 * (1/2:ℝ)^n

def UniformDiameter (P : Law) (root : Cell) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (s : Node P root n), s.cell.width ≤ envelope C n

theorem diameter {P : Law} {root : Cell} {a : ℝ} (hP : RegularTree P root a) :
    ∃ C : ℝ, 0 < C ∧ UniformDiameter P root C := by
  obtain ⟨C,hC,h⟩ := diameter_constant hP
  exact ⟨C,hC,fun n s => h n s.j s.cell s.law s.desc s.enclosed s.var⟩

theorem reveal_tree (P : Law) (hm : P.mean = 0) (hv : P.variance = 1)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ (ρ τ : Law) (root : Cell) (C : ℝ) (s : Node ρ root 0),
      P.μ = ENNReal.ofReal (1-p) • ρ.μ + ENNReal.ofReal p • τ.μ ∧
      ρ.mean = 0 ∧ τ.mean = 0 ∧ ρ.variance = 1 ∧ τ.variance = 1 ∧
      0 < C ∧ s.law = ρ ∧ UniformDiameter ρ root C := by
  obtain ⟨ρ,τ,I,a,hmix,hρ,hτ,vρ,vτ,reg⟩ := split_law P p hp hp'
  obtain ⟨C,hC,hdiam⟩ := diameter reg
  exact ⟨ρ,τ,I,C,Node.start reg (vρ.trans hv),hmix,hρ.trans hm,hτ.trans hm,
    vρ.trans hv,vτ.trans hv,hC,rfl,hdiam⟩

end Anderson.Posterior
