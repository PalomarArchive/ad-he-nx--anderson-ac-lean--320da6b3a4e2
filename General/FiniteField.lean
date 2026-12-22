module

public import General.Resample
public import AndersonAC.S9Fin.Principal
public import AndersonAC.S9Diag.Diag

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The exact finite matrix on the experiment space. The same exceptional
set works for all adaptively chosen terminal subsets at a fixed energy. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set OAI.Anderson AndersonAC.S9 AndersonAC.SolS9

variable {P : Law} {p : ℝ} (W : Split P p)
variable {α : Type} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]

def trueConfig (d m : ℕ) (ω : Experiment α (Torus d m)) := W.field d m ω.2

theorem config_preserves (d m : ℕ) :
    MeasurePreserving (W.trueConfig (α := α) d m) (W.random Q (Torus d m))
      (@boxTorusLaw P.boxed d m) :=
  (W.true_field d m).comp measurePreserving_snd

theorem coordinate_preserves {ι : Type} (i : ι) :
    MeasurePreserving (fun ω : Experiment α ι => W.sample (ω.2 i)) (W.random Q ι) P.μ := by
  have he : MeasurePreserving (fun z : ι → Input => z i) (W.ensemble ι) W.site :=
    ⟨measurable_pi_apply i,W.coordinate ι i⟩
  exact W.real_sample.comp (he.comp measurePreserving_snd)

theorem supported (ι : Type) [Countable ι] :
    ∀ᵐ ω ∂W.random Q ι, ∀ i, |W.sample (ω.2 i)| ≤ P.R :=
  ae_all_iff.mpr fun i => (W.coordinate_preserves Q i).quasiMeasurePreserving.ae P.support

def physical (d m : ℕ) (g : ℝ) (ω : Experiment α (Torus d m)) : Matrix (Torus d m) (Torus d m) ℂ :=
  fun x y => -(∑ j : Fin d, ((if y = x + torusBasisVector j then (1:ℂ) else 0) +
    (if y = x - torusBasisVector j then (1:ℂ) else 0))) +
    if x = y then ((g * W.sample (ω.2 x) : ℝ) : ℂ) else 0

theorem exact_matrix (d m : ℕ) (g : ℝ) :
    ∀ᵐ ω ∂W.random Q (Torus d m),
      periodicHamiltonian (g * P.R) (W.trueConfig d m ω) = W.physical d m g ω := by
  filter_upwards [W.supported Q (Torus d m)] with ω hω
  ext x y
  have he : g * P.R * (W.trueConfig d m ω x : ℝ) = g * W.sample (ω.2 x) := by
    change g * P.R * (P.pack (W.sample (ω.2 x)) : ℝ) = _
    rw [P.pack_val (hω x),Law.rescale]
    field_simp [P.Rpos.ne']
  simp [periodicHamiltonian,physical,← Complex.ofReal_mul,he]

theorem terminal_inverses (d m : ℕ) {g : ℝ} (hg : 0 < g) (E : ℝ) :
    ∀ᵐ ω ∂W.random Q (Torus d m), allPrincipalInvertible (W.physical d m g ω) E := by
  letI : SiteLaw := P.boxed
  have h := true_principal_invertible_ae_of_diagonal diagonalInvertibility_proof
    d m (g * P.R) E (mul_pos hg P.Rpos)
  filter_upwards [(W.config_preserves Q d m).quasiMeasurePreserving.ae h,
    W.exact_matrix Q d m g] with ω hω he
  rw [← he]
  exact hω

end Anderson.Split
