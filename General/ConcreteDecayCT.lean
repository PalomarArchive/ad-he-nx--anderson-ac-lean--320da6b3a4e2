module

public import General.ConcreteDecayHops
public import General.LastInverse
public import General.SweepData
public import AndersonAC.AgentS78Geo.Damped

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Combes–Thomas decay for every one-port deletion state. Adapted from
Yao Xu, AgentS78/Construction/StagePhaseDoneCT.lean (Apache-2.0).
The unrestricted real shift ξ can cancel all active potentials. The
inactive potentials remain in the physical Schur block. -/
noncomputable section
set_option autoImplicit false
namespace Anderson.Scheduling.CT
open Sweep AndersonAC AndersonAC.S78 AndersonAC.AgentS78Geo

variable {d m : ℕ}

theorem torus_hopping {α : Type} [MeasurableSpace α] {P : Law} {p : ℝ}
    (W : Split P p) (ω : Split.Experiment α (Torus d m)) (g E : ℝ) :
    ∀ a b, a ≠ b → (W.physical d m g ω - (E:ℂ) • 1) a b =
      ((hopMatrix d m a b : ℝ) : ℂ) := by
  intro a b hab
  simp only [Split.physical, hopMatrix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_ne hab, ite_eq_right hab]
  push_cast
  rw [smul_zero, add_zero, sub_zero, neg_inj]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The active inverse is the damping of a real symmetric matrix.
The shift ξ and the complex reference r may vary over the active set. -/
theorem real_matrix {I : Type} [Fintype I] [DecidableEq I] (S : S45.CMat I)
    (hsym : S.IsSymm) (hherm : S.IsHermitian) (r : I → ℂ) (ξ : I → ℝ) (t : ℝ) :
    ∃ M : Matrix I I ℝ, M.IsSymm ∧
      (∀ a b : I, a ≠ b → (M a b : ℂ) = S a b) ∧
      S - Matrix.diagonal (stepValue r ξ t) = S6.dampedMatrix M t r := by
  have hs (a b : I) : ((S a b).re : ℂ) = S a b := by
    have hz := congrArg Complex.im (hherm.apply a b)
    simp only [Complex.star_def, Complex.conj_im] at hz
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      linarith [congrArg Complex.im (hsym.apply a b)]
  let M := S.map Complex.re - Matrix.diagonal (fun a : I => ξ a)
  refine ⟨M, ?_, ?_, ?_⟩
  · have hs' : (S.map Complex.re).IsSymm :=
      Matrix.IsSymm.ext fun a b => congrArg Complex.re (hsym.apply a b)
    exact hs'.sub (Matrix.isSymm_diagonal _)
  · intro a b hab
    simp only [M, Matrix.sub_apply, Matrix.map_apply, Matrix.diagonal_apply_ne _ hab,
      sub_zero, hs]
  · ext a b
    by_cases hab : a = b
    · subst b
      simp only [S6.dampedMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, M, Complex.ofReal_sub,
        hs, stepValue]
      ring
    · simp only [S6.dampedMatrix, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hab,
        Matrix.map_apply, Matrix.smul_apply, smul_zero, M, sub_zero, hs]

/-- A matrix on the surviving sites has the original hopping entries,
except inside the components at zero terminal distance. -/
def Hops (A : Finset (Torus d m)) (S : S45.CMat A) : Prop :=
  ∀ a b : A, S a b ≠ ((hopMatrix d m a b : ℝ) : ℂ) →
    terminalDistance (nnGraph d m) Aᶜ a b = 0

/-- Adding an arbitrary diagonal to the active Schur complement preserves Hops. -/
theorem schur_diagonal (B : Matrix (Torus d m) (Torus d m) ℂ)
    (hB : ∀ a b, a ≠ b → B a b = ((hopMatrix d m a b : ℝ) : ℂ))
    (A : Finset (Torus d m)) (f : A → ℂ) :
    Hops A (SolS78.activeSchur B A + Matrix.diagonal f) := by
  intro i j h
  by_cases hij : i = j
  · subst j; exact terminalDistance_self _ _ _
  · rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero] at h
    exact schur_hops B hB A Aᶜ (fun y hy => Finset.mem_compl.mpr hy) i j h

/-- Terminal-distance bound whenever the Schur correction stays in the
zero-cost classes. Applies also to the two-port sweep with reserve damping. -/
theorem active_decay (A : Finset (Torus d m)) (S : S45.CMat A)
    (hsym : S.IsSymm) (hherm : S.IsHermitian) (hS : Hops A S)
    (r : A → ℂ) (ξ : A → ℝ) {t c : ℝ} (hm : 0 < m)
    (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hr : ∀ i, c ≤ (r i).im) (i k : A) :
    ‖(Real.sqrt t : ℂ) * (S - Matrix.diagonal (stepValue r ξ t))⁻¹ i k‖ ≤
      (4 / (3 * c)) / Real.sqrt t * Real.exp (-(SolS6.localizationRate d c) * t *
        terminalDistance (nnGraph d m) Aᶜ i k) := by
  obtain ⟨M, hMs, hMoff, hMinv⟩ := real_matrix S hsym hherm r ξ t
  have hG : (nnGraph d m).Connected := SolS78.nnGraph_connected_proof
  let coll := terminalDistance (nnGraph d m) Aᶜ
  let J := (hopMatrix d m).submatrix (fun a : A => a.val) (fun a : A => a.val)
  let K := M - J
  have hMJK : M = J + K := by simp [K]
  have hJs : J.IsSymm := (hopMatrix_symm (d := d) (m := m)).submatrix (fun a : A => a.val)
  have hKs : K.IsSymm := hMs.sub hJs
  have hdeg : ∀ a, ((Finset.univ.filter (fun b => J a b ≠ 0)).card : ℝ) ≤ 2 * d :=
    card_filter_le_of_adj (G := nnGraph d m) d (fun u S hS => nnGraph_degree_le u S hS)
      (fun a : A => a.val) Subtype.val_injective J (fun _ _ h => hopMatrix_adj h)
  have hsymm : ∀ a b, coll a b = coll b a := fun a b => terminalDistance_symm hG _ _ _
  have htri : ∀ a b c, coll a c ≤ coll a b + coll b c := fun a b c =>
    terminalDistance_triangle hG _ _ _ _
  have hJρ : ∀ a b : A, J a b ≠ 0 → |coll a k - coll b k| ≤ 1 := by
    intro a b hab
    have h1 : coll a b ≤ 1 := terminalDistance_adj_le_one _ _ (hopMatrix_adj hab)
    rw [abs_sub_le_iff]
    constructor
    · linarith [htri a b k]
    · linarith [htri b a k, hsymm a b]
  have hKρ : ∀ a b : A, K a b ≠ 0 → coll a k = coll b k := by
    intro a b hab
    by_cases h : a = b
    · rw [h]
    have h0 : coll a b = 0 := by
      apply hS a b
      rw [← hMoff a b h]
      exact fun he => hab (sub_eq_zero.mpr (Complex.ofReal_injective he))
    apply le_antisymm
    · linarith [htri a b k]
    · linarith [htri b a k, hsymm a b]
  have hct := combes_thomas_entry d J K hJs hKs (fun a b => hopMatrix_abs_le hm _ _)
    hdeg t c ht ht1 hc r hr
    (fun l => coll l k) hJρ hKρ i k
  have hkk : coll k k = 0 := terminalDistance_self _ _ _
  rw [hkk, sub_zero, ← hMJK] at hct
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hMinv]
  have hsq : Real.sqrt t * (4 / (3 * (t * c))) = (4 / (3 * c)) / Real.sqrt t := by
    have hs := Real.sqrt_pos.mpr ht
    have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    calc Real.sqrt t * (4 / (3 * (t * c))) =
          Real.sqrt t * ((4 / (3 * c)) / (Real.sqrt t * Real.sqrt t)) := by
            rw [hss]; ring
      _ = (4 / (3 * c)) / Real.sqrt t := by field_simp
  refine (mul_le_mul_of_nonneg_left hct (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc, hsq, neg_mul, neg_mul]

/-- Terminal-distance bound with a fixed rate independent of the live set. -/
theorem live_entry_decay (D : Data (Torus d m)) (hm : 0 < m)
    (ht1 : D.t ≤ 1) {c : ℝ} (hc : 0 < c) (hr : ∀ i, c ≤ (D.r i).im)
    (hB : ∀ a b, a ≠ b → D.B a b = ((hopMatrix d m a b : ℝ) : ℂ))
    (A : Finset (Torus d m)) (i k : A) :
    ‖((D.live A).state D.r).h D.t i k‖ ≤ (4 / (3 * c)) / Real.sqrt D.t *
      Real.exp (-(SolS6.localizationRate d c) * D.t *
        terminalDistance (nnGraph d m) Aᶜ i k) := by
  have hS : Hops A (SolS78.activeSchur D.B A) :=
    schur_hops D.B hB A Aᶜ (fun y hy => Finset.mem_compl.mpr hy)
  change ‖(Real.sqrt D.t : ℂ) * ((D.live A).state D.r).g i k‖ ≤ _
  rw [D.active_inverse]
  exact active_decay A _ (symm_schur D.symmetric A) (hermitian_schur D.hermitian A) hS
    (fun a => D.r a.val) (fun a => D.ξ a.val) hm D.ht ht1 hc (fun a => hr a.val) i k

end Anderson.Scheduling.CT
