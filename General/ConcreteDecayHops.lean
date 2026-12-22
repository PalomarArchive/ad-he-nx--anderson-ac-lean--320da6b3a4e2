module

public import AndersonAC.AgentS78Geo.TerminalMetric
public import AndersonAC.S78Moment.Geometry
public import AndersonAC.S78.PhysicalCertificate

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal Schur correction is supported at zero collapsed distance.
Adapted from Yao Xu, AgentS78Geo/{PhysicalBridge,Initial,TrialSchur}.lean
(Apache-2.0). Here the matrix can have arbitrary diagonal and the live
set is an independent parameter. No run record or distribution is used. -/
noncomputable section
set_option autoImplicit false
namespace Anderson.Scheduling.CT
open AndersonAC AndersonAC.S78 AndersonAC.AgentS78Geo
open scoped Matrix
variable {d m : ℕ}

/-- The hopping (off-diagonal) part of the lattice Hamiltonian. -/
def hopMatrix (d m : ℕ) : Matrix (Torus d m) (Torus d m) ℝ := fun a b =>
  if a = b then 0 else
    -∑ j : Fin d, ((if b = a + OAI.Anderson.torusBasisVector j then (1 : ℝ) else 0) +
      (if b = a - OAI.Anderson.torusBasisVector j then (1 : ℝ) else 0))

theorem basis_coord {i j : Fin d} :
    (OAI.Anderson.torusBasisVector j : Torus d m) i = if i = j then 1 else 0 := by
  simp [OAI.Anderson.torusBasisVector, Pi.single_apply]

theorem two_ne_zero_zmod (hm : 0 < m) : (2 : ZMod (OAI.Anderson.sideLength m)) ≠ 0 := by
  have hN : 2 < OAI.Anderson.sideLength m := AndersonAC.SolS78.sideLength_gt_two hm
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_zero, show (2 : ZMod (OAI.Anderson.sideLength m)) =
    ((2 : ℕ) : ZMod (OAI.Anderson.sideLength m)) by norm_num, ZMod.val_natCast_of_lt hN] at this
  omega

theorem one_ne_zero_zmod (hm : 0 < m) : (1 : ZMod (OAI.Anderson.sideLength m)) ≠ 0 := by
  have hN : 2 < OAI.Anderson.sideLength m := AndersonAC.SolS78.sideLength_gt_two hm
  have : Fact (1 < OAI.Anderson.sideLength m) := ⟨by omega⟩
  exact one_ne_zero

/-- At most one lattice direction joins two sites. -/
theorem hop_unique (hm : 0 < m) {a b : Torus d m} {j k : Fin d} {s₁ s₂ : Bool}
    (h₁ : b = if s₁ then a + OAI.Anderson.torusBasisVector j else a - OAI.Anderson.torusBasisVector j)
    (h₂ : b = if s₂ then a + OAI.Anderson.torusBasisVector k else a - OAI.Anderson.torusBasisVector k) :
    j = k ∧ s₁ = s₂ := by
  have h1 := one_ne_zero_zmod (m := m) hm
  have h2 := two_ne_zero_zmod (m := m) hm
  have hc := fun i => congrFun (h₁.symm.trans h₂) i
  have hj := hc j
  by_cases hjk : j = k
  · subst hjk
    refine ⟨rfl, ?_⟩
    cases s₁ <;> cases s₂ <;> simp_all [basis_coord]
    · apply h2; linear_combination -hj
    · apply h2; linear_combination hj
  · exfalso
    cases s₁ <;> cases s₂ <;> simp [basis_coord, hjk] at hj <;> exact h1 hj

theorem hopMatrix_abs_le (hm : 0 < m) (a b : Torus d m) : |hopMatrix d m a b| ≤ 1 := by
  unfold hopMatrix
  split_ifs with hab
  · simp
  · by_cases hex : ∃ j₀, b = a + OAI.Anderson.torusBasisVector j₀ ∨
        b = a - OAI.Anderson.torusBasisVector j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Bool, b = if s₀ then a + OAI.Anderson.torusBasisVector j₀
          else a - OAI.Anderson.torusBasisVector j₀ := by
        rcases hj₀ with h | h
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by simpa using h⟩
      rw [Finset.sum_eq_single j₀]
      · rw [abs_neg]
        cases s₀
        · have hne : b ≠ a + OAI.Anderson.torusBasisVector j₀ := by
            intro h
            have := hop_unique hm (s₁ := false) (s₂ := true) hs₀ (by simpa using h)
            simp at this
          simp at hs₀
          subst hs₀
          simp [hne]
        · have hne : b ≠ a - OAI.Anderson.torusBasisVector j₀ := by
            intro h
            have := hop_unique hm (s₁ := true) (s₂ := false) hs₀ (by simpa using h)
            simp at this
          simp at hs₀
          subst hs₀
          simp [hne]
      · intro k _ hk
        have h1 : b ≠ a + OAI.Anderson.torusBasisVector k := by
          intro h
          exact hk (hop_unique hm (s₂ := true) hs₀ (by simpa using h)).1.symm
        have h2 : b ≠ a - OAI.Anderson.torusBasisVector k := by
          intro h
          exact hk (hop_unique hm (s₂ := false) hs₀ (by simpa using h)).1.symm
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · push Not at hex
      have : ∀ j : Fin d, ((if b = a + OAI.Anderson.torusBasisVector j then (1 : ℝ) else 0) +
          (if b = a - OAI.Anderson.torusBasisVector j then (1 : ℝ) else 0)) = 0 := by
        intro j; simp [(hex j).1, (hex j).2]
      simp [this]

theorem hopMatrix_adj {a b : Torus d m} (h : hopMatrix d m a b ≠ 0) : (nnGraph d m).Adj a b := by
  unfold hopMatrix at h
  split_ifs at h with hab
  · exact absurd rfl h
  · by_contra hadj
    apply h
    have hz : ∀ j : Fin d, ((if b = a + OAI.Anderson.torusBasisVector j then (1 : ℝ) else 0) +
        (if b = a - OAI.Anderson.torusBasisVector j then (1 : ℝ) else 0)) = 0 := by
      intro j
      have h1 : b ≠ a + OAI.Anderson.torusBasisVector j := fun hb =>
        hadj ((AndersonAC.SolS78.nnGraph_adj_iff_proof a b).mpr ⟨hab, j, Or.inl hb⟩)
      have h2 : b ≠ a - OAI.Anderson.torusBasisVector j := fun hb =>
        hadj ((AndersonAC.SolS78.nnGraph_adj_iff_proof a b).mpr ⟨hab, j, Or.inr (Or.inl hb)⟩)
      simp [h1, h2]
    simp [hz]

theorem hopMatrix_symm : (hopMatrix d m).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  unfold hopMatrix
  by_cases hab : a = b
  · subst hab; rfl
  · rw [ite_eq_right (Ne.symm hab), ite_eq_right hab]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : (a = b + OAI.Anderson.torusBasisVector j) ↔
        (b = a - OAI.Anderson.torusBasisVector j) := by
      constructor <;> intro h <;> rw [h] <;> abel
    have e2 : (a = b - OAI.Anderson.torusBasisVector j) ↔
        (b = a + OAI.Anderson.torusBasisVector j) := by
      constructor <;> intro h <;> rw [h] <;> abel
    simp only [e1, e2]
    ring

/-- Inverse of a matrix whose entries join only `R`-related indices, for an equivalence-like
class predicate: entries of the inverse join only related indices. -/
theorem inv_supported_on_class {κ : Type} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℂ)
    (R : κ → κ → Prop) (hrefl : ∀ s, R s s)
    (hD : ∀ s u v, D u v ≠ 0 → (R s u ↔ R s v)) (s s' : κ) (h : D⁻¹ s s' ≠ 0) : R s s' := by
  classical
  let P : Matrix κ κ ℂ := Matrix.diagonal (fun v => if R s v then 1 else 0)
  have hPD : P * D = D * P := by
    ext u v
    simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases huv : D u v = 0
    · simp [huv]
    · have := hD s u v huv
      by_cases hu : R s u
      · simp [hu, this.mp hu]
      · have hv : ¬R s v := fun hv => hu (this.mpr hv)
        simp [hu, hv]
  have hPDinv : P * D⁻¹ = D⁻¹ * P := by
    by_cases hunit : IsUnit D.det
    · calc P * D⁻¹ = D⁻¹ * D * P * D⁻¹ := by rw [Matrix.nonsing_inv_mul D hunit, Matrix.one_mul]
        _ = D⁻¹ * (P * D) * D⁻¹ := by rw [hPD]; simp only [Matrix.mul_assoc]
        _ = D⁻¹ * P := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv D hunit, Matrix.mul_one]
    · rw [Matrix.nonsing_inv_apply_not_isUnit D hunit]; simp
  have he := congrFun (congrFun hPDinv s) s'
  simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal, ite_eq_left (hrefl s), one_mul] at he
  by_contra hR
  rw [ite_eq_right hR, mul_zero] at he
  exact h he

theorem nnGraph_degree_le {d m : ℕ} (u : Torus d m) (S : Finset (Torus d m))
    (hS : ∀ v ∈ S, (nnGraph d m).Adj u v) : S.card ≤ 2 * d := by
  classical
  let f : Fin d × Bool → Torus d m := fun p =>
    if p.2 then u + OAI.Anderson.torusBasisVector p.1 else u - OAI.Anderson.torusBasisVector p.1
  have hsub : S ⊆ Finset.univ.image f := by
    intro v hv
    rcases (AndersonAC.SolS78.nnGraph_adj_iff_proof u v).mp (hS v hv) with ⟨_, i, h | h | h | h⟩
    · exact Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, by simp [f, h]⟩
    · exact Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, by simp [f, h]⟩
    · refine Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, ?_⟩
      simp only [f, Bool.false_eq_true, ↓reduceIte]; rw [h]; abel
    · refine Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, ?_⟩
      simp only [f, ↓reduceIte]; rw [h]; abel
  calc _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_image_le
    _ = 2 * d := by simp [Finset.card_univ, Fintype.card_prod, mul_comm]

variable {V : Type} [DecidableEq V]

theorem card_filter_le_of_adj {G : SimpleGraph V} (d : ℕ)
    (hdegG : ∀ u (S : Finset V), (∀ v ∈ S, G.Adj u v) → S.card ≤ 2 * d)
    {R : Type} [Fintype R] (f : R → V) (hf : Function.Injective f) (P : Matrix R R ℝ)
    (hP : ∀ a b, P a b ≠ 0 → G.Adj (f a) (f b)) (a : R) :
    ((Finset.univ.filter (fun b => P a b ≠ 0)).card : ℝ) ≤ 2 * d := by
  have h1 : ((Finset.univ.filter (fun b => P a b ≠ 0)).image f).card ≤ 2 * d := by
    apply hdegG (f a)
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact hP a b (Finset.mem_filter.mp hb).2
  rw [Finset.card_image_of_injective _ hf] at h1
  exact_mod_cast h1

/-- Terminal elimination creates only edges of zero collapsed length. -/
theorem schur_hops (B : Matrix (Torus d m) (Torus d m) ℂ)
    (hB : ∀ a b, a ≠ b → B a b = ((hopMatrix d m a b : ℝ) : ℂ))
    (A Tset : Finset (Torus d m)) (hT : ∀ y, y ∉ A → y ∈ Tset)
    (i j : A) (hne : SolS78.activeSchur B A i j ≠ ((hopMatrix d m i j : ℝ) : ℂ)) :
    terminalDistance (nnGraph d m) Tset i j = 0 := by
  classical
  have hG : (nnGraph d m).Connected := AndersonAC.SolS78.nnGraph_connected_proof
  have hHadj : ∀ u v, u ≠ v → B u v ≠ 0 → (nnGraph d m).Adj u v := by
    intro u v huv h
    apply hopMatrix_adj
    rw [hB _ _ huv] at h
    exact fun h0 => h (by rw [h0]; simp)
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  by_cases hab : a = b
  · subst b; exact terminalDistance_self _ _ _
  · simp only [SolS78.activeSchur, Matrix.sub_apply, Matrix.submatrix_apply] at hne
    rw [hB a b hab] at hne
    -- the Schur correction is nonzero
    set D := B.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : {i // i ∉ A} => i.val)
    have hcorr : (B.submatrix (fun i : A => i.val) (fun i : {i // i ∉ A} => i.val) * D⁻¹ *
        B.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : A => i.val)) ⟨a, ha⟩ ⟨b, hb⟩ ≠ 0 := by
      intro h0
      apply hne
      rw [h0, sub_zero]
    rw [Matrix.mul_apply] at hcorr
    obtain ⟨s', _, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcorr
    have hW : B s'.val b ≠ 0 := right_ne_zero_of_mul hs'
    have hVD := left_ne_zero_of_mul hs'
    rw [Matrix.mul_apply] at hVD
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hVD
    have hV : B a s.val ≠ 0 := left_ne_zero_of_mul hs
    have hDinv : D⁻¹ s s' ≠ 0 := right_ne_zero_of_mul hs
    have hsT : s.val ∈ Tset := hT _ s.2
    have hs'T : s'.val ∈ Tset := hT _ s'.2
    have has : a ≠ s.val := fun h => s.2 (h ▸ ha)
    have hs'b : s'.val ≠ b := fun h => s'.2 (h ▸ hb)
    have d1 : terminalDistance (nnGraph d m) Tset a s.val = 0 :=
      terminalDistance_adj_terminal _ _ (hHadj _ _ has hV) (Or.inr hsT)
    have d3 : terminalDistance (nnGraph d m) Tset s'.val b = 0 :=
      terminalDistance_adj_terminal _ _ (hHadj _ _ hs'b hW) (Or.inl hs'T)
    -- the terminal inverse joins only sites at zero collapsed distance
    have d2 : terminalDistance (nnGraph d m) Tset s.val s'.val = 0 := by
      refine inv_supported_on_class D
        (fun u v => terminalDistance (nnGraph d m) Tset u.val v.val = 0)
        (fun u => terminalDistance_self _ _ _) ?_ s s' hDinv
      intro w u v huv
      have huv0 : terminalDistance (nnGraph d m) Tset u.val v.val = 0 := by
        by_cases h : u = v
        · subst h; exact terminalDistance_self _ _ _
        · have hne' : u.val ≠ v.val := fun h' => h (Subtype.ext h')
          exact terminalDistance_adj_terminal _ _ (hHadj _ _ hne' huv) (Or.inl (hT _ u.2))
      have hvu0 : terminalDistance (nnGraph d m) Tset v.val u.val = 0 := by
        rw [terminalDistance_symm hG]; exact huv0
      have hnn := terminalDistance_nonneg (nnGraph d m) Tset
      constructor
      · intro h
        have := terminalDistance_triangle hG Tset w.val u.val v.val
        linarith [hnn w.val v.val]
      · intro h
        have := terminalDistance_triangle hG Tset w.val v.val u.val
        linarith [hnn w.val u.val]
    have hnn := terminalDistance_nonneg (nnGraph d m) Tset a b
    have t1 := terminalDistance_triangle hG Tset a s.val b
    have t2 := terminalDistance_triangle hG Tset s.val s'.val b
    linarith

end Anderson.Scheduling.CT
