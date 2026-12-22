module

public import General.ConcreteComparison
public import General.ConcreteComparisonEntry
public import General.ConcreteComparisonSeed
public import General.ConcreteDecay
public import General.Prepared
public import AndersonAC.S3.Package

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Enter the first ordinary sweep with a reset diagonal. The sample
determines the active set and the partial potential, and the free reference
is determined by its scalar equation. The constants for the repair depend
on the preliminary test budget but not on the volume or energy. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson AndersonAC.S45
open scoped Matrix.Norms.L2Operator

namespace Recenter

variable {d m : ℕ} {g E A C p c F : ℝ} {r s : ℂ} {P : Law} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i C} {ω : Sample d m} {D : Data (Torus d m)}

theorem start_margins {G : CMat (Torus d m)} (hA : 1 ≤ A) (hg : 0 < g) (hc : 0 < c)
    (h : Start d m E (initial g m) c F s G)
    (hD : PhysicalData (g := g) (A := A) W E r p ω D) :
    Margins D.initialState D.t := by
  obtain ⟨_, hlow, hu, hfix, _⟩ := hD.reference
  have ha := zero_lt_one.trans_le hA
  have hr : 0 < r.im := (one_div_pos.mpr ha).trans_le hlow
  have hv : IsUnit (homogeneous d m E (initial g m) s) :=
    ⟨⟨_, G, h.inverse.1, h.inverse.2⟩, rfl⟩
  have hg' : (freeState d m g E s).g = G := Matrix.inv_eq_right_inv h.inverse.1
  have he := Comparison.fixed_unique hr (hc.trans_le h.lower) hu hv hfix
    (by rw [hg']; exact h.fixed) hg
  rw [hD.free, hD.2.2.1, he]
  constructor
  · rw [S45.State.K, S45.State.h, hg', ← Matrix.l2_opNorm_toEuclideanCLM]
    exact h.kernel
  · intro i
    rw [S45.State.fourthRow, S45.State.h, hg']
    exact h.fourth i

theorem grid_identity (hm : startDepth g ≤ m)
    (hD : PhysicalData (g := g) (A := A) W E r p ω D) :
    Potential.grid (firstState T ω).V - (E : ℂ) • 1 =
      matrix D.B (fun i => (D.ξ i : ℂ)) (firstState T ω).live := by
  have ht := first_tracks T ω W hm
  obtain ⟨h₁, _, _, h₂, _⟩ := hD
  rw [matrix, h₁, h₂]
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ (firstState T ω).live
    · have hz : (firstState T ω).V i = 0 := ite_eq_left hi
      simp [Potential.grid, physical, hz, hi]
      ring
    · have hz := ht.terminal i hi
      simp [Potential.grid, physical, hz, hi]
  · simp [Potential.grid, physical, hij]

theorem output_reentry {J B : ℝ} (hA : 1 ≤ A) (hJ : A ≤ J) (hB : 0 < B)
    (hm : startDepth g ≤ m) (hD : PhysicalData (g := g) (A := A) W E r p ω D)
    (ho : Output A T ω D) (hmarg : Margins D.initialState D.t)
    (hP : rowNorm (((D.live (firstState T ω).live).state D.r).P D.t) ≤ 4 * J * logFactor D.t)
    (ht : Small J B D.t)
    (hc : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (M : CMat I) (s : S45.State I), Eligible M s J D.t → ∃ ζ, Corrected M s ζ J B D.t) :
    Reentry E (initial g m) (2 * J) (firstState T ω) := by
  let L := (firstState T ω).live
  let X := matrix D.B (fun i => (D.ξ i : ℂ)) L
  let u : S45.State L := (D.live L).state D.r
  have hd := hD.2.2.2.2.2
  have hf : FreshOrder (actual T ω) (visitCount d m g) :=
    logOrder_fresh ω (numerics T ω) hm
  have hs : Eligible (SolS78.activeSchur X L) u J D.t :=
    eligible hA hJ ht hf hd.ready (ho.records _ le_rfl) hmarg hd.broad
      ho.estimate.1 ho.estimate.2.1 hP
  have hn : L.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    ((Fintype.card_pos (α := Torus d m)).trans_le ho.active))
  let : Nonempty L := hn.to_subtype
  obtain ⟨ζ, hζ⟩ := hc L _ u hs
  unfold Reentry
  rw [grid_identity hm hD, ← hD.2.2.1]
  exact ⟨u.r + ζ, entry_after (X := X) (L := L) hζ hB ht hs⟩

end Recenter

set_option maxHeartbeats 1500000 in
/-- All samples passing the preliminary estimates admit an entry on their
physical Schur block. The test family need not be resampled or changed. -/
theorem reentry_of_initialization {d : ℕ} {e₂ : ℝ} (hd : 3 ≤ d)
    (hI : Blueprint.InitializationInput e₂) {A : ℝ} (hA : 1 ≤ A) (C : ℝ) :
    ∃ K ≥ A, ∃ δ > 0, ∀ {g : ℝ} {m : ℕ}, 0 < g → g < δ → 4 * startDepth g ≤ m →
    ∀ E ∈ energyWindow d e₂, ∀ {P : Law} (W : Split P (rarity d))
      (r : ℂ) (p : ℝ) (T : ∀ i : Block d m g, PreScore i C)
      (ω : Sample d m) (D : Data (Torus d m)),
    PhysicalData (g := g) (A := A) W E r p ω D → Output A T ω D →
    Reentry E (initial g m) K (firstState T ω) := by
  obtain ⟨cut, c, F, hc, _, hstart⟩ := Split.initialization hI hd
  obtain ⟨u, hu, hfar⟩ := physical_entries d hA
  obtain ⟨v, _, hrow⟩ := rows_of_far d hA
  obtain ⟨k, _, x, hx, hr⟩ := hrow (max u v) (le_max_right _ _)
  let J := max A (max C k)
  have hJ : A ≤ J := le_max_left _ _
  have hJ' := hA.trans hJ
  have hC : C ≤ 4 * J :=
    (show C ≤ J from le_max_of_le_right (le_max_left _ _)).trans (by linarith)
  have hk : k ≤ 4 * J :=
    (show k ≤ J from le_max_of_le_right (le_max_right _ _)).trans (by linarith)
  obtain ⟨B, y, hB, hy, hreset⟩ := Recenter.correction hJ'
  let a := (4 : ℝ)⁻¹ ^ (max cut 2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨2 * J, by linarith, min a (min 1 (min x y / 2)), by positivity, ?_⟩
  intro g m hg hsmall hm E hE P W r p T ω D hD ho
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  have hs := (lt_min_iff.mp h₂).1.le
  obtain ⟨hn, hn'⟩ := max_le_iff.mp (depth_growth (max cut 2) hg h₁.le)
  have ht : D.t < min x y := by
    rw [hD.2.2.1]
    exact initial_short (lt_min hx hy) hg h₂ (by omega)
  obtain ⟨htx, hty⟩ := lt_min_iff.mp ht
  obtain ⟨s, G, hG⟩ := hstart g hg hs hn m hm E hE
  have hmargin := Recenter.start_margins hA hg hc hG hD
  let T' : ∀ i : Block d m g, PreScore i (4 * J) := fun i => (T i).enlarge hC
  have hf := hfar (max u v) (le_max_left _ _) (by omega) hg hs hn' hm W T' E r p ω D hD
  have hP := hr (by omega) hg hs hn' hm hk T' ω D htx hD.2.2.2.2.2 hf
    (visitCount d m g) le_rfl ho.records
  obtain ⟨ht', hc'⟩ := hreset D.t D.ht hty
  exact Recenter.output_reentry hA hJ hB (by omega) hD ho hmargin hP ht' hc'

theorem reentry_of_resolvent
    (hB : S3.BottomResolventStatement) (hLD : S3.LargeSymbolDecayWStatement)
    {d : ℕ} {e₂ : ℝ} (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    {A : ℝ} (hA : 1 ≤ A) (C : ℝ) :
    ∃ K ≥ A, ∃ δ > 0, ∀ {g : ℝ} {m : ℕ}, 0 < g → g < δ → 4 * startDepth g ≤ m →
    ∀ E ∈ energyWindow d e₂, ∀ {P : Law} (W : Split P (rarity d))
      (r : ℂ) (p : ℝ) (T : ∀ i : Block d m g, PreScore i C)
      (ω : Sample d m) (D : Data (Torus d m)),
    PhysicalData (g := g) (A := A) W E r p ω D → Output A T ω D →
    Reentry E (initial g m) K (firstState T ω) :=
  reentry_of_initialization hd (S3.initializationInput_of_BR_decay hB hLD he) hA C

end Anderson.Scheduling

