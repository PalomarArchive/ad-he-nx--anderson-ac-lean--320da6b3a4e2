module

public import General.ConcreteDecayCT
public import General.TerminalDecay
public import General.FreeComparison

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Spatial decay on each committed prefix. The active set comes from
the realised schedule. Its terminal set passes the geometric tag test
for every choice of the numerical acceptance flags. The rate and prefactor
are obtained with one constant chosen before the energy and volume. -/
noncomputable section
set_option autoImplicit false
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson AndersonAC.S45
open scoped Classical

private theorem raise_rate {a t K H r : ℝ} (ha : 0 < a) (ht : 0 < t) (hk : K ≤ H)
    (hH : 0 < H) (hrate : 2 / a ≤ H) (hr : 0 ≤ r) :
    K / Real.sqrt t * Real.exp (-a * t * r) ≤ H / Real.sqrt t *
      Real.exp (-2 * t * r / H) := by
  have h : 2 ≤ H * a := (div_le_iff₀ ha).mp hrate
  have hr' := mul_le_mul_of_nonneg_right h (mul_nonneg ht.le hr)
  apply mul_le_mul (div_le_div_of_nonneg_right hk (Real.sqrt_nonneg _)) _
    (Real.exp_nonneg _) (by positivity)
  exact Real.exp_le_exp.mpr ((le_div_iff₀ hH).mpr (by linarith))

/-- Uniform deterministic pointwise estimates. The value of the random
onsite potential does not enter the constants, even on terminal sites. -/
theorem physical_entries (d : ℕ) {A : ℝ} (ha : 1 ≤ A) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ {g C : ℝ} {m : ℕ},
      1 ≤ d → 0 < g → g ≤ 1 → 2 ≤ startDepth g → 4 * startDepth g ≤ m →
      ∀ {P : Law} (W : Split P (rarity d)) (T : ∀ a : Block d m g, PreScore a C)
        (E : ℝ) (r : ℂ) (p : ℝ) (ω : Sample d m) (D : Data (Torus d m)),
        PhysicalData (g := g) (A := A) W E r p ω D →
        FarEntries H T ω D := by
  have hA : 0 < A := zero_lt_one.trans_le ha
  let c := 1 / A
  have hc : 0 < c := by unfold c; positivity
  let a := SolS6.localizationRate d c
  have hrate : 0 < a := (SolS6.localization_rate_bound d c hc).1
  let K := 4 / (3 * c)
  refine ⟨max 8 (max (2 / a) K),
    (by norm_num : (1:ℝ) ≤ 8).trans (le_max_left _ _), ?_⟩
  intro H hH g C m hd hg hs hn hm P W T E r p ω D hD
  obtain ⟨h8,hrate',hKH⟩ := (show 8 ≤ H ∧ 2/a ≤ H ∧ K ≤ H by
    simpa only [max_le_iff] using hH)
  have hH' : 0 < H := by linarith
  obtain ⟨hB,_,ht,_,_,hinit⟩ := hD
  have ht1 : D.t ≤ 1 := by rw [ht]; exact initial_small hg hs (by omega) (by omega)
  have hhop : ∀ i j, i ≠ j → D.B i j = ((CT.hopMatrix d m i j : ℝ) : ℂ) := by
    rw [hB]
    exact CT.torus_hopping W ω g E
  have hct := CT.live_entry_decay D (by omega) ht1 hc
    (fun i => (hinit.broad i).2) hhop
  have hterm : TerminalDecay T ω D H := by
    intro n _ _ L i j
    exact (hct L i j).trans (raise_rate hrate D.ht hKH hH' hrate'
      (AgentS78Geo.terminalDistance_nonneg _ _ _ _))
  exact far_of_terminal T ω D hd hg hs hn hm h8 ht hterm

end Anderson.Scheduling
