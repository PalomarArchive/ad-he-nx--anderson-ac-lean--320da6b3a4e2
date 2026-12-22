module

public import General.ConcreteContinuationInstall
public import General.ConcreteContinuationAssembly
public import General.ConcreteTraceOrdinary
public import General.ConcreteTraceEntrance
public import General.ConcreteTracePosition

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A completed ordinary pass on the actual potential. The hypotheses
on the sweep are just the scalar envelope, the order and local readouts.
The comparison estimates, the deterministic damping, and the incoming
matrix for clearing are consequences. -/
noncomputable section
namespace Anderson.Sweep
open Matrix Scales Scheduling OAI.Anderson AndersonAC AndersonAC.S45
open AndersonAC.AgentS45.NoReserve.Trace SplitSweep
open scoped Matrix.Norms.L2Operator

variable {d m : ℕ}

def OrdinaryPass (p : Potential (Torus d m)) (g E H : ℝ) (j : ℕ)
    (old : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ) (ξ : Torus d m → ℝ) : Prop :=
  let t := level g j m
  let D := split (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1)
    old.active (fun i => r i.val) ξ t (fraction g j m)
  ∃ G : TileCover (P:=↥old.active × Bool) (I:=Torus d m) d t (initial g m*t) H
      (portDist (onSites old.active)),
    G.site = (fun x => x.1.val) ∧ G.energy = S78.gradientEnergy (S78.nnGraph d m) ∧
    ∃ (σ : ℕ → Option ↥old.active) (N : ℕ), FreshOrder σ N ∧ kept σ N = ∅ ∧
      ∀ k ≤ N, FormChecked G D.ref (ports ∅) (D.chain σ k)

theorem Positioned.before {g E : ℝ} {j : ℕ} {p : Potential (Torus d m)}
    {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ} {t : ℝ}
    (h : Positioned p E t s r) (ξ : Torus d m → ℝ) :
    Potential.grid p.V - (E:ℂ) • 1 =
      Sweep.before (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1)
        s.active ξ (fraction g j m) := by
  rw [h.active]
  exact advance_before p g E j ξ

theorem positioned_after {g E C : ℝ} {j : ℕ} {p : Potential (Torus d m)}
    {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ} {t t' : ℝ}
    (h : Positioned p E t s r) (ξ : Torus d m → ℝ)
    (hi : Installed C t t' s (packed
      (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1) s.active r t') r) :
    Positioned (p.advance g j m ξ) E t'
      (packed (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1) s.active r t') r :=
  ⟨h.active,final_block _ _,hi.damped⟩

set_option maxHeartbeats 2300000 in
theorem installed_of_local (d : ℕ) {C R cP CP cL CL C₀ : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hCP : CP ≤ C) (hcp : 1/C ≤ cP)
    (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ t₀ > 0, ∀ {m j : ℕ} {g E : ℝ}
      (p : Potential (Torus d m)) (old : S78.Endpoint (Torus d m))
      (r : Torus d m → ℂ) (ξ : Torus d m → ℝ),
    0 < m → 0 < g → g ≤ 1 → startDepth g ≤ j → j ≤ m → initial g m ≤ 1 →
    let t := level g j m
    let t' := level g (j+1) m
    t < t₀ → Positioned p E t old r →
    InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ old r →
    (∀ i : old.active, |ξ i| ≤ R * logFactor t^2 * Real.sqrt t) →
    OrdinaryPass p g E H j old r ξ →
    ∃ sw, Positioned (p.advance g j m ξ) E t' sw r ∧ Installed C t t' old sw r := by
  obtain ⟨B,hB,hpass⟩ := form_of_local d hC hR
  obtain ⟨B₁,_,hshell⟩ := Physical.port_shell d
  obtain ⟨B₂,_,hfar⟩ := Physical.port_far_bound d hC
  let K := max 1 (max (max C₀ CL) (min cL (1 / (2 * (CP * CP))) / 2)⁻¹)
  have hk : 1 ≤ K := le_max_left _ _
  have hK : max C₀ CL ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK' : (min cL (1 / (2 * (CP * CP))) / 2)⁻¹ ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max B (max B₁ (max B₂ (4*(K+C^2)))),hB.trans (le_max_left _ _),?_⟩
  intro H hH
  simp only [max_le_iff] at hH
  have hh := hB.trans hH.1
  obtain ⟨u,hu,hu'⟩ := hpass H hH.1
  obtain ⟨v,hv,hv'⟩ := installed_of_records hC (show 0 < H+1 by linarith)
  refine ⟨min u (min v 1),lt_min hu (lt_min hv zero_lt_one),?_⟩
  intro m j g E p old r ξ hm hg hs hj hj' hinit t t' ht hp hb hξ hloc
  simp only [lt_min_iff] at ht
  have heq : t = S78.stageScale (factor g) j m := level_formula hj m
  have heq₀ : initial g m = S78.stageScale (factor g) (startDepth g) m :=
    (Split.start_scale _ _).symm
  have hpos : 0 < t := level_pos hg _ _
  have hcP := (one_div_pos.mpr (zero_lt_one.trans_le hC)).trans_le hcp
  have hD₀ : S78.IsDampedEndpoint old r (S78.stageScale (factor g) j m) := heq ▸ hp.damped
  have he := entry_of_initial hD₀ hp.matrix hb hCP hcp
  rw [← heq] at he
  let V := (p.advance g j m ξ).V
  let M := Potential.grid V - (E:ℂ) • 1
  let D := split M old.active (fun i => r i.val) ξ t (fraction g j m)
  have hbefore := hp.before (g:=g) (j:=j) ξ
  have hsymm : M.IsSymm := (grid_symm V).sub (Matrix.isSymm_one.smul (E:ℂ))
  have hherm : M.IsHermitian := (grid_hermitian V).sub (by simp [Matrix.IsHermitian])
  obtain ⟨hl,hh'⟩ := fraction_bounds hg hj hj'
  have h : D.Physical C :=
    he.toEntry.physical hpos ⟨hl,hh'.trans (by norm_num)⟩ hC hsymm hherm ξ
  have h₀ : D.Start := he.toEntry.start hbefore
  have hhop : CT.Hops old.active D.S := CT.schur_hops _ (grid_hopping V E)
    old.active old.activeᶜ (fun _ hy => Finset.mem_compl.mpr hy)
  have hcomp := split_comparable_initial hm (factor_range hg hs) hcP hcL hCL hC₀
    hK hK' hk hH.2.2.2 hD₀ hp.matrix hb hbefore hCP hcp
  rw [← heq,← heq₀] at hcomp
  obtain ⟨G,hsite,henergy,σ,N,hf,hd,hlocal⟩ := hloc
  have hcomp' : formComparable (qform (D.lifted.D t))
      (spatialEnergy G.site (initial g m*t) G.energy) H := by
    rw [hsite,henergy]
    exact hcomp h
  have hinj : Function.Injective (fun i => G.site (i,false)) := by
    rw [hsite]
    exact Subtype.val_injective
  have hr := hu' _ _ D (dist:=onSites old.active) G h ht.1
    (mul_pos (by unfold initial height; positivity) hpos)
    (mul_le_of_le_one_left hpos.le hinit) hh' h₀ (split_rows hbefore he.rows) hξ
    (hshell H hH.2.1 m old.active) (hfar H hH.2.2.1 h hm ht.2.2.le hhop he.metric)
    hinj hcomp' σ N hf hlocal
  have hn := Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    (Fintype.card_pos.trans_le hb.2.2.2.2.1))
  have hker : S78.constantKernel old.active (S78.endpointEnergy old r t) :=
    heq.symm ▸ hb.2.2.2.1
  have hi := hv' old r ξ hpos ht.2.1 hl hh' (fraction_scale hg hj m) hp.damped hn
    hker hp.matrix hsymm hherm hbefore he.toEntry he.rows σ N hf hd (fun k hk => (hr k hk).1)
    (hr N le_rfl).2.1 (hr N le_rfl).2.2
  exact ⟨_,positioned_after hp ξ hi,hi⟩

end Anderson.Sweep
