module

public import General.ConcreteContinuationRead
public import General.ConcreteContinuationExtensions
public import General.ConcreteContinuationInverse

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! No independent hypothesis on the validity of a read guard is needed.
A prefix with valid local records is readable at the next pivot, including
the two fourth-row channels with different column sets. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.Monitor
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {d : ℕ} {t b H J : ℝ} {dist : I → I → ℝ}

def Readable (D : SplitSweep I) (G : TileCover (P:=I × Bool) (I:=V) d t b H (portDist dist))
    (Λ : Form I) (J : ℝ) (U : Finset I) : Prop :=
  ∀ (i : Fin G.count) {w : ℕ} {kind : MonitorKind}
    (a : Instrument (I × Bool) (G.dim i) w kind) (R : Finset (I × Bool)),
    let L := ports U
    let A := spatialEnergy (fun x : L => G.site x.val) b G.energy
    (a.screenCols (G.coords i).B L R A).test D.t J
      (pull L (D.siteForm Λ)) (pull L (D.portDual Λ)) (D.current U)

theorem readable_of_bounds {C : ℝ} {D : SplitSweep I} {Λ : Form I}
    {U : Finset I} (G : TileCover (P:=I × Bool) (I:=V) d t b H (portDist dist))
    (hH : 0 < H) (hJ : 2*H ≤ J) (hJ' : H^2 * (2*(2*C)^2) ≤ J)
    (h : D.Physical C) (h₀ : D.Start) (he : D.Fourier C Λ)
    (hb : 0 < b) (hG : ∀ v, 0 ≤ G.energy v)
    (hc : formComparable (qform (D.lifted.D D.t)) (spatialEnergy G.site b G.energy) H)
    (hε : power D.t (S45.delta / 10) ≤ 1/2) (ha : power D.t kappa ≤ 1/2)
    (hm : Comparison (D.lifted.D D.t) (ports U) ((D.current U).D D.t)
      (power D.t (S45.delta / 10)))
    (hs : Prestate D.t J (pull (ports U) (D.siteForm Λ)) (pull (ports U) (D.portDual Λ))
      (D.current U))
    (hr : rowNorm ((D.current U).P D.t) ≤ J * logFactor D.t) :
    D.Readable G Λ J U := by
  intro i w kind a R L A
  refine ⟨hs,hr,?_,?_,h.coords_load h₀ he ha G hb hG hH hJ' hc i L⟩
  · intro x
    have hu := extend_spatial G.site (h.lifted_constant h₀ he.kernel) hm
      ⟨Real.rpow_nonneg h.ht.le _,hε⟩ hb hH hG hc x
    have hz := nonneg_of_mul_nonneg_right ((hm.1.2.1 x).trans hu) (by positivity : 0 < 2*H)
    exact hu.trans (mul_le_mul_of_nonneg_right hJ hz)
  · intro y
    exact (extend_coords G hb hG i L y).trans
      (mul_le_mul_of_nonneg_right (by linarith : H ≤ J)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))

set_option maxHeartbeats 1500000 in
theorem screen_of_local (d : ℕ) {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ K ≥ (1:ℝ), ∀ J ≥ K, ∃ t₀ > 0,
    ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [Nonempty I]
      (D : SplitSweep I) {b : ℝ} {dist : I → I → ℝ}
      (G : TileCover (P:=I × Bool) (I:=V) d D.t b H (portDist dist)) (Λ : Form I),
    D.Physical C → D.t < t₀ → 0 < b → b ≤ D.t → D.θ ≤ 5/8 → D.Start → D.Fourier C Λ →
    (∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t) →
    (∀ i, |D.ξ i| ≤ R * logFactor D.t ^ 2 * Real.sqrt D.t) →
    ShellBounds d H (portDist dist) → D.Far dist H →
    Function.Injective (fun i => G.site (i,false)) →
    formComparable (qform (D.lifted.D D.t)) (spatialEnergy G.site b G.energy) H →
    (∀ v, 0 ≤ G.energy v) →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, FormChecked G D.ref (ports ∅) (D.chain σ k)) →
    D.Readable G Λ J (kept σ N) := by
  obtain ⟨B,hB,hform⟩ := form_of_local d hC hR
  obtain ⟨A,_,hfull⟩ := local_to_global d hC hR
  refine ⟨max B (max A (max (2*C) (10*(2*C)^3))), hB.trans (le_max_left _ _),?_⟩
  intro H hH
  simp only [max_le_iff] at hH
  have hh := zero_lt_one.trans_le (hB.trans hH.1)
  obtain ⟨L,_,u,hu,hinv⟩ := inverse_rows d hC hH.2.2.1 hH.2.2.2
  obtain ⟨v,hv,hpre⟩ := prefix_prestate hC
  obtain ⟨w,hw,hcomp⟩ := prefix_comparison hC
  obtain ⟨z,hz,hpow⟩ := Data.power_caps
  obtain ⟨t,ht,htform⟩ := hform H hH.1
  obtain ⟨_,_,a,ha,htfull⟩ := hfull H hH.2.1
  refine ⟨max (4*C) (max L (max (2*H) (H^2 * (2*(2*C)^2)))),
    le_trans (by linarith : 1 ≤ 4*C) (le_max_left _ _),?_⟩
  intro J hJ
  simp only [max_le_iff] at hJ
  refine ⟨min (min u v) (min (min w z) (min t a)),
    lt_min (lt_min hu hv) (lt_min (lt_min hw hz) (lt_min ht ha)),?_⟩
  intro I V _ _ _ _ _ D b dist G Λ h hs hb hb' hθ h₀ he hr hξ hshell hfar hinj hc hG σ N hf hloc
  simp only [lt_min_iff] at hs
  have hL := (htform I V D G h hs.2.2.1 hb hb' hθ h₀ hr hξ hshell hfar hinj hc σ N hf
    hloc N le_rfl).2.2
  have hbu (k : ℕ) (hk : k ≤ N) := (htfull I D dist h hs.2.2.2 h₀ hr hξ hshell hfar σ N hf
    (fun j hj => (hloc j hj).checked.1) k hk).1
  obtain ⟨hstable,hm⟩ := hcomp I D h hs.2.1.1 h₀ he.kernel σ N hf (fun i hi => (hbu i hi).1) hL
  have hp := hpre I D Λ J hJ.1 h hs.1.2 h₀ he hr σ N hf hbu hL
  have hv := (hpow D.t h.ht hs.2.1.2).2.1.trans (by norm_num : (1:ℝ)/6 ≤ 1/2)
  have hl : 0 ≤ logFactor D.t := add_nonneg zero_le_one
    (Real.log_nonneg ((one_le_div h.ht).mpr hstable.1.scale.2.le))
  exact readable_of_bounds G hh hJ.2.2.1 hJ.2.2.2 h h₀ he hb hG hc hv (hpow D.t h.ht hs.2.1.2).2.2 hm hp
    ((hinv I D dist h hs.1.1 hshell hfar _ hstable).trans (mul_le_mul_of_nonneg_right hJ.2.1 hl))

end Anderson.Sweep.SplitSweep
