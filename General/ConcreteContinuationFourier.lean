module

public import General.ConcreteContinuationEnergy
public import General.ConcreteTraceInitial
public import General.FormInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial site estimates needed by the two-port prestate theorem
at any scale. This includes the first post-deletion scale with the
slightly larger sharp diagonal cost. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45 OAI.Anderson

variable {I : Type} [Fintype I] [DecidableEq I]

theorem endpoint_kernel {s : S78.Endpoint I} {r : I → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hs : S78.IsDampedEndpoint s r t) (hp : ∀ i ∈ s.active, 0 ≤ (r i).im) :
    S78.constantKernel s.active (S78.endpointEnergy s r t) ↔
      constantKernel ((AgentS78.toS45 s r (Equiv.refl ↥s.active)).D t) := by
  let e := Equiv.refl ↥s.active
  obtain ⟨hsymm,hward⟩ := AgentS78.ward_of_damped s r t ht hs e
  have he (f : s.active → ℝ) :
      qform ((AgentS78.toS45 s r e).D t) f =
        S78.endpointEnergy s r t (AgentS78.extendFun e f) := by
    rw [AgentS78.endpointEnergy_eq_S45 s r _ e hsymm hward,AgentS78.extendFun_comp]
  constructor
  · intro h
    refine ⟨AgentS45.State.D_symm _ _ hsymm,fun f => ?_,fun f => ?_⟩
    · rw [he]
      exact AgentS78.wardEnergy_nonneg _ _ hp _ _
    · rw [he]
      constructor
      · intro hz
        obtain ⟨c,hc⟩ := (h _).mp hz
        exact ⟨c,fun i => (congrFun (AgentS78.extendFun_comp e f) i).symm.trans
          (hc (e i).val (e i).property)⟩
      · rintro ⟨c,hc⟩
        exact (h _).mpr ⟨c,fun i hi => by simp [AgentS78.extendFun,hi,hc]⟩
  · intro h f
    rw [AgentS78.endpointEnergy_eq_S45 s r _ e hsymm hward,h.2.2]
    exact ⟨fun ⟨c,hc⟩ => ⟨c,fun i hi => hc ⟨i,hi⟩⟩,fun ⟨c,hc⟩ =>
      ⟨c,fun i => hc _ (e i).property⟩⟩

variable {d m n₀ j : ℕ} {u cP CP cL CL C₀ C : ℝ}
variable {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem stage_volume (hd : 1 ≤ d) (hj : 1 ≤ j) (hm : j ≤ m) (hu : u ∈ Set.Ioc (1/4:ℝ) 1) :
    1 / (Fintype.card (Torus d m) : ℝ) ≤
      power (S78.stageScale u j m) (1 + S45.delta + kappa) := by
  have ht := AgentS78.stageScale_pos' hu j m
  have ht1 := AgentS78.stageScale_le_one hu hj (hj.trans hm)
  have h1 : 1 / (4:ℝ)^(j+1) ≤ S78.stageScale u j m := by
    rw [S78.stageScale,pow_succ]
    have hp : 0 < u := lt_trans (by norm_num) hu.1
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ u / (4:ℝ)^m))
    exact le_trans (by apply le_of_eq; ring) (div_le_div_of_nonneg_right hu.1.le (by positivity : 0 ≤ (4:ℝ)^j))
  have hh : 2*(j+1) ≤ 20*m*d :=
    le_trans (by omega : 2*(j+1) ≤ 20*m) (Nat.le_mul_of_pos_right _ hd)
  calc
    _ ≤ (1 / (4:ℝ)^(j+1))^2 := by
      rw [torus_card,sideLength,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,
        ← pow_mul,← pow_mul]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ (S78.stageScale u j m)^2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num [S45.delta,kappa])

theorem split_fourier {B B₀ : CMat (Torus d m)} {ξ : Torus d m → ℝ} {θ : ℝ}
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hm : j ≤ m) (hu : u ∈ Set.Ioc (1/4:ℝ) 1)
    (hC : 2 ≤ C) (hcP : 0 < cP) (hCL : CL ≤ C)
    (hs : S78.IsDampedEndpoint s r (S78.stageScale u j m))
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B₀ s.active)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r)
    (hbefore : B₀ = before B s.active ξ θ)
    (hf : ∀ y, neutral y → Data.lattice d m y ≤
      C * power (l1 y) (4/3) * power (l2sq y) (1/3)) :
    let D := split B s.active (fun i => r i.val) ξ (S78.stageScale u j m) θ
    D.Fourier C (pull s.active (Data.lattice d m)) := by
  intro D
  let t := S78.stageScale u j m
  let e := Equiv.refl ↥s.active
  have ht : 0 < t := AgentS78.stageScale_pos' hu _ _
  have he : D.base Finset.univ = AgentS78.toS45 s r e :=
    (split_start_state hbefore).trans (activeState_of_stage hs hM)
  obtain ⟨hdiag,_,_,hker,hsize,_,hsharp⟩ := hb
  obtain ⟨hsymm,hward⟩ := AgentS78.ward_of_damped s r t ht.le hs e
  refine ⟨?_,?_,fun _ _ => Data.lattice_nonneg _,?_,?_⟩
  · rw [he]
    exact (endpoint_kernel ht.le hs (fun i hi => hcP.le.trans (hdiag i hi).2.1)).mp hker
  · intro y hy
    let z := zeroLoad s.active y
    have hz : S78.neutral s.active z := by
      refine ⟨fun i hi => by simp [z,zeroLoad,hi],?_⟩
      rw [← Finset.sum_coe_sort s.active]
      simpa [z,zeroLoad,neutral] using hy
    have hw := (hsharp z hz).2.2
    have hz' (i : s.active) : z (e i).val = y i := by simp [z,e,zeroLoad]
    rw [AgentS78.inverseEnergy_eq_S45X s r t e hsymm hward,
      ← AgentS78.sum_active_equiv s.active e (fun x => z x ^ 2 / (r x).im ^ 2),
      show 0.005 * S78.delta = kappa by norm_num [S78.delta,kappa,S45.delta]] at hw
    simp only [hz'] at hw
    rw [he]
    exact hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCL ht.le) (Data.lattice_nonneg z)))
  · intro y hy
    have h := hf _ (load_neutral hy)
    rw [load_one,load_two] at h
    exact h
  · have hn := Finset.card_pos.mp (Nat.pos_of_mul_pos_left
      ((Fintype.card_pos (α := Torus d m)).trans_le hsize))
    exact ((volume_survives _ hn hsize).trans
      (mul_le_mul_of_nonneg_left (stage_volume hd hj hm hu) (by norm_num))).trans
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le _))

end Anderson.Sweep
