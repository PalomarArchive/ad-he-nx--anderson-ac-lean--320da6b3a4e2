module

public import General.ConcreteTraceHeat
public import General.ConcreteProgramGuard

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The measurable heat-entry guard is satisfied by every physical
prefix whose previous updates have been justified. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC S78 Sweep
variable {d m : ℕ} {E t t' K c cP CP : ℝ} {U L : Sites d m}
  {V₀ V : Torus d m → ℝ} {p p' : Potential (Torus d m)}
  {s s' : Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem HeatReady.good (h : HeatReady t' s' r) (hc : 0 < c)
    (hr : ∀ i, c ≤ (r i).im ∧ ‖r i‖ ≤ K)
    (hU : U = p'.live) (hV : V = p'.V) (hp : Positioned p' E t' s' r) :
    goodHeat c K t' heatLag (fun i : U => r i.val) (heatMatrix U E V) := by
  have he := hU.trans hp.active.symm
  have hres := h.restrict U (show U ⊆ s'.active by rw [he])
  unfold goodHeat
  rw [heatMatrix_eq hU hV hp]
  exact ⟨⟨hc,fun i => ⟨(hr i).2,(hr i).1,(Complex.im_le_norm _).trans (hr i).2⟩⟩,hres⟩

theorem HeatReady.selected (h : HeatReady t' s' r)
    (ht : 0 < t) (hK : 0 < K) (hlo : 1/K ≤ cP) (hcP : 0 < cP) (hCP : CP ≤ K)
    (hL : L = p.live) (hV₀ : V₀ = p.V) (hsub : U ⊆ L)
    (hp : Positioned p E t s r) (hf : ∀ i ∈ s.active, s.g i i = r i)
    (hr : ∀ i, cP ≤ (r i).im ∧ ‖r i‖ ≤ CP)
    (hU : U = p'.live) (hV : V = p'.V) (hp' : Positioned p' E t' s' r) :
    goodHeat cP K t' heatLag (heatRef U L E t K V₀) (heatMatrix U E V) ∧
    (∀ i : U, heatRef U L E t K V₀ i = r i) ∧
    ∀ i j : U, S6.activeInverse (heatMatrix U E V) t' (heatRef U L E t K V₀) i j =
      s'.g i.val j.val := by
  rw [heatRef_eq ht hK hlo hL hV₀ hsub hp (fun i hi => ⟨hf i hi,(hr i).1⟩)]
  refine ⟨h.good hcP (fun i => ⟨(hr i).1,(hr i).2.trans hCP⟩) hU hV hp',fun i => rfl,?_⟩
  rw [heatMatrix_eq hU hV hp']
  exact fun _ _ => rfl

end Anderson.Scheduling.Schedule.Replay
