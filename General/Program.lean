module

public import General.ProgramData

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
noncomputable section
namespace Anderson.Scheduling.Schedule
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History Sweep

variable {P : Law} {d m : ℕ} {H g Ch : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j H) (U : Anchors d m g)

set_option maxHeartbeats 1000000
variable {W T U}

namespace Program
variable (R : Program W T U Ch)

def plan : BatchPlan W T U Ch where
  later := R.J.process g
  link := R.J.link g
  jobs := R.J.jobs W R.cells
  index := index d m
  scale := R.J.label_scale g
  states := R.states
  first := R.first
  visible := R.visible
  actions := R.actions
  ordinary := R.ordinary

def diagonal (E : ℝ) (b : S9.CertificateBounds) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (R.states m ω).pending = ∅ →
    (∀ x, ω ∉ R.J.event ((m,2),x)) →
    DiagonalControl (W.physical d m g ω) E (height g m) b (R.states m ω).live

def finalSlots (d m : ℕ) (g : ℝ) :=
  (last d m).image (fun i => count d m g + i)

theorem final_count (d m : ℕ) (g : ℝ) : ((finalSlots d m g).card : ℝ) ≤
    ((m:ℝ)+1) * (4:ℝ)^(20*d*m) := by
  apply le_trans _ (last_bound d m)
  exact Nat.cast_le.mpr Finset.card_image_le

variable (ha : ∀ j, (T j).Admissible) (hd : 1 ≤ d) (hc : 1 ≤ Ch)

def schedule := (R.plan.continuation hd hc).stages ha

theorem final_after (i : ℕ) (hi : i ∈ finalSlots d m g) :
    m/2 ≤ (R.schedule ha hd hc).process.scale i := by
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
  change m/2 ≤ (joined T (R.J.process g) (R.J.link g)).scale (count d m g + l)
  rw [joined_scale,R.J.late g hl]
  omega

theorem passed {ω : Sample d m} (h : ∀ i ∈ finalSlots d m g,
    ω ∉ (R.schedule ha hd hc).process.event i) (x : Torus d m) :
    ω ∉ R.J.event ((m,2),x) := by
  have hh : atSite m 2 x ∈ last d m := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have hu := h _ (Finset.mem_image.mpr ⟨_,hh,rfl⟩)
  change ω ∉ (joined T (R.J.process g) (R.J.link g)).event
    (count d m g + atSite m 2 x) at hu
  rw [joined_event] at hu
  change ω ∉ R.J.event (decode d m (atSite m 2 x)) at hu
  rwa [atSite,Equiv.apply_symm_apply] at hu

def finish {E : ℝ} {b : S9.CertificateBounds} (hg : 0 < g) (hm : startDepth g ≤ m)
    (h : R.diagonal E b) : Finish (R.schedule ha hd hc) E b :=
  finish_of_diagonal _ E b hg hm _ (final_count d m g) (R.final_after ha hd hc) (by
    filter_upwards [h] with ω hw
    exact fun hp hs => hw hp (R.passed ha hd hc hs))

end Program
end Anderson.Scheduling.Schedule
