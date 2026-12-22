module

public import General.PortSample

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional moment and uniform-slot witnesses for all three later
operations on the split field. The first ordinary pass may mix physical
sites and pending signs. A retry may be entirely auxiliary. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set Seeds AndersonAC.S45

variable {P : Law} {p : ℝ} (W : Split P p)

inductive Read (g : ℝ) (m : ℕ) : ℕ → ℝ → (Stream → ℝ) → Prop where
  | ordinary (j : ℕ) : Read g m j (level g j m) (W.reveal.ordinary g (height g m) (j-startDepth g))
  | clearing (j : ℕ) (hj : 2*j ≤ m) :
      Read g m j (residual g (j-startDepth g)) (W.reveal.clearing g (j-startDepth g))
  | last : Read g m m (2*height g m) (W.last g (m-startDepth g))

variable {W} {g v : ℝ} {m j : ℕ} {F : Stream → ℝ}
variable {I ι : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype ι] [DecidableEq ι]

theorem Read.measurable (h : Read W g m j v F) : Measurable F := by
  cases h with
  | ordinary j =>
    exact measurable_const.mul (W.reveal.step_input _).measurable
  | clearing j _ => exact (W.reveal.clearing_input _ _).measurable
  | last => exact (W.last_input _ _).measurable

theorem Read.exposure (h : Read W g m j v F) {A : Set (Trial capacity ι)} (i : ι)
    (hA : Before i (j-startDepth g) A) {ξ : Trial capacity ι → ℝ}
    (he : EqOn ξ (fun ω => F (seeds i ω)) A) :
    W.Exposure g m A ξ j v := by
  cases h with
  | ordinary j => exact .ordinary i j hA he
  | clearing j hj => exact .clearing i j hj hA he
  | last => exact .last i hA he

namespace Ports
variable (U : Ports I ι)

def protocol (h : Read W g m j v F) (active : I → Bool)
    (hreal : ∀ i, active i = true → U.physical i = true)
    (ha : ∀ i, active i = false → v = level g j m)
    {R : Set (Trial capacity ι)} (hR : MeasurableSet[U.history (j-startDepth g) 0] R)
    (hp : 0 < (W.random (ranks capacity) ι).real R)
    (run : ℕ → Trial capacity ι → Bool)
    (hr : ∀ k < U.order.sites.card, @Measurable _ Bool (U.history (j-startDepth g) k) ⊤ (run k)) :
    W.Protocol (ranks capacity) R g v j m U.order.sites.card I where
  filtration := U.history (j-startDepth g)
  run := run
  remaining := fun k ω => U.order.rem k ω.1
  slot := fun k ω => U.order.nextSite k ω.1
  ξ := U.input active F v
  active := hr
  known := fun k _ => U.rem_known _ k
  position := fun k _ => U.next_known _ k
  observed := fun k _ => U.input_adapted active F v h.measurable _ k
  size := fun k hk ω _ => U.order.card k hk.le ω.1
  choice := fun k hk i => U.conditional_choice W hR hp k hk (run k) (hr k hk) i
  fresh := by
    intro k hk i A hA S hs
    have hB := ((hA.inter (hr k hk (t := {true}) trivial)).inter
        ((U.history _).mono (Nat.zero_le k) _ hR))
    have ht := U.unused k hk i hB
    have he : S = ((A ∩ (run k ⁻¹' {true})) ∩ R) ∩ {ω | U.order.nextSite k ω.1 = i} := by
      ext ω
      simp only [S,mem_inter_iff,mem_setOf_eq,mem_preimage,mem_singleton_iff]
      tauto
    have hu : MeasurableSet S ∧ (U.physical i = true → Before (U.site i) (j-startDepth g) S) ∧
        flip (U.aux i) ⁻¹' S = S := he.symm ▸ ht
    cases hi : active i with
    | true =>
      apply Response.physical
      apply h.exposure _ (hu.2.1 (hreal i hi))
      intro ω hω
      have hh : U.order.nextSite k ω.1 = i := hω.1.2.2
      simp [input,hh,value,hi]
    | false =>
      apply Response.sign (ha i hi) _ (sign_preserves W hu.1 hs _ hu.2.2 v)
      intro ω hω
      have hh : U.order.nextSite k ω.1 = i := hω.1.2.2
      simp [input,hh,value,hi]

end Ports
end Anderson.Scheduling
