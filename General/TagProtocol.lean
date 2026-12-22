module

public import General.TagOrderLaw
public import General.ExposureSlots

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A concrete uniform-slot protocol for the preliminary deletion.
At an untagged label the latent mark is unused in the score and can
be retained. It is independent of the stream giving the true value. -/
noncomputable section
namespace Anderson.Scheduling.Order
open MeasureTheory Set Split Seeds Scales AndersonAC.S45

variable {b : ℕ → ℕ} {I ι : Type} [DecidableEq I] [Fintype I] [Nonempty I]
variable [DecidableEq ι] [Fintype ι] (O : Order b I) (e : I ↪ ι)
variable {P : Law} {p : ℝ} (W : Split P p)

def tagProtocol {R : Set (Trial b ι)} (hR : MeasurableSet[O.tagFiltration e 0] R)
    (hp : 0 < (W.random (ranks b) ι).real R) (g : ℝ) (m : ℕ)
    (run : ℕ → Trial b ι → Bool)
    (hr : ∀ k < O.sites.card, @Measurable _ Bool (O.tagFiltration e k) ⊤ (run k)) :
    W.Protocol (ranks b) R g (g^2) (startDepth g) m O.sites.card I where
  filtration := O.tagFiltration e
  run := run
  remaining := fun k ω => O.rem k ω.1
  slot := fun k ω => O.nextSite k ω.1
  ξ := O.installed e g
  active := hr
  known := fun k _ => O.rem_known e k
  position := fun k _ => O.next_known e k
  observed := fun k _ => O.installed_adapted e g k
  size := fun k hk ω _ => O.card k hk.le ω.1
  choice := fun k hk i => O.conditional_choice e W hR hp k hk (run k) (hr k hk) i
  fresh := by
    intro k hk i A hA S _
    apply Response.physical
    refine Exposure.tagged (e i) ?_ ?_
    · have hB := ((hA.inter (hr k hk (t := {true}) trivial)).inter
        ((O.tagFiltration e).mono (Nat.zero_le k) _ hR))
      have ht := O.untouched e k hk i hB
      have he : S = ((A ∩ (run k ⁻¹' {true})) ∩ R) ∩ {ω | O.nextSite k ω.1 = i} := by
        ext ω
        simp only [S,mem_inter_iff,mem_setOf_eq,mem_preimage,mem_singleton_iff]
        tauto
      rw [he]
      exact ht
    · intro ω hω
      have hh : O.nextSite k ω.1 = i := hω.1.2.2
      rw [installed,hh]

theorem tag_slot_law {R : Set (Trial b ι)} (hR : MeasurableSet[O.tagFiltration e 0] R)
    (hp : 0 < (W.random (ranks b) ι).real R) {g : ℝ} {m : ℕ}
    (hg : 0 < g) (hs : g ≤ 1/2) (hm : startDepth g ≤ m)
    (run : ℕ → Trial b ι → Bool)
    (hr : ∀ k < O.sites.card, @Measurable _ Bool (O.tagFiltration e k) ⊤ (run k)) :
    UniformSlotLaw (W.conditioned (ranks b) R) (O.tagFiltration e) O.sites.card
      (g^2) (W.inputConstant * logFactor (initial g m)^2) run
      (fun k ω => O.rem k ω.1) (fun k ω => O.nextSite k ω.1) (O.installed e g) := by
  have ht : level g (startDepth g) m ≤ 1 := by
    have hh : height g m ≤ g^2 := by
      rw [height_eq hm]
      simpa [Scales.residual] using residual_antitone g (Nat.zero_le (m-startDepth g))
    rw [level_start,initial]
    nlinarith
  have hh := (O.tagProtocol e W hR hp g m run hr).law
    ((O.tagFiltration e).le 0 _ hR) hp hg hs le_rfl hm ht
  rw [level_start] at hh
  exact hh

end Anderson.Scheduling.Order
