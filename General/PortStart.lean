module

public import General.PortProtocol

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Entering the first ordinary sweep. All prior decisions and retained
marks may be used, while every site stream, every reserved sign and the
permutation draws of the next job are still available. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set Seeds OAI.Anderson AndersonAC.S45

variable {d m n : ℕ} {g : ℝ} {I ι : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype ι] [DecidableEq ι]

theorem untouched_stream {A : Set (Sample d m)}
    (h : MeasurableSet[blocks d m g n] A) (i : Torus d m) (l : ℕ) :
    Before i l A := by
  refine ⟨(blocks d m g).le n _ h,?_⟩
  intro z
  have he (s : Stream) : insertStream i (z,s) ∈ A ↔ insertStream i (z,0) ∈ A := by
    refine h.2 _ _ ⟨fun _ _ _ => rfl,?_⟩
    intro x _
    by_cases hx : x = i <;> simp [insertStream,replace,hx]
  simp only [he]
  by_cases hh : insertStream i (z,0) ∈ A <;> simp [hh]

def reserve (d m : ℕ) (g : ℝ) (job : ℕ) (s : Finset I)
    (e : I ↪ Torus d m) (a : I ↪ ℕ) (physical : I → Bool := fun _ => true) : Ports I (Torus d m) :=
  ⟨later d m g job s,e,a,later_not_coin job s,physical⟩

theorem before_first (hd : 1 ≤ d) (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m)
    {A : Set (Sample d m)} (h : MeasurableSet[blocks d m g n] A)
    (job : ℕ) (s : Finset I) (e : I ↪ Torus d m) (a : I ↪ ℕ) (l : ℕ) (physical : I → Bool := fun _ => true) :
    MeasurableSet[(reserve d m g job s e a physical).history l 0] A := by
  refine ⟨(blocks d m g).le n _ h,fun k _ u v => unused_order h job s k u v,
    fun i z _ _ => (untouched_stream h (e i) l).2 z,?_⟩
  intro i ω hi
  exact Set.ext_iff.mp (unused_sign hd hn hm h (a i)) ω

theorem Ports.slot_law (U : Ports I ι) {P : Law} {p v : ℝ} {W : Split P p} {j : ℕ}
    {F : Stream → ℝ} (h : Read W g m j v F) (active : I → Bool)
    (hreal : ∀ i, active i = true → U.physical i = true)
    (ha : ∀ i, active i = false → v = level g j m)
    {R : Set (Trial capacity ι)} (hR : MeasurableSet[U.history (j-startDepth g) 0] R)
    (hp : 0 < (W.random (ranks capacity) ι).real R)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j)
    (hm : j ≤ m) (ht : level g j m ≤ 1)
    (run : ℕ → Trial capacity ι → Bool)
    (hr : ∀ k < U.order.sites.card, @Measurable _ Bool (U.history (j-startDepth g) k) ⊤ (run k)) :
    UniformSlotLaw (W.conditioned (ranks capacity) R) (U.history (j-startDepth g))
      U.order.sites.card v (W.inputConstant * logFactor (level g j m)^2) run
      (fun k ω => U.order.rem k ω.1) (fun k ω => U.order.nextSite k ω.1)
      (U.input active F v) :=
  (U.protocol h active hreal ha hR hp run hr).law ((U.history _).le 0 _ hR) hp hg hs hj hm ht

end Anderson.Scheduling
