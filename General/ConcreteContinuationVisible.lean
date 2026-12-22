module

public import General.ConcreteContinuationPartial

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A clearing opens precisely the streams in its footprint. The
information available at the next address is the same on a commit
and on a rollback, when the footprint is fixed. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split AndersonAC.S78
open scoped Classical

variable {P : Law} {d m j n : ℕ} {g : ℝ} (W : Split P (rarity d))
variable (L A F : Sites d m) (fail : Prop)

def clearLive (L F : Sites d m) (fail : Prop) := if fail then L else L \ F

def clearPending (L A F : Sites d m) (fail : Prop) :=
  if fail then A ∪ (F ∩ L) else A \ F

theorem clear_live (ω : Sample d m) (s : Potential (Torus d m)) :
    (clearStep W g ω s F fail).live = clearLive s.live F fail := by
  by_cases h : fail <;> simp [clearStep,h,clearLive,Potential.markPending,Potential.complete]

theorem clear_pending (ω : Sample d m) (s : Potential (Torus d m)) :
    (clearStep W g ω s F fail).pending = clearPending s.live s.pending F fail := by
  by_cases h : fail <;> simp [clearStep,h,clearPending,Potential.markPending,Potential.complete]

theorem clear_access (g : ℝ) (j : ℕ) :
    liveAccess g j (clearLive L F fail) (clearPending L A F fail) =
      liveAccess g j (L \ F) A := by
  ext x k
  by_cases h : fail <;> simp only [liveAccess,clearLive,clearPending,h,ite_false,ite_true,
    Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union] <;> tauto

theorem clear_known (g : ℝ) (j n : ℕ) :
    info g n (liveAccess g j L A) ≤ info g (n+1) (liveAccess g j (L \ F) A) := by
  refine info.weaken (Nat.le_succ _) ?_
  rintro x k ⟨hl,ha,rfl⟩
  exact ⟨_,le_rfl,(Finset.mem_sdiff.mp hl).1,ha,rfl⟩

theorem sample_known {S : Torus d m → ℕ → Prop} (x : Torus d m) (hx : ∀ l, ¬ S x l) :
    Measurable[info g n S] (fun ω => g * W.sample (ω.2 x)) := by
  intro B hB
  have hf : Measurable (fun i : Input => g * W.sample i) := measurable_const.mul W.sample_meas
  refine ⟨(hf.comp ((measurable_pi_apply x).comp measurable_snd)) hB,?_,
    fun _ _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  intro y l hy
  exact before_other y x (fun he => hx l (he.symm ▸ hy)) l (hf hB)

theorem clear_values_known (p : Piece d m j n g) :
    Measurable[info g (n+1) (liveAccess g j (p.live \ F) p.pending)]
      (fun ω => (clearStep W g ω (p.state ω) F fail).V) := by
  let : MeasurableSpace (Sample d m) := info g (n+1) (liveAccess g j (p.live \ F) p.pending)
  have he := p.potential.mono (clear_known p.live p.pending F g j n) le_rfl
  by_cases h : fail
  · convert he using 1
    funext ω x
    rw [clearStep,ite_eq_left h]
    exact ite_self _
  refine Measurable.of_eval fun x => ?_
  by_cases hx : x ∈ F
  · simp only [clearStep,ite_eq_right h,Potential.complete,ite_eq_left hx]
    exact sample_known W x (fun _ hl => (Finset.mem_sdiff.mp hl.1).2 hx)
  · simp only [clearStep,ite_eq_right h,Potential.complete,ite_eq_right hx,Piece.state]
    exact (measurable_pi_apply x).comp he

end Anderson.Scheduling.Schedule.Replay
