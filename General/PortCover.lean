module

public import General.Frame
public import General.IncludedDeltas

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A one-port geometric cover fixes the actual monitor family. The
extension and normalization use the coordinates of the cover. The
reserve is empty, so the second row statistic is identically zero. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson AndersonAC AndersonAC.S45 AndersonAC.Monitor AndersonAC.AgentS78
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g H C : ℝ}

structure PortCover (d m : ℕ) (g H C : ℝ) where
  dist : Torus d m → Torus d m → ℝ
  boxes : TileCover (P := Torus d m) (I := Torus d m) d (initial g m) (initial g m ^ 2) H dist
  order : Fin boxes.count ≃ Block d m g
  tile : ∀ i, boxes.tile i = startBox m g (order i).val
  id_site : boxes.site = id
  energy : ∀ j : Block d m g, ∀ L : Finset (Torus d m), Form L
  room : ∀ i, 6 * ((boxes.inner i).card : ℝ) + 2 * boxes.dim i ≤ C * (width d g : ℝ)

namespace PortCover
variable (G : PortCover d m g H C)

def frame (j : Block d m g) : Frame j C where
  Q := G.boxes.inner (G.order.symm j)
  n := G.boxes.dim (G.order.symm j)
  B := (G.boxes.coords (G.order.symm j)).B
  A := G.energy j
  size := G.room _

def monitors (j : Block d m g) := (G.frame j).design

def slots (n : ℕ) (i : Fin G.boxes.count) := included (G.order i) n

theorem unique_slot {n : ℕ} (hn : n ≤ visitCount d m g) {l : ℕ} (hl : l < n) :
    ∃! i, l ∈ G.slots n i := by
  obtain ⟨j,hj,h⟩ := included_unique n hn hl
  refine ⟨G.order.symm j,?_,fun i hi => G.order.injective ?_⟩
  · change l ∈ included (G.order (G.order.symm j)) n
    rw [Equiv.apply_symm_apply]
    exact hj
  · rw [Equiv.apply_symm_apply]
    exact h _ hi

theorem mask_read {I : Type} [Fintype I] [DecidableEq I] (R : Finset I) (J : CMat I) :
    ‖mask R J‖ = ‖S45.restrict J R‖ := by
  have hs : ∀ i j, (∀ k : R, k.val ≠ i) ∨ (∀ k : R, k.val ≠ j) → mask R J i j = 0 := by
    intro i j h
    rcases h with hi|hj
    · have h : i ∉ R := fun he => hi ⟨i,he⟩ rfl
      simp [mask,pad,h]
    · have h : j ∉ R := fun he => hj ⟨j,he⟩ rfl
      by_cases hi : i ∈ R <;> simp [mask,pad,h,hi]
  have he := norm_submatrix_of_support (Subtype.val : R → I) Subtype.val_injective (mask R J) hs
  have he' : (mask R J).submatrix (Subtype.val : R → I) Subtype.val = S45.restrict J R := by
    ext i j
    simp [mask,pad,S45.restrict,i.property,j.property]
  rw [he'] at he
  exact he.symm

theorem budget_at {u : Packet (Torus d m)} (j : Block d m g)
    (ht : 0 ≤ initial g m) (h : (G.monitors j).bounds u) :
    localBudget G.boxes (G.order.symm j) u.1 u.2.1 u.2.2.1 u.2.2.2 0 := by
  obtain ⟨hJ,hL,hl,hr⟩ := (G.frame _).readout h
  rw [localBudget,mask_read]
  refine ⟨hl,fun w hw => ⟨hr w hw,?_⟩,hJ,hL⟩
  rw [Pi.zero_apply,abs_zero]
  exact Real.rpow_nonneg ht _

theorem as_budget {u : Packet (Torus d m)} (i : Fin G.boxes.count)
    (ht : 0 ≤ initial g m) (h : (G.monitors (G.order i)).bounds u) :
    localBudget G.boxes i u.1 u.2.1 u.2.2.1 u.2.2.2 0 := by
  have hh := G.budget_at (G.order i) ht h
  rwa [Equiv.symm_apply_apply] at hh

theorem local_budgets {T : ∀ a : Block d m g, PreScore a C} {ω : Sample d m}
    {D : Data (Torus d m)} {n : ℕ} (he : D.t = initial g m)
    (h : Checks T ω D G.monitors n) (i : Fin G.boxes.count) :
    let q := D.chain (actual T ω) n
    let K := G.slots n i
    localBudget G.boxes i (q.Jrecord D.t D.r K) (q.Lrecord D.t D.r K)
      (q.lagRecord D.t D.r K) (q.rowRecord D.t D.r Finset.univ K) (q.rowRecord D.t D.r ∅ K) := by
  have ht : 0 ≤ initial g m := he ▸ D.ht.le
  have hb := G.as_budget i ht (included_bounds T ω D (G.order i) n G.monitors ht h)
  rw [included_deltas] at hb
  dsimp only
  have hz (q : S45.Sequence (Torus d m)) (K : Finset ℕ) :
      q.rowRecord D.t D.r ∅ K = 0 := funext (empty_reserve q D.t D.r K)
  rw [hz]
  exact hb

end PortCover
end Anderson.Scheduling
