module

public import General.SweepChain
public import General.PreBirth

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Any traversal with distinct slots and any subset of accepted tagged
sites produces the required geometry at all prefixes. Skips account for
untagged sites and discarded updates. -/
noncomputable section
namespace Anderson.Sweep
open Set AndersonAC AndersonAC.S78 Split

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def order (visit : ℕ → ι) (take : ℕ → Bool) (k : ℕ) : Option ι :=
  if take k then some (visit k) else none

theorem order_fresh {visit : ℕ → ι} {N : ℕ} (take : ℕ → Bool)
    (hi : ∀ i < N, ∀ j < i, visit j ≠ visit i) :
    FreshOrder (order visit take) N := by
  intro i hi' x hx j hj he
  unfold order at hx he
  split at hx
  · have hi'' := Option.some.inj hx
    split at he
    · exact hi i hi' j hj ((Option.some.inj he).trans hi''.symm)
    · contradiction
  · contradiction

theorem erased_iff {σ : ℕ → Option ι} {n : ℕ} {x : ι} :
    x ∈ (kept σ n)ᶜ ↔ ∃ k < n, σ k = some x := by
  simp [mem_kept]

theorem path_control {d m : ℕ} {g : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1)
    (hn : 2 ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    (ω : Torus d m → Input) (σ : ℕ → Option (Torus d m)) {N : ℕ}
    (hslots : ∀ k < N, ∀ x, σ k = some x → ω x ∈ tagged (rarity d) ∧
      ω ∉ tagFailure (startBox m g (label (4^(6*startDepth g)) x)) (reach d g m))
    (n : ℕ) (hn' : n ≤ N) :
    Fintype.card (Torus d m) ≤ 2 * (kept σ n).card ∧
    8 * ((kept σ n)ᶜ).card ≤ Fintype.card (Torus d m) ∧
    ∀ x y, (98/100:ℝ) * physicalDistance d m x y - reach d g m ≤
      terminalDistance (nnGraph d m) (kept σ n)ᶜ x y := by
  classical
  let T := (kept σ n)ᶜ
  let D := 4^(6*startDepth g)
  let J := T.image (label D)
  have he (x : Torus d m) (hx : x ∈ T) : ω x ∈ tagged (rarity d) ∧
      ω ∉ tagFailure (startBox m g (label D x)) (reach d g m) := by
    obtain ⟨k,hk,h⟩ := erased_iff.mp hx
    exact hslots k (hk.trans_le hn') x h
  have hp : TaggedPrefix (tile m D) J ω T := by
    intro x hx
    exact ⟨(he x hx).1,label D x,Finset.mem_image_of_mem _ hx,mem_tile.mpr rfl⟩
  have ha (j) (hj : j ∈ J) : ω ∉ tagFailure (tile m D j) (reach d g m) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact (he x hx).2
  obtain ⟨hc,hm'⟩ := start_geometry hd hg hs hn hm J ω T hp ha
  change 8 * T.card ≤ Fintype.card (Torus d m) at hc
  have hcard : T.card + (kept σ n).card = Fintype.card (Torus d m) :=
    Finset.card_compl_add_card _
  exact ⟨by omega,hc,hm'⟩

end Anderson.Sweep
