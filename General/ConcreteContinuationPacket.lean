module

public import General.PortPacket

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Exact readings along an arbitrary physical sequence. In contrast
to a one-port sweep we allow a fixed proper subset of the live columns
in the fourth-row test, so the extra reserve-row test is included. -/
noncomputable section
namespace Anderson.Sweep

open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def liveCols (L R : Finset I) : Finset L :=
  Finset.univ.filter (fun y => y.val ∈ R)

def taggedTicket (L R : Finset I) (t : ℝ) (s : S45.State L) (x : L) (z : ℝ) : Packet I :=
  (pad L (Jinc t s x z),pad L (Linc t s x z),
    (fun u => if h : u ∈ L then lagInc t s x z ⟨u,h⟩ else 0),
    (fun u => if h : u ∈ L then fourthProxy t s (liveCols L R) ⟨u,h⟩ x z / rowCap t else 0))

theorem taggedTicket_univ (L : Finset I) (t : ℝ) (s : S45.State L) (x : L) (z : ℝ) :
    taggedTicket L Finset.univ t s x z = ticket L t s x z := by
  simp [taggedTicket,ticket,liveCols]

def readStep (q : S45.Sequence I) (t : ℝ) (r : I → ℂ) (R : Finset I) (k : ℕ) : Packet I :=
  (q.stepJ t r k,q.stepL t r k,q.stepLag t r k,q.stepRow t r R k)

namespace StepReading

variable {t z : ℝ} {a b : LiveState I} {x : I} {r : I → ℂ}

def nextEquiv (h : StepRel t r a b x z) : b.live ≃ survivors (⟨x,h.pivot_live⟩ : a.live) where
  toFun i :=
    let hi := Finset.mem_erase.mp (h.survivors ▸ i.property : i.val ∈ a.live.erase x)
    ⟨⟨i.val,hi.2⟩,(surv_iff _).mpr (fun e => hi.1 (congrArg Subtype.val e))⟩
  invFun j :=
    ⟨j.val.val,by
      rw [h.survivors]
      exact Finset.mem_erase.mpr ⟨fun e => (surv_iff _).mp j.property
        (Subtype.ext e),j.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem next_entry (h : StepRel t r a b x z) (i j : b.live) :
    (b.state r).g i j =
      (deleteState t (a.state r) ⟨x,h.pivot_live⟩ z).g (nextEquiv h i) (nextEquiv h j) := by
  change b.g i.val j.val = _
  rw [h.update]
  simp only [mask,pad,i.property,j.property,↓reduceDIte]
  rfl

theorem next_lag (h : StepRel t r a b x z) (u : I) :
    (if u ∈ b.live then b.ambientLag t r u - a.ambientLag t r u else 0) =
    if hu : u ∈ a.live then lagInc t (a.state r) ⟨x,h.pivot_live⟩ z ⟨u,hu⟩ else 0 := by
  by_cases hu : u ∈ a.live
  · rw [dif_pos hu]
    by_cases hux : u = x
    · subst u
      rw [if_neg (show x ∉ b.live by rw [h.survivors]; simp)]
      simp [lagInc,survivors]
    · have h₁ : u ∈ b.live := by rw [h.survivors]; exact Finset.mem_erase.mpr ⟨hux,hu⟩
      have h₂ : (⟨u,hu⟩ : a.live) ∈ survivors (⟨x,h.pivot_live⟩ : a.live) :=
        (surv_iff _).mpr (fun e => hux (congrArg Subtype.val e))
      rw [if_pos h₁,LiveState.ambientLag,LiveState.ambientLag,lagInc,
        dif_pos h₁,dif_pos hu,dif_pos h₂]
      exact congrArg₂ (· - ·)
        (lag_transport (nextEquiv h) _ _ _ (next_entry h) (fun _ => rfl) ⟨u,h₁⟩) rfl
  · have hh : u ∉ b.live := by rw [h.survivors]; simp [hu]
    simp [hh,hu]

theorem ambient_h (a : LiveState I) (r : I → ℂ) (t : ℝ) (i j : a.live) :
    (a.ambient r).h t i.val j.val = (a.state r).h t i j := by
  change (Real.sqrt t:ℂ) * mask a.live a.g i.val j.val = _
  simp only [mask,pad,i.property,j.property,↓reduceDIte]
  rfl

theorem next_h (h : StepRel t r a b x z) (ht : 0 < t) (i j : b.live) :
    let s := a.state r
    let u := (nextEquiv h i).val
    let v := (nextEquiv h j).val
    (b.ambient r).h t i.val j.val = s.h t u v -
      gamma t s ⟨x,h.pivot_live⟩ z * s.h t u ⟨x,h.pivot_live⟩ * s.h t ⟨x,h.pivot_live⟩ v := by
  dsimp only
  rw [ambient_h b r t i j]
  have hs : (Real.sqrt t:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht)
  have he (a c b f d : ℂ) :
      (Real.sqrt t:ℂ) * (a - c * b * f / d) =
      (Real.sqrt t:ℂ) * a - c / ((Real.sqrt t:ℂ)*d) *
        ((Real.sqrt t:ℂ) * b) * ((Real.sqrt t:ℂ) * f) := by
    by_cases hd : d = 0
    · simp [hd]
    · field_simp [hs,hd]
  change (Real.sqrt t:ℂ) * (b.state r).g i j = _
  rw [next_entry h i j]
  unfold deleteState
  exact he _ _ _ _ _

theorem next_rows (h : StepRel t r a b x z) (ht : 0 < t) (R : Finset I) (u : I) :
    (if u ∈ b.live then (∑ j ∈ R ∩ b.live,
      (‖(b.ambient r).h t u j‖^4 - ‖(a.ambient r).h t u j‖^4)) / rowCap t else 0) =
    if hu : u ∈ a.live then
      fourthProxy t (a.state r) (liveCols a.live R) ⟨u,hu⟩ ⟨x,h.pivot_live⟩ z / rowCap t
    else 0 := by
  by_cases hu : u ∈ a.live
  · rw [dif_pos hu]
    by_cases hux : u = x
    · subst u
      rw [if_neg (show x ∉ b.live by rw [h.survivors]; simp)]
      simp [fourthProxy]
    · have h₁ : u ∈ b.live := by rw [h.survivors]; exact Finset.mem_erase.mpr ⟨hux,hu⟩
      have h₂ : (⟨u,hu⟩ : a.live) ≠ ⟨x,h.pivot_live⟩ :=
        fun e => hux (congrArg Subtype.val e)
      rw [if_pos h₁,fourthProxy,if_neg h₂]
      congr 1
      refine (Finset.sum_bij (fun i (_ : i ∈ (liveCols a.live R).erase ⟨x,h.pivot_live⟩) =>
        i.val) ?_ ?_ ?_ ?_).symm
      · intro i hi
        obtain ⟨hn,hR⟩ := Finset.mem_erase.mp hi
        rw [h.survivors]
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hR).2,
          Finset.mem_erase.mpr ⟨fun he => hn (Subtype.ext he),i.property⟩⟩
      · exact fun _ _ _ _ he => Subtype.ext he
      · intro j hj
        rw [h.survivors] at hj
        obtain ⟨hR,hj'⟩ := Finset.mem_inter.mp hj
        obtain ⟨hne,hj''⟩ := Finset.mem_erase.mp hj'
        exact ⟨⟨j,hj''⟩,Finset.mem_erase.mpr ⟨fun e => hne (congrArg Subtype.val e),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR⟩⟩,rfl⟩
      · intro i hi
        have hmem : i.val ∈ b.live := by
          rw [h.survivors]
          exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp hi).1
            (Subtype.ext e),i.property⟩
        have ha := next_h h ht ⟨u,h₁⟩ ⟨i.val,hmem⟩
        have hb := ambient_h a r t ⟨u,hu⟩ i
        exact (congrArg₂ (· - ·) (congrArg (fun w : ℂ => ‖w‖^4) ha)
          (congrArg (fun w : ℂ => ‖w‖^4) hb)).symm
  · have hh : u ∉ b.live := by rw [h.survivors]; simp [hu]
    simp [hh,hu]

end StepReading

theorem readStep_ticket {q : S45.Sequence I} {t : ℝ} {r : I → ℂ}
    (ht : 0 < t) (hw : q.wellFormed t r) (R : Finset I)
    {k : ℕ} (hk : k < q.length) {x : I} (hp : q.pivot k = some x) :
    ∃ hx : x ∈ (q.state k).live, readStep q t r R k =
      taggedTicket (q.state k).live R t ((q.state k).state r) ⟨x,hx⟩ (q.scalar k) := by
  have hs := hw.2 k hk
  rw [hp] at hs
  change StepRel t r (q.state k) (q.state (k+1)) x (q.scalar k) at hs
  have hx := hs.pivot_live
  have hj := J_narrow ((q.state k).ambient r) t (q.scalar k) hx
  have hl := L_narrow (q.state k) t (q.scalar k) r hx
  have he : narrow ((q.state k).ambient r) (q.state k).live = (q.state k).state r := by
    unfold narrow LiveState.ambient
    rw [← hw.1 k hk.le]
    rfl
  rw [he] at hj hl
  refine ⟨hx,Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · simp only [readStep,Sequence.stepJ,hp,hs.survivors,taggedTicket]
    exact hj
  · simp only [readStep,Sequence.stepL,hp,hs.survivors,taggedTicket]
    exact hl
  · funext i
    exact StepReading.next_lag hs i
  · funext i
    exact StepReading.next_rows hs ht R i

theorem readStep_skip {q : S45.Sequence I} {t : ℝ} {r : I → ℂ}
    (hw : q.wellFormed t r) (R : Finset I)
    {k : ℕ} (hk : k < q.length) (hp : q.pivot k = none) :
    readStep q t r R k = 0 := by
  have hs := hw.2 k hk
  rw [hp] at hs
  change q.state (k+1) = q.state k at hs
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [readStep,Sequence.stepJ,hp]
  · simp [readStep,Sequence.stepL,hp]
  · funext i
    simp [readStep,Sequence.stepLag,hs]
  · funext i
    simp [readStep,Sequence.stepRow,hs]

end Anderson.Sweep
