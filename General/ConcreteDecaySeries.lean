module

public import General.ConcreteDecayOutcome
public import General.ConcreteDecayLog
public import General.ConcreteProgram

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Chronological prefixes of the clearing lane. Before time n, only
successful components whose representative has time < n contribute to
the live set. Later outcomes never enter its definition through their
footprints. On a visited branch the next live set is exactly the one
computed by the stopped trial. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

variable {d m : ℕ} (J : Journal d m) (R : Record d m)
  (j : ℕ) (ω : Sample d m) (A L : Sites d m)

def blocked (n : ℕ) : Sites d m :=
  bad J j ω ∪ Finset.univ.filter fun y => n ≤ atSite j 1 y

def during (n : ℕ) : Sites d m :=
  L \ removed j A L (R.inspect j ω) (blocked J j ω n)

theorem prior (n : ℕ) (z : Torus d m) :
    z ∉ blocked J j ω n ↔ z ∉ bad J j ω ∧ atSite j 1 z < n := by
  simp [blocked]

theorem own_time (z : Torus d m) : z ∈ blocked J j ω (atSite j 1 z) := by
  simp [blocked]

theorem during_mem (hj : 1 ≤ j) (n : ℕ) (x : Torus d m) :
    x ∈ during J R j ω A L n ↔
      x ∈ L ∧ ∀ z ∉ bad J j ω, atSite j 1 z < n → x ∉ footprint j A L (R.inspect j ω) z := by
  rw [during,Finset.mem_sdiff,mem_removed j A L _ _ hj]
  simp only [prior,not_exists,not_and,and_imp]

theorem during_first (hj : 1 ≤ j) :
    during J R j ω A L 0 = L := by
  ext x
  simp [during_mem J R j ω A L hj]

theorem during_last :
    during J R j ω A L (atSite j 2 (0 : Torus d m)) = L \ removed j A L (R.inspect j ω) (bad J j ω) := by
  have he : blocked J j ω (atSite j 2 (0 : Torus d m)) = bad J j ω := by
    ext x
    have hh := earlier x (0 : Torus d m) (j := j) (j' := j) (k := 1) (k' := 2)
      (Or.inr ⟨rfl,by decide⟩)
    simp [blocked,not_le.mpr hh]
  rw [during,he]

theorem during_mono (hj : 1 ≤ j) {n n' : ℕ} (hn : n ≤ n') :
    during J R j ω A L n' ⊆ during J R j ω A L n := by
  intro x hx
  rw [during_mem J R j ω A L hj] at hx ⊢
  exact ⟨hx.1,fun z hz h => hx.2 z hz (h.trans_le hn)⟩

theorem blocked_next (z : Torus d m) :
    blocked J j ω (atSite j 1 z + 1) =
      if z ∈ bad J j ω then blocked J j ω (atSite j 1 z)
      else (blocked J j ω (atSite j 1 z)).erase z := by
  ext x
  by_cases hx : x = z
  · subst x
    split <;> simp_all [blocked]
  have hne : atSite j 1 x ≠ atSite j 1 z :=
    fun h => hx (Prod.mk.inj ((decode d m).symm.injective h)).2
  have he : atSite j 1 z < atSite j 1 x ↔ atSite j 1 z ≤ atSite j 1 x := by omega
  split <;> simp [blocked,he,hx]

theorem unvisited_core (hj : 1 ≤ j) (ha : A ⊆ L) (z : Torus d m) :
    group j A z ⊆ during J R j ω A L (atSite j 1 z) := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨ha (core_sub A j (Finset.mem_filter.mp hx).1),?_⟩
  exact Finset.disjoint_left.mp (failed_disjoint j A L _ _ hj (own_time J j ω z))
    ((mem_footprint j A L _ x z).mpr (Or.inl hx))

theorem skip (hj : 1 ≤ j) {z : Torus d m} (hempty : group j A z = ∅) :
    during J R j ω A L (atSite j 1 z + 1) = during J R j ω A L (atSite j 1 z) := by
  rw [during,during,blocked_next]
  split
  · rfl
  · rw [removed_erase j A L _ _ hj]
    simp [footprint,hempty]

theorem known_during {L A : Sample d m → Sites d m}
    (hL : Known L) (hA : Known A) (n : ℕ) :
    Known (fun ω => during J R j ω (A ω) (L ω) n) := by
  have hk := (hA.pair hL).pair ((known_inspections R j).pair (known_bad J j))
  exact hk.apply (fun x => x.1.2 \ removed j x.1.1 x.1.2 x.2.1
    (x.2.2 ∪ Finset.univ.filter (fun y => n ≤ atSite j 1 y)))

variable {j : ℕ} {g : ℝ} (D : ∀ i, Torus d m → Trials d m (level g i m))
  (replacement : ℕ → Sample d m → Torus d m → ℝ)
  {z : Torus d m} {k : (D j z).K}

theorem branch_prefix (hU : (D j z).U k =
      during J (trialRecord D replacement) j ω A L (atSite j 1 z))
    (hB : ((D j z).B k).Nonempty)
    (hchoose : ∀ b : (D j z).U k, b ∈ (D j z).B k ↔ b.val ∈ group j A z) :
    Prefix A L ((trialRecord D replacement).inspect j ω) (blocked J j ω (atSite j 1 z))
      z j ((D j z).U k) ((D j z).B k) (level g j m) :=
  prefix_of_mask (own_time J j ω z) hU hB hchoose (fun c _ => (D j c).count ω)

theorem branch_live (hj : 1 ≤ j) (ha : A ⊆ L)
    (hbranch : ω ∈ (D j z).domain k)
    (hfailure : z ∈ bad J j ω ↔ ω ∈ (D j z).failure)
    (hU : (D j z).U k = during J (trialRecord D replacement) j ω A L (atSite j 1 z))
    (hB : ((D j z).B k).Nonempty)
    (hchoose : ∀ b : (D j z).U k, b ∈ (D j z).B k ↔ b.val ∈ group j A z)
    (hloc : Located ((D j z).q k) ω j) :
    during J (trialRecord D replacement) j ω A L (atSite j 1 z + 1) =
      (D j z).U k \ (if ((D j z).q k).outcome ω = .done
        then trialGroup ((D j z).q k) ω else ∅) := by
  let q := (D j z).q k
  let M := (trialRecord D replacement).inspect j ω
  let F := blocked J j ω (atSite j 1 z)
  have he : recordEdits q ω M z = M := by
    have h : M z = edits q (q.stop ω) ω := (D j z).on_branch hbranch
    rw [recordEdits,← h,Function.update_eq_self]
  have hf : afterTrial q ω F z = blocked J j ω (atSite j 1 z + 1) := by
    have hb : z ∈ bad J j ω ↔ q.outcome ω = .fail :=
      hfailure.trans ((D j z).failure_on hbranch)
    rw [blocked_next,afterTrial]
    cases hq : q.outcome ω <;> simp [hb,hq,F]
  have hp := branch_prefix J ω A L D replacement hU hB hchoose
  have hh := hp.live_exact q ω hj ha (own_time J j ω z) hU hloc
  rw [he,hf] at hh
  exact hh

end Anderson.Scheduling.Schedule.Replay.Metric
