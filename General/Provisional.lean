module

public import General.Offset

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Working state before a rank is consumed. The trial is tentatively
accepted until the end of its block. Earlier acceptances are fixed. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set
open scoped Classical

variable {d m : ℕ} {g H : ℝ} (T : ∀ a : Block d m g, PreScore a H)
variable (j : Block d m g)

def provisional (ω : Sample d m) (a : Block d m g) := a = j ∨ numerics T ω a

def trialOrder (ω : Sample d m) := logOrder ω (provisional T j ω)

def remaining (k : ℕ) (ω : Sample d m) := kept (trialOrder T j ω) (offset j k)

def used (k : ℕ) (x : Torus d m) := {ω : Sample d m | x ∉ remaining T j k ω}

theorem used_iff (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    (x : Torus d m) (ω : Sample d m) :
    ω ∈ used T j k x ↔ ω.2 x ∈ tagged (rarity d) ∧
      ((number (home g x) < number j ∧ ω ∉ (T (home g x)).rejected) ∨
      (home g x = j ∧ ω ∉ preTag m g j.val ∧
        (location d m).symm x ∉ (tileOrder j).rem k ω.1)) := by
  change x ∉ kept (logOrder ω (provisional T j ω)) (offset j k) ↔ _
  rw [← Finset.mem_compl,erased_iff]
  simp only [logOrder_iff]
  have hh : (∃ l < offset j k, visit d m g ω.1 l = x ∧ committed ω (provisional T j ω) x) ↔
      (∃ l < offset j k, visit d m g ω.1 l = x) ∧ committed ω (provisional T j ω) x := by
    exact ⟨fun ⟨l,h,e,hc⟩ => ⟨⟨l,h,e⟩,hc⟩,fun ⟨⟨l,h,e⟩,hc⟩ => ⟨l,h,e,hc⟩⟩
  rw [hh,arrived j hm ω.1 k hk]
  by_cases he : home g x = j
  · simp only [he,committed,accepted,provisional,lt_self_iff_false]
    tauto
  · simp only [committed,accepted,provisional,he,numerics,PreScore.rejected,mem_union]
    tauto

theorem used_tagged (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    {ω : Sample d m} {x : Torus d m} (h : ω ∈ used T j k x) :
    ω.2 x ∈ tagged (rarity d) := ((used_iff T j hm hk x ω).mp h).1

theorem unused_live (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    (ω : Sample d m) (i : SiteNum d m) (hi : i ∈ (tileOrder j).rem k ω.1) :
    location d m i ∈ remaining T j k ω := by
  have hh := home_of_mem (location_in_block j i ((tileOrder j).anti ω.1 (Nat.zero_le k) hi))
  by_contra hn
  have hx := ((used_iff T j hm hk _ ω).mp hn).2
  simp [hh,hi] at hx

theorem tag_known (k : ℕ) (x : Torus d m) :
    MeasurableSet[atSlot j k] {ω | ω.2 x ∈ tagged (rarity d)} := by
  refine ⟨(tagged_meas (rarity d)).preimage ((measurable_pi_apply x).comp measurable_snd),
    fun _ _ _ _ => rfl,?_⟩
  intro i z s y _
  by_cases hx : x = location d m i <;> simp [tagged,insertStream,replace,hx]

theorem used_known (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g) (x : Torus d m) :
    MeasurableSet[atSlot j k] (used T j k x) := by
  have hh := tag_known j k x
  have hh' : MeasurableSet[atSlot j k] (preTag m g j.val) :=
    (atSlot j).mono (Nat.zero_le k) _ ((tileOrder j).tag_test_known (location d m).toEmbedding _ _)
  have he : MeasurableSet[atSlot j k] {ω | (location d m).symm x ∈ (tileOrder j).rem k ω.1} :=
    (tileOrder j).rem_known (location d m).toEmbedding k
      (t := {s | (location d m).symm x ∈ s}) trivial
  by_cases hp : number (home g x) < number j
  · have hb := previous_known j ((blocks d m g).mono (show number (home g x)+1 ≤ number j from hp)
      _ (T (home g x)).rejected_known)
    have hne : home g x ≠ j := fun h => hp.ne (congrArg number h)
    have hEq : used T j k x = {ω : Sample d m | ω.2 x ∈ tagged (rarity d)} ∩
        (T (home g x)).rejectedᶜ := by
      ext ω
      simp only [used_iff T j hm hk,hp,hne,mem_inter_iff,mem_setOf_eq,mem_compl_iff]
      tauto
    rw [hEq]
    exact hh.inter ((atSlot j).mono (Nat.zero_le k) _ hb).compl
  · by_cases hx : home g x = j
    · have hEq : used T j k x = {ω : Sample d m | ω.2 x ∈ tagged (rarity d)} ∩
          ((preTag m g j.val)ᶜ ∩ {ω | (location d m).symm x ∈ (tileOrder j).rem k ω.1}ᶜ) := by
        ext ω
        simp only [used_iff T j hm hk,hx,lt_self_iff_false,mem_inter_iff,mem_setOf_eq,mem_compl_iff]
        tauto
      rw [hEq]
      exact hh.inter (hh'.compl.inter he.compl)
    · have hEq : used T j k x = ∅ := by
        ext ω
        simp [used_iff T j hm hk,hp,hx]
      rw [hEq]
      exact @MeasurableSet.empty _ (atSlot j k)

end Anderson.Scheduling
