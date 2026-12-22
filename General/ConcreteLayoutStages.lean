module

public import General.ConcreteLayout
public import General.ConcreteProgramGeometry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial and later trials use the same physical cubes for all possible
live sets. Restricting along the two ports of each surviving site respects
the exact block labels and the size bounds of the concentration tests. -/

noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC AndersonAC.S78 AndersonAC.AgentS78 Scales Split

variable {d m j : ℕ} {g H : ℝ} {S : Finset (Torus d m)}

theorem level_bracket (hg : 0 < g) (hs : g ≤ 1) (hj : startDepth g ≤ j) (hm : j ≤ m) :
    (4:ℝ)^j / 2 ≤ (level g j m)⁻¹ ∧ (level g j m)⁻¹ < (4:ℝ)^(j+1) := by
  obtain ⟨hl,hu⟩ := factor_range hg hs
  have hp : 0 < factor g := by linarith
  have ht := level_pos hg j m
  have h₁ : factor g / (4:ℝ)^m ≤ factor g / (4:ℝ)^j :=
    div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  rw [← one_div,le_div_iff₀ ht,div_lt_iff₀ ht,level_formula hj m,pow_succ]
  constructor
  · have hh := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (4:ℝ)^j)
    have he : (4:ℝ)^j * (factor g / (4:ℝ)^j) = factor g := by field_simp
    linarith
  · have he : (4:ℝ)^j * (factor g / (4:ℝ)^j) = factor g := by field_simp
    have hh : 0 ≤ (4:ℝ)^j * (factor g / (4:ℝ)^m) := by positivity
    linarith

theorem level_unit (hg : 0 < g) (hs : g ≤ 1) (hj : startDepth g ≤ j) (hm : j ≤ m)
    (hj' : 1 ≤ j) : level g j m ≤ 1 := by
  have hl := (level_bracket hg hs hj hm).1
  have hh : (4:ℝ)^1 ≤ 4^j := pow_le_pow_right₀ (by norm_num) hj'
  have hu : 1 ≤ (level g j m)⁻¹ := by linarith
  rwa [← one_div,le_div_iff₀ (level_pos hg _ _),one_mul] at hu

def ports (S : Finset (Torus d m)) : (↥S × Bool) → Port d m := fun x => (x.1.val,x.2)

theorem ports_injective (S : Finset (Torus d m)) : Function.Injective (ports S) := by
  intro x y he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun p : Port d m => p.2) he)

def portDistance (S : Finset (Torus d m)) := pullDist (ports S)

/-- A shell bound independent of the chosen active set. -/
theorem port_shell (d : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ H ≥ B, ∀ {m : ℕ} (S : Finset (Torus d m)),
      S45.ShellBounds d H (portDistance S) := by
  obtain ⟨C,hC,h⟩ := torusShell_proof d
  refine ⟨max 1 (2*C),le_max_left _ _,?_⟩
  intro H hH m S
  have hHC := (max_le_iff.mp hH).2
  have scale {x y : ℝ} (hx : x ≤ C * y) (hy : 0 ≤ y) : 2 * x ≤ H * y :=
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hHC hy)
  refine
    { nonneg := fun _ _ => Nat.cast_nonneg _
      symmetric := fun x y => by simp only [portDistance,pullDist,physicalDistance,SimpleGraph.dist_comm]
      triangle := fun x y z => by
        simp only [portDistance,pullDist,physicalDistance]
        exact_mod_cast (torusConnected_proof d m).dist_triangle
      self := fun i => by simp [portDistance,pullDist,physicalDistance]
      count := ?_
      second := ?_ }
  · intro u hu hu1 x
    exact (sum_port_le (ports S) (ports_injective S)
      (fun y => Real.exp (-u * physicalDistance d m x.1.val y)) (fun _ => (Real.exp_pos _).le)).trans
      (scale (h m u hu hu1 x.1.val).1 (Real.rpow_nonneg hu.le _))
  · intro u hu hu1 x
    exact (sum_port_le (ports S) (ports_injective S)
      (fun y => physicalDistance d m x.1.val y ^ 2 * Real.exp (-u * physicalDistance d m x.1.val y))
      (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans
      (scale (h m u hu hu1 x.1.val).2 (Real.rpow_nonneg hu.le _))

structure StageBoxes (d m j : ℕ) (g H : ℝ) (S : Finset (Torus d m)) where
  cover : S45.TileCover (P := ↥S × Bool) (I := Torus d m) d (level g j m)
    (initial g m * level g j m) H (portDistance S)
  order : Fin cover.count ≃ Block d m (gridCoupling j)
  site : cover.site = fun x => x.1.val
  energy : cover.energy = gradientEnergy (nnGraph d m)
  tile : ∀ i x, x ∈ cover.tile i ↔ x.1.val ∈ startBox m (gridCoupling j) (order i).val
  shell : S45.ShellBounds d H (portDistance S)
  positive : 0 < level g j m
  unit : level g j m ≤ 1
  large : 1 ≤ H

namespace StageBoxes
variable (B : StageBoxes d m j g H S)

theorem exists_of_large (d : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H ≥ K, ∀ {g : ℝ} {j m : ℕ}, 0 < g → g ≤ 1 →
      1 ≤ startDepth g → startDepth g ≤ j → j ≤ m →
      ∀ S : Finset (Torus d m), Nonempty (StageBoxes d m j g H S) := by
  obtain ⟨K,hK,h⟩ := Layout.restricted d
  obtain ⟨R,_,hr⟩ := port_shell d
  refine ⟨max K R,hK.trans (le_max_left _ _),?_⟩
  intro H hH g j m hg hs hn hj hm S
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hH
  obtain ⟨hl,hu⟩ := level_bracket hg hs hj hm
  have ht := level_pos hg j m
  have hi := (initial_bracket hg hs (hj.trans hm)).1
  obtain ⟨cov,hsite,hen,e,htile⟩ := h H h₁ (g := gridCoupling j)
    (by rw [gridDepth]; exact hn.trans hj) (by rw [gridDepth]; exact hm)
    ht (by rw [gridDepth]; exact hl) (by rw [gridDepth]; exact hu)
    (ports S) (ports_injective S) _ (mul_pos hi ht)
  exact ⟨⟨cov,e,hsite,hen,htile,hr H h₂ S,ht,level_unit hg hs hj hm (hn.trans hj),hK.trans h₁⟩⟩

/-- Only the false port is deleted at each ordinary site. -/
def slots (i : Fin B.cover.count) : Finset ↥S :=
  Finset.univ.filter fun x => (x,false) ∈ B.cover.tile i

theorem slots_iff (i : Fin B.cover.count) (x : S) :
    x ∈ B.slots i ↔ home (gridCoupling j) x.val = B.order i := by
  simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and, B.tile]
  exact ⟨home_of_mem,fun h => by rw [← h]; exact mem_tile.mpr rfl⟩

theorem port_iff (i : Fin B.cover.count) (x : S) (b : Bool) :
    (x,b) ∈ B.cover.tile i ↔ x ∈ B.slots i := by
  simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and, B.tile]

theorem unique_slot (x : S) : ∃! i, x ∈ B.slots i := by
  refine ⟨B.order.symm (home (gridCoupling j) x.val),?_,fun i hi => B.order.injective ?_⟩
  · exact (B.slots_iff _ _).mpr (B.order.apply_symm_apply _).symm
  · rw [Equiv.apply_symm_apply]
    exact ((B.slots_iff i x).mp hi).symm

theorem inner_count (i : Fin B.cover.count) : (B.cover.inner i).card ≤ B.cover.dim i := by
  have hs : Function.Surjective (B.cover.coords i).alpha.mulVecLin := by
    intro z
    obtain ⟨w,hw,_⟩ := (B.cover.coords i).complete z 0 (by simp [S45.neutral])
    exact ⟨w,hw⟩
  have h := LinearMap.finrank_le_finrank_of_surjective hs
  refine (Finset.card_le_card (B.cover.inside i).2).trans ?_
  simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using h

theorem slot_count (i : Fin B.cover.count) : (B.slots i).card ≤ B.cover.dim i := by
  refine le_trans ?_ (B.inner_count i)
  apply Finset.card_le_card_of_injOn (fun x => (x,false))
  · exact fun x hx => (B.cover.inside i).1 ((B.port_iff i x false).mpr hx)
  · exact fun _ _ _ _ h => congrArg Prod.fst h

theorem sizes (i : Fin B.cover.count) :
    ((B.slots i).card : ℝ) ≤ H * S45.power (level g j m) (-6 * ((2*d : ℕ):ℝ)) ∧
    6 * ((B.cover.inner i).card : ℝ) + 2 * B.cover.dim i ≤
      8 * H * S45.power (level g j m) (-6 * ((2*d : ℕ):ℝ)) := by
  have hh := B.large
  have hpow : S45.power (level g j m) (-6*(d:ℝ)) ≤
      S45.power (level g j m) (-6*((2*d:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge B.positive B.unit
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hdim := (B.cover.dimension i).trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hh))
  refine ⟨(Nat.cast_le.mpr (B.slot_count i)).trans hdim,?_⟩
  have hi : ((B.cover.inner i).card : ℝ) ≤ B.cover.dim i := Nat.cast_le.mpr (B.inner_count i)
  rw [mul_assoc]
  linarith

end StageBoxes
end Anderson.Scheduling.Schedule.Replay
