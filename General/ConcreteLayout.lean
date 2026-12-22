module

public import General.Layout
public import AndersonAC.AgentS78.Construction.TileCoverMulti
public import AndersonAC.AgentS78.Construction.TorusKernel
public import AndersonAC.AgentS78.Construction.GridPoincare

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
## A deterministic one-port layout for the preliminary deletion sweep

The starting blocks have side `4^(6*n)`. They can be smaller than the required
buffer `t^(-6)`. We group exactly `4^6` blocks along each axis and use the
larger cubes of Yao Xu's torus tiling for the local coordinates. Subdividing
its tile, while keeping the parent cube and cutoff for each child, multiplies
the outer overlap by at most `(4^6)^d`. Neither the random order of the
starting blocks nor their tag tests change.
-/
noncomputable section
namespace Anderson.Scheduling.Layout
open AndersonAC AndersonAC.S78 AndersonAC.AgentS78 Split

variable {d m M : ℕ} {g : ℝ}

/-- The absolute scale gap between a starting block and its parent. -/
private def ratio : ℕ := 4^6

private theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

private def side (g : ℝ) : ℕ := 4^(6*startDepth g) * ratio

private theorem side_eq (g : ℝ) : side g = 4^((startDepth g+1)*6) := by
  rw [side,ratio,← pow_add]
  exact congrArg (fun n : ℕ => 4^n) (by ring)

/-- There are enough parent cubes even in the smallest allowed torus. -/
private theorem parents (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m) :
    ∃ M : ℕ, OAI.Anderson.sideLength m = M * side g ∧ 5 ≤ M := by
  refine ⟨4^(20*m-(startDepth g+1)*6),?_,?_⟩
  · rw [OAI.Anderson.sideLength,side_eq,← pow_add,Nat.sub_add_cancel (by omega)]
  · exact le_trans (by norm_num : 5 ≤ (4:ℕ)^2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem side_bounds {t : ℝ} (ht : 0 < t)
    (hl : (4:ℝ) ^ startDepth g / 2 ≤ t⁻¹) (hu : t⁻¹ < (4:ℝ) ^ (startDepth g+1)) :
    S45.power t (-6) ≤ (side g : ℝ) ∧ (side g : ℝ) ≤ 8^6 * S45.power t (-6) := by
  have he : S45.power t (-6) = t⁻¹ ^ (6:ℕ) := by
    change t^(-6:ℝ) = _
    rw [Real.rpow_neg ht.le,inv_pow]
    norm_num
  rw [he,side_eq]
  push_cast
  rw [pow_mul]
  constructor
  · exact pow_le_pow_left₀ (by positivity) hu.le _
  · rw [← mul_pow,pow_succ (4:ℝ) (startDepth g)]
    exact pow_le_pow_left₀ (by positivity : 0 ≤ (4:ℝ)^startDepth g * 4)
      (by linarith : (4:ℝ)^startDepth g * 4 ≤ 8 * t⁻¹) 6

/-- Each child has a unique coarse index. The vector of remainders distinguishes
all children of a fixed parent, including tiles at the wrap-around. -/
private theorem parent_indices {t A B ℓ Pc : ℝ}
    (h : TilingAxioms (multiTiling (d := d) (m := m) M (side g)) t A B ℓ Pc) :
    ∃ f : Block d m g → Fin (M^d), ∃ r : Block d m g → Fin d → Fin ratio,
      Function.Injective (fun j => (f j,r j)) ∧
      ∀ j, startBox m g j.val ⊆ (multiTiling (m := m) M (side g)).tile (f j) := by
  have hw (j : Block d m g) : ∃ T : Fin (M^d), ∀ k, j.val k / ratio = gOf T k := by
    obtain ⟨x,hx⟩ := block_nonempty j
    obtain ⟨T,ht,_⟩ := h.partition x
    have hj : label (4^(6*startDepth g)) x = j.val := mem_tile.mp hx
    refine ⟨T,fun k => ?_⟩
    rw [← hj,label,Nat.div_div_eq_div_mul]
    exact (Finset.mem_filter.mp ht).2 k
  choose f hf using hw
  let r (j : Block d m g) (k : Fin d) : Fin ratio := ⟨j.val k % ratio,Nat.mod_lt _ ratio_pos⟩
  refine ⟨f,r,?_,?_⟩
  · intro j l he
    have hc : f j = f l := congrArg Prod.fst he
    have hr : r j = r l := congrArg Prod.snd he
    apply Subtype.ext
    funext k
    have hq : j.val k / ratio = l.val k / ratio := by rw [hf,hf,hc]
    have hrem : j.val k % ratio = l.val k % ratio :=
      congrArg Fin.val (congrFun hr k)
    calc
      j.val k = j.val k % ratio + ratio * (j.val k / ratio) := (Nat.mod_add_div _ _).symm
      _ = l.val k := by rw [hrem,hq,Nat.mod_add_div]
  · intro j x hx
    have hj : label (4^(6*startDepth g)) x = j.val := mem_tile.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k => ?_⟩
    change (x k).val / (4^(6*startDepth g) * ratio) = gOf (f j) k
    rw [← Nat.div_div_eq_div_mul,← hf,← hj]
    rfl

private theorem overlap_bound {n N : ℕ} (f : Fin n → Fin N)
    (r : Fin n → Fin d → Fin ratio) (hin : Function.Injective (fun j => (f j,r j)))
    (Q : Fin N → Finset (Torus d m)) (x : Torus d m) {A : ℝ}
    (ha : ((Finset.univ.filter fun T => x ∈ Q T).card : ℝ) ≤ A) :
    ((Finset.univ.filter fun j => x ∈ Q (f j)).card : ℝ) ≤ A * (ratio : ℝ)^d := by
  let I := Finset.univ.filter fun j => x ∈ Q (f j)
  let J := Finset.univ.filter fun T => x ∈ Q T
  have hcard : I.card ≤ (J ×ˢ (Finset.univ : Finset (Fin d → Fin ratio))).card := by
    apply Finset.card_le_card_of_injOn (fun j => (f j,r j)) _ hin.injOn
    intro j hj
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hcard
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (ratio:ℝ)^d))
  exact_mod_cast hcard

private def children (g : ℝ) (τ : TorusTiling d m)
    (f : Block d m g → Fin τ.count) : TorusTiling d m where
  count := Fintype.card (Block d m g)
  tile i := startBox m g ((Fintype.equivFin (Block d m g)).symm i).val
  inner i := τ.inner (f ((Fintype.equivFin _).symm i))
  outer i := τ.outer (f ((Fintype.equivFin _).symm i))
  cutoff i := τ.cutoff (f ((Fintype.equivFin _).symm i))

/-- Subdivide the tiles only. The cutoff and Poincaré bounds are inherited
unchanged and the separation bound can only improve. -/
private theorem children_bounds {t A B ℓ Pc : ℝ} {τ : TorusTiling d m}
    (h : TilingAxioms τ t A B ℓ Pc)
    (f : Block d m g → Fin τ.count) (r : Block d m g → Fin d → Fin ratio)
    (hin : Function.Injective (fun j => (f j,r j)))
    (hsub : ∀ j, startBox m g j.val ⊆ τ.tile (f j)) :
    TilingAxioms (children g τ f) t (A * (ratio:ℝ)^d) B ℓ Pc := by
  let e := (Fintype.equivFin (Block d m g)).symm
  refine
    { partition := ?_
      tile_inner := fun i => (hsub (e i)).trans (h.tile_inner _)
      inner_outer := fun i => h.inner_outer (f (e i))
      outer_nonempty := fun i => h.outer_nonempty (f (e i))
      buffer := fun i x hx => h.buffer (f (e i)) x (hsub _ hx)
      overlap := ?_
      outer_card := fun i => h.outer_card (f (e i))
      cutoff_nonneg := fun i => h.cutoff_nonneg (f (e i))
      cutoff_le_one := fun i => h.cutoff_le_one (f (e i))
      cutoff_one := fun i => h.cutoff_one (f (e i))
      cutoff_zero := fun i => h.cutoff_zero (f (e i))
      lip := fun i => h.lip (f (e i))
      poincare := fun i => h.poincare (f (e i))
      ell_nonneg := h.ell_nonneg
      pc_nonneg := h.pc_nonneg
      lip_pc := ?_ }
  · intro x
    refine ⟨e.symm (home g x),?_,fun i hi => e.injective ?_⟩
    · change x ∈ startBox m g (e (e.symm (home g x))).val
      rw [Equiv.apply_symm_apply]
      exact mem_tile.mpr rfl
    · rw [Equiv.apply_symm_apply]
      exact (home_of_mem (j := e i) hi).symm
  · intro x
    exact overlap_bound (fun i => f (e i)) (fun i => r (e i))
      (hin.comp e.injective) τ.outer x (h.overlap x)
  · have hA : 0 ≤ A := le_trans (Nat.cast_nonneg _) (h.overlap 0)
    have hr : (1:ℝ) ≤ ratio := by exact_mod_cast ratio_pos
    exact h.lip_pc.trans (le_mul_of_one_le_right hA (one_le_pow₀ hr))

private theorem volume_bound {t : ℝ} (ht : 0 < t) (hside : (side g : ℝ) ≤ 8^6 * S45.power t (-6))
    {H : ℝ} (hh : 3 * (5 * 8^6:ℝ)^d ≤ H) :
    3 * (((5 * side g : ℕ):ℝ)^d) ≤ H * S45.power t (-6*(d:ℝ)) := by
  have he : S45.power t (-6*(d:ℝ)) = S45.power t (-6) ^ d := by
    change t^((-6:ℝ)*(d:ℝ)) = (t^(-6:ℝ))^d
    rw [Real.rpow_mul ht.le,Real.rpow_natCast]
  rw [he]
  have hl : ((5 * side g : ℕ):ℝ) ≤ 5 * 8^6 * S45.power t (-6) := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hside (by norm_num)
  have hpow := pow_le_pow_left₀ (by positivity) hl d
  rw [mul_pow (5 * 8^6:ℝ)] at hpow
  refine (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg (Real.rpow_nonneg ht.le _) _)

/-- Use any injective subfamily of the two ports per site. The common
physical tile indexing is fixed before the subfamily is chosen. -/
theorem restricted (d : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H ≥ K, ∀ {g : ℝ} {m : ℕ} {t : ℝ},
      1 ≤ startDepth g → startDepth g ≤ m → 0 < t →
      (4:ℝ) ^ startDepth g / 2 ≤ t⁻¹ → t⁻¹ < (4:ℝ) ^ (startDepth g+1) →
      ∀ {P : Type} [Fintype P] [DecidableEq P] (ι : P → Port d m), Function.Injective ι →
      ∀ b : ℝ, 0 < b →
      ∃ cov : S45.TileCover (P := P) (I := Torus d m) d t b H (pullDist ι),
        cov.site = (fun x => (ι x).1) ∧ cov.energy = gradientEnergy (nnGraph d m) ∧
        ∃ order : Fin cov.count ≃ Block d m g, ∀ i x,
          x ∈ cov.tile i ↔ (ι x).1 ∈ startBox m g (order i).val := by
  obtain ⟨Cs, hs, hsh⟩ := torusShell_proof d
  obtain ⟨Ck, hk, hker⟩ := torusKernel_proof d
  let A := (5^d + 50 * (d:ℝ)) * (ratio:ℝ)^d
  let K := max 1 (max A (max (2 + 4*d*A) (max (3 * (5*8^6:ℝ)^d) (8*Cs + 4*Ck))))
  refine ⟨K,le_max_left _ _,?_⟩
  intro H hH g m t hn hm ht hl hu P _ _ ι hi b hb
  have hside := side_bounds ht hl hu
  simp only [K,max_le_iff] at hH
  obtain ⟨M,hM,h5⟩ := parents hn hm
  have hL : 0 < side g := by rw [side_eq]; positivity
  have hτ := multi_axioms (d := d) (m := m) M (side g) hM hL h5
    gridPoincare_proof torusMetric_proof t hside.1
  obtain ⟨f,r,hin,hsub⟩ := parent_indices hτ
  have hchild := children_bounds hτ f r hin hsub
  obtain ⟨cov,hsite,hen,e,htile,_,_⟩ := hchild.exists_cover
    (torusConnected_proof d m) (fun u hu hu1 x => (hsh m u hu hu1 x).1) (hker m)
    hH.2.1 hH.2.2.1 (volume_bound ht hside.2 hH.2.2.2.1)
    hH.2.2.2.2 hs.le hk.le ι hi b hb
  exact ⟨cov,hsite,hen,e.trans (Fintype.equivFin (Block d m g)).symm,htile⟩

/-- The deterministic layout uses the physical torus gradient as its energy,
uniformly for sufficiently large cover constants. No probability hypothesis
or choice of reference resolvent enters the construction. -/
theorem exists_of_large (d : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H ≥ K, ∀ {g : ℝ} {m : ℕ}, 0 < g → g ≤ 1 →
      1 ≤ startDepth g → startDepth g ≤ m →
      ∃ L : Layout d m g H, L.boxes.energy = gradientEnergy (nnGraph d m) := by
  obtain ⟨K,hK,h⟩ := restricted d
  refine ⟨K,hK,?_⟩
  intro H hH g m hg hs hn hm
  let ι (x : Torus d m) : Port d m := (x,false)
  have hi : Function.Injective ι := fun _ _ he => congrArg Prod.fst he
  obtain ⟨ht,hl,hu⟩ := initial_bracket hg hs hm
  obtain ⟨cov,hsite,hen,e,htile⟩ := h H hH hn hm ht hl hu ι hi (initial g m ^ 2) (by positivity)
  refine ⟨⟨cov,e,?_,hsite⟩,hen⟩
  exact fun i => Finset.ext (htile i)

end Anderson.Scheduling.Layout
