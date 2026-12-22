module

public import General.PortForms
public import General.PortTransfer
public import General.Survivors

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A single comparison on the initial torus supplies both local
extension estimates and the direct energy bound. The row estimate is
kept separate from these three deterministic inequalities. -/
noncomputable section
namespace Anderson.Scheduling.PortCover
open Matrix Sweep Split OAI.Anderson AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {g H C A : ℝ} (G : PortCover d m g H C)

def usesSpatial : Prop :=
  (∀ v, 0 ≤ G.boxes.energy v) ∧
  ∀ j L, G.energy j L = spatialEnergy (Subtype.val : L → Torus d m)
    (initial g m ^ 2) G.boxes.energy

theorem whole_extension (D : Data (Torus d m)) (he : D.t = initial g m)
    (hH : 0 < H) (hu : G.usesSpatial) (hc : G.Comparable D)
    (j : Fin G.boxes.count) (x : Fin (G.boxes.dim j) → ℝ) :
    qform (D.initialState.D D.t) ((G.boxes.coords j).B *ᵥ x) ≤ H^2 * l2sq x := by
  obtain ⟨α,v,h,h'⟩ := G.boxes.local_split j x
  have ht : 0 < initial g m := he ▸ D.ht
  have hw := (spatial_upper G.boxes.site (sq_pos_of_pos ht) hu.1 _ α v h).trans h'
  rw [sq H,mul_assoc H H]
  exact (hc _).2.trans (mul_le_mul_of_nonneg_left hw hH.le)

theorem extension_load (D : Data (Torus d m)) (he : D.t = initial g m) (ht : D.t ≤ 1)
    (ha : 1 ≤ A) (hH : 0 < H) (hk : H^2 * (2*A^2) ≤ C)
    (h : D.Initial A (Data.lattice d m) (Data.coarse d m D.t))
    (hu : G.usesSpatial) (hc : G.Comparable D) (j : Fin G.boxes.count)
    (L : Finset (Torus d m)) (y : L → ℝ) (hy : neutral y) :
    l2sq (((G.boxes.coords j).B.submatrix (Subtype.val : L → Torus d m) id)ᵀ *ᵥ y) ≤
      C * pull L (Data.coarse d m (initial g m)) y := by
  have hm := G.whole_extension D he hH hu hc j
  have hb := from_extension _ h.kernel (sq_pos_of_pos hH) hm _ (load_neutral hy)
  have hz : 0 ≤ Data.coarse d m D.t (zeroLoad L y) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg D.ht.le
      (Data.lattice_nonneg _))
  have hd := h.dual_coarse ha ht _ (load_neutral hy)
  rw [submatrix_load]
  have hx := mul_le_mul_of_nonneg_right hk hz
  rw [he] at hx
  exact hb.trans ((mul_le_mul_of_nonneg_left hd (sq_nonneg H)).trans
    (by rw [← mul_assoc,he]; exact hx))

theorem local_from_row (D : Data (Torus d m)) (he : D.t = initial g m) (ht : D.t ≤ 1)
    (ha : 1 ≤ A) (hH : 0 < H) (hk : H^2 * (2*A^2) ≤ C) (hC : 2*H ≤ C)
    (h : D.Initial A (Data.lattice d m) (Data.coarse d m D.t))
    (hu : G.usesSpatial) (hc : G.Comparable D) (j : Block d m g)
    (L : Finset (Torus d m))
    (hs : D.SurvivorControl A L)
    (heps : power D.t (S45.delta / 10) ≤ 1/2)
    (hr : rowNorm (((D.live L).state D.r).P D.t) ≤ C * logFactor D.t) :
    (G.monitors j).localData L ((D.live L).state D.r) := by
  have hpos : 0 < initial g m := he ▸ D.ht
  have hb := sq_pos_of_pos hpos
  have hp := hu.1
  have hcmp := hc
  unfold Comparable at hcmp
  rw [G.id_site] at hcmp
  let i := G.order.symm j
  refine ⟨by rwa [← he],?_,?_,G.extension_load D he ht ha hH hk h hu hc i L⟩
  · intro x
    change qform _ x ≤ C * G.energy j L x
    rw [hu.2 j L]
    have hform := hs.2.2.1
    have hu' := form_on_live h.kernel hform ⟨Real.rpow_nonneg D.ht.le _,heps⟩
      hb hH hp hcmp x
    have hz := le_trans (hform.1.2.1 x) hu'
    have hnn := nonneg_of_mul_nonneg_right hz (by positivity : 0 < 2*H)
    rw [he] at hu'
    exact hu'.trans (mul_le_mul_of_nonneg_right hC hnn)
  · intro y
    change G.energy j L _ ≤ _
    rw [hu.2 j L]
    exact (form_on_extension G.boxes G.id_site hb hp i L y).trans
      (mul_le_mul_of_nonneg_right (by linarith : H ≤ C)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Anderson.Scheduling.PortCover
