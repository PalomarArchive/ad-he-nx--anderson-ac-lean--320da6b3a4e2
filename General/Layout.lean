module

public import General.PortDimension
public import General.SpatialRows

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A cover in the physical torus metric determines the complete
family of preliminary instruments. Both their sizes and their
comparison forms are fixed before any marks are drawn. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep MeasureTheory AndersonAC AndersonAC.S45 OAI.Anderson

variable {d m : ℕ} {H g A : ℝ}

structure Layout (d m : ℕ) (g H : ℝ) where
  boxes : TileCover (P := Torus d m) (I := Torus d m) d (initial g m)
    (initial g m ^ 2) H (S78.physicalDistance d m)
  order : Fin boxes.count ≃ Block d m g
  tile : ∀ i, boxes.tile i = startBox m g (order i).val
  id_site : boxes.site = id

namespace Layout
variable (L : Layout d m g H)

theorem room (hH : 1 ≤ H) (hA : 8 * H * 4^(6*d) ≤ 4*A)
    (hg : 0 < g) (hs : g ≤ 1) (hm : startDepth g ≤ m) (i : Fin L.boxes.count) :
    6 * ((L.boxes.inner i).card : ℝ) + 2 * L.boxes.dim i ≤ 4*A * (width d g : ℝ) := by
  have hh : ((L.boxes.inner i).card : ℝ) ≤ L.boxes.dim i :=
    Nat.cast_le.mpr (inner_count L.boxes i)
  have he := (L.boxes.dimension i).trans (mul_le_mul_of_nonneg_left
    (volume_rate d hg hs hm) (zero_le_one.trans hH))
  calc
    _ ≤ 8 * (L.boxes.dim i : ℝ) := by linarith
    _ ≤ 8 * (H * (4^(6*d) * (width d g : ℝ))) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = 8 * H * 4^(6*d) * (width d g : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

def cover (hH : 1 ≤ H) (hA : 8 * H * 4^(6*d) ≤ 4*A)
    (hg : 0 < g) (hs : g ≤ 1) (hm : startDepth g ≤ m) :
    PortCover d m g H (4*A) where
  dist := S78.physicalDistance d m
  boxes := L.boxes
  order := L.order
  tile := L.tile
  id_site := L.id_site
  energy := fun _ S => spatialEnergy (Subtype.val : S → Torus d m)
    (initial g m ^ 2) L.boxes.energy
  room := L.room hH hA hg hs hm

theorem canonical (hH : 1 ≤ H) (hA : 8 * H * 4^(6*d) ≤ 4*A)
    (hg : 0 < g) (hs : g ≤ 1) (hm : startDepth g ≤ m) :
    (L.cover hH hA hg hs hm).usesSpatial :=
  ⟨cover_energy L.boxes (zero_lt_one.trans_le hH),fun _ _ => rfl⟩

end Layout

theorem choose_capacity (d : ℕ) (H A₀ : ℝ) :
    ∃ B, A₀ ≤ B ∧ ∀ A ≥ B, H^2 * (2*A₀^2) ≤ 4*A ∧ 2*H ≤ 4*A ∧
      8 * H * 4^(6*d) ≤ 4*A := by
  let B := max A₀ (max 0 (max (H^2 * (2*A₀^2)) (max (2*H) (8*H*4^(6*d)))))
  refine ⟨B,le_max_left _ _,?_⟩
  intro A h
  simp only [B,max_le_iff] at h
  exact ⟨by linarith [h.2.1,h.2.2.1],by linarith [h.2.1,h.2.2.2.1],
    by linarith [h.2.1,h.2.2.2.2]⟩

end Anderson.Scheduling
