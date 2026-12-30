import QG.Canonical.BlackHoles.MovingProduct
import Mathlib.Data.Nat.Pairing

/-! A grid in seven coordinates for the original paired moving-cell labels.
Six coordinates encode the mesh index. The last separates dyads and places
all other labels on the negative half of that coordinate. -/

noncomputable section

open QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical

namespace QG.Scalar.Binding.HardCellGrid

private def dyad (i : ℕ) : ℕ := (Nat.unpair (Nat.unpair i).1).1
private def index (i : ℕ) : ℕ := (Nat.unpair (Nat.unpair i).1).2
private def quotient (i : ℕ) : ℕ := (Nat.unpair i).2

private theorem encode_decode (i : ℕ) : Nat.pair (Nat.pair (dyad i) (index i)) (quotient i) = i := by
  simp [dyad, index, quotient, Nat.pair_unpair]

private def count (j : ℕ) : ℕ := 2 * ((2 : ℕ) ^ j) ^ 3
private def mesh (j : ℕ) : ℕ := 2 ^ (j / 2 + 1)

private theorem mesh_pos (j : ℕ) : 0 < (mesh j : ℝ) := by
  unfold mesh
  positivity

private theorem count_le (j : ℕ) : count j ≤ mesh j ^ 6 := by
  calc
    count j = 2 ^ (1 + j * 3) := by
      rw [count, ← pow_mul, pow_add, pow_one]
    _ ≤ 2 ^ ((j / 2 + 1) * 6) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = mesh j ^ 6 := by rw [pow_mul, mesh]

private theorem mesh_real (j : ℕ) : (mesh j : ℝ) = (2 : ℝ) ^ ((j / 2 : ℕ) + 1 : ℕ) := by
  simp [mesh]

private theorem radius_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem radius_rpow (j : ℕ) (t : ℝ) : (r j) ^ t = (2 : ℝ) ^ ((j : ℝ) * t) := by
  exact (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) j t).symm

private theorem mesh_lower (j : ℕ) : (r j) ^ (1 / 2 : ℝ) ≤ (mesh j : ℝ) := by
  rw [radius_rpow, mesh_real, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : j ≤ (j / 2 + 1) * 2 := by omega
  have h' : (j : ℝ) ≤ ((j / 2 : ℕ) + 1 : ℝ) * 2 := by exact_mod_cast h
  linarith

private theorem mesh_upper (j : ℕ) : (mesh j : ℝ) ≤ 2 * (r j) ^ (1 / 2 : ℝ) := by
  rw [radius_rpow, mesh_real, pow_succ, mul_comm _ (2 : ℝ), ← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (j / 2) * 2 ≤ j := by omega
  have h' : ((j / 2 : ℕ) : ℝ) * 2 ≤ (j : ℝ) := by exact_mod_cast h
  linarith

private theorem band_index_lt (a : Cell) (ha : a.band.Nonempty) : a.index < count a.dyad := by
  obtain ⟨η, hη⟩ := ha
  have hLeft : edge a a.index ≤ η := hη.1
  have hRight : η < edge a (a.index + 1) := hη.2
  have hTop : η < 21 * r a.dyad / 10 := hRight.trans_le (min_le_left _ _)
  unfold edge at hLeft
  have hStart := (min_le_iff.mp hLeft).resolve_left (not_le_of_gt hTop)
  have hMesh : (r a.dyad) ^ (-2 : ℝ) = ((r a.dyad) ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (radius_pos a.dyad).le]
    exact congrArg Inv.inv (Real.rpow_natCast (r a.dyad) 2)
  rw [hMesh, ← div_eq_mul_inv] at hStart
  have hFrac : (a.index : ℝ) / (r a.dyad) ^ 2 < 19 * r a.dyad / 10 := by
    linarith
  have hIdx := (div_lt_iff₀ (pow_pos (radius_pos a.dyad) 2)).mp hFrac
  have hPow := pow_pos (radius_pos a.dyad) 3
  have h : (a.index : ℝ) < 2 * (r a.dyad) ^ 3 := by nlinarith
  dsimp only [count]
  rw [r] at h
  exact_mod_cast h

private def Regular (i : ℕ) : Prop := quotient i = 0 ∧ index i < count (dyad i)
private def lane (j : ℕ) : ℝ := (3 / 4 : ℝ) ^ j
private def meshWidth (j : ℕ) : ℝ := 1 / (8 * (mesh j : ℝ))

private theorem lane_pos (j : ℕ) : 0 < lane j := by unfold lane; positivity

private theorem lane_le_one (j : ℕ) : lane j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem lane_anti : Antitone lane :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem radius_invsqrt_le_lane (j : ℕ) : (r j) ^ (-1 / 2 : ℝ) ≤ lane j := by
  have hBase : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3 / 4 := by
    have hSq : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg_one]
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 3 / 4)).mp
    rw [hSq]
    norm_num
  rw [radius_rpow, mul_comm (j : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) hBase j

private theorem meshWidth_pos (j : ℕ) : 0 < meshWidth j := by
  unfold meshWidth
  positivity [mesh_pos j]

private theorem meshWidth_le_lane (j : ℕ) : meshWidth j ≤ lane j / 8 := by
  have hS : 0 < (r j) ^ (1 / 2 : ℝ) := by positivity [radius_pos j]
  calc
    _ ≤ 1 / (8 * (r j) ^ (1 / 2 : ℝ)) := by
      apply one_div_le_one_div_of_le (show 0 < 8 * (r j) ^ (1 / 2 : ℝ) by positivity)
      exact mul_le_mul_of_nonneg_left (mesh_lower j) (by norm_num)
    _ = (r j) ^ (-1 / 2 : ℝ) / 8 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (radius_pos j).le]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (radius_invsqrt_le_lane j) (by norm_num)

private theorem meshWidth_lower (j : ℕ) : (1 / 16 : ℝ) * (r j) ^ (-1 / 2 : ℝ) ≤ meshWidth j := by
  have hS : 0 < (r j) ^ (1 / 2 : ℝ) := by positivity [radius_pos j]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (radius_pos j).le]
  calc
    _ = 1 / (8 * (2 * (r j) ^ (1 / 2 : ℝ))) := by field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (mul_pos (by norm_num) (mesh_pos j))
      (mul_le_mul_of_nonneg_left (mesh_upper j) (by norm_num))

private theorem lane_sep {j k : ℕ} (h : j < k) {u v : ℝ}
    (hu : u ≤ lane j / 8) (hv : v ≤ lane k / 8) : u + v ≤ lane j - lane k := by
  have hk : lane k ≤ lane (j + 1) := lane_anti (Nat.succ_le_of_lt h)
  have hj : lane (j + 1) = lane j * (3 / 4) := pow_succ _ _
  linarith [lane_pos j]

-- The finite equivalence reads the index in base `mesh j` with six digits.
private def digits (j : ℕ) (i : Fin (count j)) : Fin 6 → Fin (mesh j) :=
  finFunctionFinEquiv.symm (Fin.castLE (count_le j) i)

private theorem digits_injective (j : ℕ) : Function.Injective (digits j) := by
  intro a b h
  exact Fin.castLE_injective (count_le j) (finFunctionFinEquiv.symm.injective h)

private def gridCoord (j : ℕ) (i : Fin (count j)) (k : Fin 6) : ℝ :=
  ((digits j i k).val : ℝ) / (mesh j : ℝ)

private theorem gridCoord_nonneg (j : ℕ) (i : Fin (count j)) (k : Fin 6) :
    0 ≤ gridCoord j i k := by unfold gridCoord; positivity [mesh_pos j]

private theorem gridCoord_le_one (j : ℕ) (i : Fin (count j)) (k : Fin 6) :
    gridCoord j i k ≤ 1 := by
  unfold gridCoord
  apply (div_le_iff₀ (mesh_pos j)).mpr
  rw [one_mul]
  exact_mod_cast (digits j i k).isLt.le

private theorem grid_gap {j : ℕ} {i l : Fin (count j)} (h : i ≠ l) :
    ∃ k : Fin 6, 1 / (mesh j : ℝ) ≤ |gridCoord j i k - gridCoord j l k| := by
  have hne : digits j i ≠ digits j l := fun he => h (digits_injective j he)
  have hk : ∃ k : Fin 6, digits j i k ≠ digits j l k := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, ?_⟩
  have hgap : (1 : ℝ) ≤ |((digits j i k).val : ℝ) - ((digits j l k).val : ℝ)| := by
    rcases lt_or_gt_of_ne (fun h => hk (Fin.ext h)) with hin | hln
    · have hi : ((digits j i k).val : ℝ) + 1 ≤ (digits j l k).val := by
        exact_mod_cast (Nat.succ_le_of_lt hin)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hl : ((digits j l k).val : ℝ) + 1 ≤ (digits j i k).val := by
        exact_mod_cast (Nat.succ_le_of_lt hln)
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [gridCoord, gridCoord, div_sub_div_same, abs_div, abs_of_pos (mesh_pos j)]
  exact div_le_div_of_nonneg_right hgap (mesh_pos j).le

/-- The seven physical length coordinates assigned to any original label. -/
def center (i : ℕ) : Fin 7 → ℝ :=
  if hi : Regular i then
    Fin.lastCases (lane (dyad i)) (gridCoord (dyad i) ⟨index i, hi.2⟩)
  else
    Fin.lastCases (-lane i) (fun _ => 0)

/-- The radius in each coordinate of the disjoint length grid. -/
def width (i : ℕ) : ℝ :=
  if Regular i then meshWidth (dyad i) else lane i / 8

theorem width_pos (i : ℕ) : 0 < width i := by
  by_cases hi : Regular i
  · simpa [width, hi] using meshWidth_pos (dyad i)
  · simp only [width, hi, ite_false]
    exact div_pos (lane_pos i) (by norm_num)

theorem width_le_one (i : ℕ) : width i ≤ 1 := by
  by_cases hi : Regular i
  · rw [width, ite_eq_left hi]
    linarith [meshWidth_le_lane (dyad i), lane_le_one (dyad i)]
  · rw [width, ite_eq_right hi]
    linarith [lane_le_one i]

theorem center_abs_le_one (i : ℕ) (k : Fin 7) : |center i k| ≤ 1 := by
  refine Fin.lastCases ?_ (fun k => ?_) k
  · by_cases hi : Regular i
    · rw [center, dite_eq_left hi, Fin.lastCases_last, abs_of_pos (lane_pos (dyad i))]
      exact lane_le_one (dyad i)
    · rw [center, dite_eq_right hi, Fin.lastCases_last, abs_neg, abs_of_pos (lane_pos i)]
      exact lane_le_one i
  · by_cases hi : Regular i
    · have h := gridCoord_nonneg (dyad i) ⟨index i, hi.2⟩ k
      simpa [center, hi, abs_of_nonneg h] using gridCoord_le_one (dyad i) ⟨index i, hi.2⟩ k
    · simp [center, hi]

private theorem regular_center (i : ℕ) (hi : Regular i) (j : ℕ) (h : dyad i = j) (k : Fin 6) :
    center i k.castSucc = gridCoord j ⟨index i, h ▸ hi.2⟩ k := by
  subst j
  simp [center, hi]

private theorem sep_last_of_regular {i j : ℕ} (hi : Regular i) (hj : Regular j)
    (h : dyad i < dyad j) :
    width i + width j ≤ |center i (Fin.last 6) - center j (Fin.last 6)| := by
  rw [width, ite_eq_left hi, width, ite_eq_left hj]
  simp only [center, dite_eq_left hi, dite_eq_left hj, Fin.lastCases_last]
  exact (lane_sep h (meshWidth_le_lane _) (meshWidth_le_lane _)).trans (le_abs_self _)

private theorem sep_last_of_fallback {i j : ℕ} (hi : ¬ Regular i) (hj : ¬ Regular j)
    (h : i < j) :
    width i + width j ≤ |center i (Fin.last 6) - center j (Fin.last 6)| := by
  rw [width, ite_eq_right hi, width, ite_eq_right hj]
  simp only [center, dite_eq_right hi, dite_eq_right hj, Fin.lastCases_last]
  apply (lane_sep h le_rfl le_rfl).trans
  linarith [neg_le_abs (-lane i - -lane j)]

private theorem sep_last_of_mixed {i j : ℕ} (hi : Regular i) (hj : ¬ Regular j) :
    width i + width j ≤ |center i (Fin.last 6) - center j (Fin.last 6)| := by
  rw [width, ite_eq_left hi, width, ite_eq_right hj]
  simp only [center, dite_eq_left hi, dite_eq_right hj, Fin.lastCases_last]
  apply le_trans _ (le_abs_self _)
  linarith [meshWidth_le_lane (dyad i), lane_pos (dyad i), lane_pos j]

/-- Two distinct labels are separated by the sum of their widths in at
least one of the seven length coordinates. -/
theorem separated {i j : ℕ} (hne : i ≠ j) :
    ∃ k : Fin 7, width i + width j ≤ |center i k - center j k| := by
  by_cases hi : Regular i <;> by_cases hj : Regular j
  · rcases lt_trichotomy (dyad i) (dyad j) with h | h | h
    · exact ⟨Fin.last 6, sep_last_of_regular hi hj h⟩
    · have hn : index i ≠ index j := by
        intro he
        apply hne
        rw [← encode_decode i, ← encode_decode j, h, he, hi.1, hj.1]
      let a : Fin (count (dyad i)) := ⟨index i, hi.2⟩
      let b : Fin (count (dyad i)) := ⟨index j, h.symm ▸ hj.2⟩
      obtain ⟨k, hk⟩ := grid_gap (i := a) (l := b) (fun he => hn (congrArg Fin.val he))
      refine ⟨k.castSucc, ?_⟩
      rw [regular_center i hi (dyad i) rfl, regular_center j hj (dyad i) h.symm,
        width, ite_eq_left hi, width, ite_eq_left hj, congrArg meshWidth h.symm]
      apply le_trans _ hk
      unfold meshWidth
      rw [show (1 : ℝ) / (8 * (mesh (dyad i) : ℝ)) =
        (1 / 8 : ℝ) / (mesh (dyad i) : ℝ) by rw [div_div]]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (mesh_pos _).le
    · refine ⟨Fin.last 6, ?_⟩
      simpa only [add_comm (width i), abs_sub_comm (center i _)] using sep_last_of_regular hj hi h
  · exact ⟨Fin.last 6, sep_last_of_mixed hi hj⟩
  · refine ⟨Fin.last 6, ?_⟩
    simpa only [add_comm (width i), abs_sub_comm (center i _)] using sep_last_of_mixed hj hi
  · rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨Fin.last 6, sep_last_of_fallback hi hj h⟩
    · refine ⟨Fin.last 6, ?_⟩
      simpa only [add_comm (width i), abs_sub_comm (center i _)] using sep_last_of_fallback hj hi h

/-- The quotient-zero label of any nonempty cell receives at least the
fixed half-power width, including the last clipped band. -/
theorem width_lower (a : Cell) (ha : a.band.Nonempty) :
    (1 / 16 : ℝ) * (r a.dyad) ^ (-1 / 2 : ℝ) ≤
      width (Nat.pair (Nat.pair a.dyad a.index) 0) := by
  let i := Nat.pair (Nat.pair a.dyad a.index) 0
  have hd : dyad i = a.dyad := by simp [i, dyad, Nat.unpair_pair]
  have hi : Regular i := by
    exact ⟨by simp [i, quotient], by simpa [i, index, dyad] using band_index_lt a ha⟩
  rw [show Nat.pair (Nat.pair a.dyad a.index) 0 = i from rfl, width, ite_eq_left hi, hd]
  exact meshWidth_lower a.dyad

/-- The lower bound uses one constant for all nonempty moving cells. -/
theorem uniform_lower : ∃ c : ℝ, 0 < c ∧ ∀ a : Cell, a.band.Nonempty →
    c * (r a.dyad) ^ (-1 / 2 : ℝ) ≤ width (Nat.pair (Nat.pair a.dyad a.index) 0) :=
  ⟨1 / 16, by norm_num, width_lower⟩

end QG.Scalar.Binding.HardCellGrid
