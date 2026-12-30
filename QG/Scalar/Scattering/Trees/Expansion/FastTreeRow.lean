import QG.Scalar.Scattering.DatedPackets.FastTensorGap
import QG.Scalar.Scattering.DatedPackets.FastShearPrice
import QG.Scalar.Scattering.DatedPackets.FastTensorMerge
import QG.Scalar.Scattering.Clustering.FastScalarSplit

/-! The four kinds of spin entries left by scalar parity in a
three-cubic tree. Prices here are in comoving frequency variables,
before multiplying by filters of modulus at most one. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests Fields
open private tensorScreen_coord_bound from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

inductive FastTreeRow
  | shear (s : Spins 3)
  | tensor (a b d : Axis × Axis)
  | merge (i j : Axis)
  | split (i j : Axis)

namespace FastTreeRow

/-- The tensor row includes projection onto the parent screen. -/
def value (c : Constants) (z : Space3 × Space3) : FastTreeRow → ℂ
  | .shear s => fastShear_uncut c (planeTriple z) s
  | .tensor a b d => fastTensorGap c a b d z
  | .merge i j => relativeEntry_wickShell_physicalVertex c sc sc (tt i j) (wickVertexPlane z) /
      (rareSplitGap z : ℂ)
  | .split i j => relativeEntry_wickShell_physicalVertex c (tt i j) sc sc (wickVertexPlane z) /
      (rareSplitGap z : ℂ)

private theorem shear_least (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ z : Space3 × Space3, z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 →
      ∀ s, ‖fastShear_uncut c (planeTriple z) s‖ ≤ C / Real.sqrt (rareReturn_splitLeastLeg z) := by
  obtain ⟨C,hC,h⟩ := fastShear_price c
  refine ⟨C,hC.le,fun z h₁ h₂ h₃ s => ?_⟩
  have he : planeTriple z 2 = -(z.1+z.2) := by change -z.1-z.2 = _; abel
  have hp : (∑ j, planeTriple z j) = 0 := by
    rw [Fin.sum_univ_three, he]
    exact add_neg_cancel _
  have hn : ∀ j, planeTriple z j ≠ 0 := by
    intro j
    fin_cases j
    · exact h₁
    · exact h₂
    · change planeTriple z 2 ≠ 0
      rw [he, neg_ne_zero]
      exact h₃
  have hl : responseMinRadius (planeTriple z) = rareReturn_splitLeastLeg z := by
    rw [responseMinRadius, he, norm_neg]
    rfl
  rw [← hl]
  exact h _ hn hp s

/-- The largest frequency divided by the smallest to the power 3/2
is a common price, including on nearly collinear configurations. -/
theorem price (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ z : Space3 × Space3, z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 →
      ∀ r : FastTreeRow, ‖r.value c z‖ ≤ C * rareReturn_splitGreatestLeg z /
        (rareReturn_splitLeastLeg z * Real.sqrt (rareReturn_splitLeastLeg z)) := by
  obtain ⟨A,hA,hs⟩ := shear_least c
  obtain ⟨B,_,ht⟩ := fastTensor_physical c
  obtain ⟨D,hD,hm⟩ := fastTensor_physical_merge_price c
  obtain ⟨E,hE,hp⟩ := fastScalar_physical_split_price c
  let C := max (max A B) (max (c.hbar * D) E)
  have hC : 0 ≤ C := hA.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C,hC,fun z h₁ h₂ h₃ r => ?_⟩
  let u := rareReturn_splitLeastLeg z
  let v := rareReturn_splitGreatestLeg z
  have hu : 0 < u := lt_min (norm_pos_iff.mpr h₁)
    (lt_min (norm_pos_iff.mpr h₂) (norm_pos_iff.mpr h₃))
  have hul : u ≤ ‖z.1‖ := min_le_left _ _
  have huq : u ≤ ‖z.1 + z.2‖ := (min_le_right _ _).trans (min_le_right _ _)
  have hvq : ‖z.1 + z.2‖ ≤ v := (le_max_right _ _).trans (le_max_right _ _)
  have huv := huq.trans hvq
  have hv := hu.trans_le huv
  have hbase : C / Real.sqrt u ≤ C * v / (u * Real.sqrt u) := by
    rw [← mul_div_mul_right _ _ hu.ne', mul_comm (Real.sqrt u)]
    gcongr
  cases r with
  | shear s =>
    exact (hs z h₁ h₂ h₃ s).trans ((div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.sqrt_nonneg u)).trans hbase)
  | tensor a b d =>
    have hj := (ht z h₁ h₂ h₃ a.1 a.2 b.1 b.2 _
      (screenCoordinate_screen (tt d.1 d.2) _)
      (fun i j => tensorScreen_coord_bound d.1 d.2 (tt i j) _)).1
    exact hj.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hv.le)
      (mul_nonneg hu.le (Real.sqrt_nonneg _)))
  | merge i j =>
    have hCD : c.hbar * D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact (hm z h₁ h₂ h₃ i j).trans ((div_le_div₀ hC hCD
      (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt huq)).trans hbase)
  | split i j =>
    have hCE : E ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact (hp z h₁ h₂ h₃ i j).2.trans (div_le_div₀
      (mul_nonneg hC hv.le) (mul_le_mul hCE hvq (norm_nonneg _) hC)
      (mul_pos hu (Real.sqrt_pos.mpr hu))
      (mul_le_mul hul (Real.sqrt_le_sqrt hul) (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- For two hard daughters the internal leg is their sum. With
a hard scalar parent and a hard emitted tensor, it is the remaining
scalar. For the shear any leg may be the internal one. -/
def Leaf (δ R q : ℝ) (z : Space3 × Space3) : FastTreeRow → Prop
  | .shear _ => min δ q ≤ rareReturn_splitLeastLeg z
  | .tensor _ _ _ => ‖z.1‖ ∈ Set.Icc δ R ∧ ‖z.2‖ ∈ Set.Icc δ R ∧ q = ‖z.1+z.2‖
  | .merge _ _ => q = ‖z.1+z.2‖
  | .split _ _ => δ ≤ ‖z.1‖ ∧ ‖z.1+z.2‖ ≤ R

theorem leaf_price (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ z : Space3 × Space3, z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 →
      ∀ q > (0 : ℝ), ∀ r : FastTreeRow, r.Leaf δ R q z →
        ‖r.value c z‖ ≤ C * (1 + (Real.sqrt q)⁻¹) := by
  obtain ⟨A,hA,hs⟩ := shear_least c
  obtain ⟨B,hB,ht⟩ := fastTensorGap_annular c hδ hR
  obtain ⟨D,hD,hm⟩ := fastTensor_physical_merge_price c
  obtain ⟨E,hE,hp⟩ := fastScalar_physical_split_price c
  let C := A / Real.sqrt δ + A + B + c.hbar * D + E * R / (δ * Real.sqrt δ)
  have hbar := c.quantum
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun z h₁ h₂ h₃ q hq r h => ?_⟩
  have hconst : C ≤ C * (1 + (Real.sqrt q)⁻¹) :=
    le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity))
  have hpole : C / Real.sqrt q ≤ C * (1 + (Real.sqrt q)⁻¹) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC
  have hd : 0 ≤ A / Real.sqrt δ := by positivity
  have he : 0 ≤ E * R / (δ * Real.sqrt δ) := by positivity
  have hl : 0 ≤ c.hbar * D := by positivity
  cases r with
  | shear s =>
    change min δ q ≤ rareReturn_splitLeastLeg z at h
    have hbase := (hs z h₁ h₂ h₃ s).trans (div_le_div_of_nonneg_left hA
      (Real.sqrt_pos.mpr (lt_min hδ hq)) (Real.sqrt_le_sqrt h))
    rcases le_total δ q with hq' | hq'
    · rw [min_eq_left hq'] at hbase
      exact hbase.trans ((show A / Real.sqrt δ ≤ C by unfold C; linarith).trans hconst)
    · rw [min_eq_right hq'] at hbase
      exact hbase.trans ((div_le_div_of_nonneg_right
        (show A ≤ C by unfold C; linarith) (Real.sqrt_nonneg _)).trans hpole)
  | tensor a b d =>
    obtain ⟨h₄,h₅,rfl⟩ := h
    exact (ht a b d z h₄ h₅ h₃).trans ((div_le_div_of_nonneg_right
      (show B ≤ C by unfold C; linarith) (Real.sqrt_nonneg _)).trans hpole)
  | merge i j =>
    change q = ‖z.1+z.2‖ at h
    subst q
    exact (hm z h₁ h₂ h₃ i j).trans ((div_le_div_of_nonneg_right
      (show c.hbar * D ≤ C by unfold C; linarith) (Real.sqrt_nonneg _)).trans hpole)
  | split i j =>
    change δ ≤ ‖z.1‖ ∧ ‖z.1+z.2‖ ≤ R at h
    exact (hp z h₁ h₂ h₃ i j).2.trans ((div_le_div₀
      (mul_nonneg hE.le hR.le) (mul_le_mul_of_nonneg_left h.2 hE.le)
      (mul_pos hδ (Real.sqrt_pos.mpr hδ))
      (mul_le_mul h.1 (Real.sqrt_le_sqrt h.1) (Real.sqrt_nonneg _) (norm_nonneg _))).trans
      ((show E * R / (δ * Real.sqrt δ) ≤ C by unfold C; linarith).trans hconst))

end FastTreeRow

end QG.Scalar.Scattering
