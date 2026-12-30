import QG.Scalar.Scattering.DatedPackets.FastTensorJet

/-! A common parent-momentum bound for the screened and physical tensor rows
on a fixed annulus of daughter momenta. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields

private theorem fastTensor_annular_factor {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Space3 × Space3),
      ‖z.1‖ ∈ Set.Icc δ R → ‖z.2‖ ∈ Set.Icc δ R → z.1 + z.2 ≠ 0 →
      ∀ {B T : ℝ}, 0 ≤ B →
      let u := rareReturn_splitLeastLeg z
      let v := rareReturn_splitGreatestLeg z
      let q := ‖z.1 + z.2‖
      T ≤ B * v / (u * Real.sqrt u) →
      (q < v / 4 → T ≤ B / Real.sqrt q) →
      T ≤ B * K / Real.sqrt q := by
  let D := (δ / 4) * Real.sqrt (δ / 4)
  let K := max 1 ((2 * R) * Real.sqrt (2 * R) / D)
  refine ⟨K, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro z hz₁ hz₂ hsum B T hB u v q hglobal hsmall
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr (norm_pos_iff.mpr hsum)
  by_cases hq : q < v / 4
  · exact (hsmall hq).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hB (le_max_left _ _)) hsqrt.le)
  · have hδv : δ ≤ v := hz₁.1.trans (le_max_left _ _)
    have hδq : δ / 4 ≤ q :=
      (div_le_div_of_nonneg_right hδv (by norm_num)).trans (le_of_not_gt hq)
    have hδu : δ / 4 ≤ u := le_min (by linarith [hz₁.1])
      (le_min (by linarith [hz₂.1]) hδq)
    have hqR : q ≤ 2 * R := (norm_add_le _ _).trans (by linarith [hz₁.2, hz₂.2])
    have hvR : v ≤ 2 * R :=
      max_le (by linarith [hz₁.2]) (max_le (by linarith [hz₂.2]) hqR)
    have hD : 0 < D := by dsimp [D]; positivity
    have hDu : D ≤ u * Real.sqrt u := by
      exact mul_le_mul hδu (Real.sqrt_le_sqrt hδu) (Real.sqrt_nonneg _)
        ((by positivity : 0 ≤ δ / 4).trans hδu)
    have hbounded : T ≤ B * (2 * R) / D :=
      hglobal.trans (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hvR hB) hD hDu)
    apply (le_div_iff₀ hsqrt).2
    calc
      T * Real.sqrt q ≤ (B * (2 * R) / D) * Real.sqrt (2 * R) :=
        mul_le_mul hbounded (Real.sqrt_le_sqrt hqR) hsqrt.le (by positivity)
      _ = B * ((2 * R) * Real.sqrt (2 * R) / D) := by ring
      _ ≤ B * K := mul_le_mul_of_nonneg_left (le_max_right _ _) hB

/-- The two gap-divided tensor contractions share a uniform bound on the
daughter annulus for all screened parent fibres with tensor entries bounded by two. -/
theorem fastTensor_annular (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Space3 × Space3),
      ‖z.1‖ ∈ Set.Icc δ R → ‖z.2‖ ∈ Set.Icc δ R → z.1 + z.2 ≠ 0 →
      ∀ (w : Fibre), Screen (z.1 + z.2) w → (∀ i j, ‖w (tt i j)‖ ≤ 2) →
      (∀ a b : Component,
        ‖(∑ ij : Axis × Axis,
          rareReturn_tensorTensorScreened c ij.1 ij.2 a b z * w (tt ij.1 ij.2)) /
            (rareSplitGap z : ℂ)‖ ≤ C / Real.sqrt ‖z.1 + z.2‖) ∧
      (∀ i j l m : Axis,
        ‖(∑ rs : Axis × Axis,
          relativeEntry_wickShell_physicalVertex c (tt i j) (tt l m) (tt rs.1 rs.2)
            (wickVertexPlane z) * w (tt rs.1 rs.2)) /
              (rareSplitGap z : ℂ)‖ ≤ C / Real.sqrt ‖z.1 + z.2‖) := by
  obtain ⟨B, hB, hscreened⟩ := fastTensor_price c fastTensor_jet_price
  obtain ⟨P, hP, hphysical⟩ := fastTensor_physical c
  obtain ⟨K, hK, hfactor⟩ := fastTensor_annular_factor hδ hR
  refine ⟨max B P * K, mul_nonneg (hB.trans (le_max_left _ _)) hK, ?_⟩
  intro z hz₁ hz₂ hsum w hw hcoord
  have h₁ : z.1 ≠ 0 := norm_pos_iff.mp (hδ.trans_le hz₁.1)
  have h₂ : z.2 ≠ 0 := norm_pos_iff.mp (hδ.trans_le hz₂.1)
  constructor
  · intro a b
    obtain ⟨hg, hs⟩ := hscreened z h₁ h₂ hsum a b w hw hcoord
    exact (hfactor z hz₁ hz₂ hsum hB hg hs).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left B P) hK) (Real.sqrt_nonneg _))
  · intro i j l m
    obtain ⟨hg, hs⟩ := hphysical z h₁ h₂ hsum i j l m w hw hcoord
    exact (hfactor z hz₁ hz₂ hsum hP hg hs).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right B P) hK) (Real.sqrt_nonneg _))

end QG.Scalar.Scattering
