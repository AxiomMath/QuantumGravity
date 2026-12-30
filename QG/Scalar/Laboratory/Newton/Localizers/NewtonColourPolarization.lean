import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy

/-! Weighted imaginary forms under the two registered energy placements. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow
open Scattering.RadialRegistration (base)
open private narrowSquare_borel narrowSquare_selfAdjoint wide_selfAdjoint
  narrowSquare_norm_le_projection wide_norm_le_one from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private colour_weight_bb from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem energy_multiplier_commute (E : Spectrum completedHilbert)
    {f g : ℝ → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g)
    (u : completedHilbert.E) : E.bounded f (E.bounded g u) = E.bounded g (E.bounded f u) := by
  rw [boundedMul E hf hg, boundedMul E hg hf, mul_comm]

/-- The half-sum of the two registered placements preserves the diagonal
imaginary form bound on any measurable energy support and finite count. -/
theorem newton_colour_polarized_of_bounded (c : Constants) (s : Schedule) (j n : ℕ)
    (R : Op completedHilbert) {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    {I : Set ℝ} (hI : MeasurableSet I) {M : ℝ}
    (hR : let E : Spectrum completedHilbert := (base c).F.energy
          let W := E.bounded f
          ∀ u : completedHilbert.E, E.P I u = u → finiteCount (base c) n u →
            |(⟪W u, W (R u)⟫_ℂ).im| ≤ M * ‖W u‖^2)
    {v : completedHilbert.E} (hv : (base c).F.energy.P I v = v)
    (hCount : finiteCount (base c) n v) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let W := E.bounded f
    |(⟪W v, W (polarized c s j R v)⟫_ℂ).im| ≤ M * ‖W v‖^2 := by
  intro E W
  by_cases hZero : ‖W v‖ = 0
  · simp [norm_eq_zero.mp hZero]
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hR v hv hCount))
    (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)) _)
  let g : ℝ → ℂ := fun e => narrow c s j e * narrow c s j e
  let k : ℝ → ℂ := wide c j
  let N := E.bounded g
  let V := E.bounded k
  let a := N v
  let b := V v
  let F (u : completedHilbert.E) := (⟪W u, W (R u)⟫_ℂ).im
  have hg : IsBoundedBorel g := narrowSquare_borel c s j
  have hk : IsBoundedBorel k := wide_borel c j
  have hEnergy {l : ℝ → ℂ} (hl : IsBoundedBorel l) :
      E.P I (E.bounded l v) = E.bounded l v := by
    calc
      _ = E.bounded l (E.P I v) := by
        rw [← boundedInd E hI]
        exact energy_multiplier_commute E (indBB hI) hl v
      _ = _ := by rw [show E.P I v = v from hv]
  have haE : E.P I a = a := hEnergy hg
  have hbE : E.P I b = b := hEnergy hk
  have haN : finiteCount (base c) n a := outer_energy_multiplier_finiteCount hg hCount
  have hbN : finiteCount (base c) n b := outer_energy_multiplier_finiteCount hk hCount
  let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hPlus : |F (a+b)| ≤ M * ‖W (a+b)‖^2 :=
    hR (a+b) (by rw [map_add, haE, hbE])
      (show P (a+b) = a+b by rw [map_add, show P a = a from haN, show P b = b from hbN])
  have hMinus : |F (a-b)| ≤ M * ‖W (a-b)‖^2 :=
    hR (a-b) (by rw [map_sub, haE, hbE])
      (show P (a-b) = a-b by rw [map_sub, show P a = a from haN, show P b = b from hbN])
  have hMove {l : ℝ → ℂ} (hl : IsBoundedBorel l) (hSelf : IsSelfAdjoint (E.bounded l))
      (u z : completedHilbert.E) : ⟪W u, W (E.bounded l z)⟫_ℂ = ⟪W (E.bounded l u), W z⟫_ℂ := by
    change ⟪W u, E.bounded f (E.bounded l z)⟫_ℂ = ⟪E.bounded f (E.bounded l u), W z⟫_ℂ
    rw [energy_multiplier_commute E hf hl z, ← (E.bounded l).adjoint_inner_left,
      hSelf.adjoint_eq, ← energy_multiplier_commute E hf hl u]
  have hIdentity : (⟪W v, W (polarized c s j R v)⟫_ℂ).im = (F (a+b) - F (a-b)) / 4 := by
    have hRow : polarized c s j R v = (1 / 2 : ℂ) • (N (R b) + V (R a)) :=
      polarized_apply c s j R v
    rw [hRow, map_smul, map_add, inner_smul_right, inner_add_right,
      hMove hg (narrowSquare_selfAdjoint c s j) v (R b), hMove hk (wide_selfAdjoint c j) v (R a)]
    simp only [F, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Complex.add_im, Complex.sub_im, Complex.mul_im]
    norm_num
    ring
  have haNorm : ‖W a‖ ≤ ‖W v‖ := by
    change ‖E.bounded f (E.bounded g v)‖ ≤ ‖W v‖
    rw [energy_multiplier_commute E hf hg v]
    exact (narrowSquare_norm_le_projection c s j (W v)).trans
      ((fromSpectral E).contract measurableSet_Ioo (W v))
  have hbNorm : ‖W b‖ ≤ ‖W v‖ := by
    change ‖E.bounded f (E.bounded k v)‖ ≤ ‖W v‖
    rw [energy_multiplier_commute E hf hk v]
    simpa only [one_mul] using
      (E.bounded k).le_of_opNorm_le (boundedNorm E hk zero_le_one (wide_norm_le_one c j)) (W v)
  have hPar : ‖W (a+b)‖^2 + ‖W (a-b)‖^2 = 2 * (‖W a‖^2 + ‖W b‖^2) := by
    rw [map_add, map_sub]
    exact parallelogram_law_with_norm ℂ _ _
  calc
    _ = |F (a+b) - F (a-b)| / 4 := by rw [hIdentity, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ (|F (a+b)| + |F (a-b)|) / 4 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (F (a+b)) (-F (a-b))
    _ ≤ (M * ‖W (a+b)‖^2 + M * ‖W (a-b)‖^2) / 4 :=
      div_le_div_of_nonneg_right (add_le_add hPlus hMinus) (by norm_num)
    _ = M * (‖W a‖^2 + ‖W b‖^2) / 2 := by rw [← mul_add, hPar]; ring
    _ ≤ M * ‖W v‖^2 := by
      have hSq := add_le_add (pow_le_pow_left₀ (norm_nonneg _) haNorm 2)
        (pow_le_pow_left₀ (norm_nonneg _) hbNorm 2)
      have h := mul_le_mul_of_nonneg_left hSq hM
      linarith only [h]

/-- Specialization to the clipped Newton weight on the physical energy band. -/
theorem newton_colour_polarized (c : Constants) (s : Schedule) (j n : ℕ)
    (R : Op completedHilbert) {d σ M : ℝ} (hd : 0 < d)
    (hR : let E : Spectrum completedHilbert := (base c).F.energy
          let W := E.bounded (newtonColourWeight d σ)
          ∀ u : completedHilbert.E, E.P (Icc (d/4) (4*d)) u = u → finiteCount (base c) n u →
            |(⟪W u, W (R u)⟫_ℂ).im| ≤ M * ‖W u‖^2)
    {v : completedHilbert.E} (hv : (base c).F.energy.P (Icc (d/4) (4*d)) v = v)
    (hCount : finiteCount (base c) n v) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let W := E.bounded (newtonColourWeight d σ)
    |(⟪W v, W (polarized c s j R v)⟫_ℂ).im| ≤ M * ‖W v‖^2 :=
  newton_colour_polarized_of_bounded c s j n R (colour_weight_bb hd σ) measurableSet_Icc hR hv hCount

end QG.Scalar.Laboratory
