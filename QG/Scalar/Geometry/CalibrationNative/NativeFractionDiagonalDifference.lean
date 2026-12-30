import QG.Scalar.Geometry.CalibrationNative.NativeFractionExactDiagonal

/-! Subtracting the uncapped translated integral from the exact coherent diagonal. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.NativeFractionExactDiagonal

open ScalarModel BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields NativeCountPair NativeTranslatedPairFit
open NativeFractionPairOperator NativeFractionSurvivorJets NativePlaneLocality NativeProbeRegularity

variable {H : Hilbert} {hbar : ℝ}

private theorem integrable_weighted_diagonal (U : Space3 → Unitary H H)
    (hU : ∀ v, Continuous fun y => U y v) (P M : Op H) (u : H.E) (L : ℝ)
    {W : Space3 → ℝ} (hW : Integrable W) :
    Integrable (fun y : Space3 => W y * (ev (P (U (L • y) u)) M).re) := by
  let v := fun y : Space3 => P (U (L • y) u)
  have hV : Continuous v := P.continuous.comp ((hU u).comp (continuous_id.const_smul L))
  have hE : Continuous fun y => (ev (v y) M).re :=
    Complex.continuous_re.comp (hV.inner (M.continuous.comp hV))
  refine (hW.norm.mul_const (‖M‖ * (‖P‖ * ‖u‖) ^ 2)).mono'
    (hW.aestronglyMeasurable.mul hE.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hNorm : ‖v y‖ ≤ ‖P‖ * ‖u‖ := by
    dsimp only [v]
    exact (P.le_opNorm _).trans_eq (congrArg (fun a => ‖P‖ * a) ((U (L • y)).norm_map u))
  calc
    _ ≤ ‖⟪v y, M (v y)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v y‖ * (‖M‖ * ‖v y‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _))
    _ = ‖M‖ * ‖v y‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (norm_nonneg _)

/-- The difference is exactly the survivor error with the prescribed
active-dyad probe weight. Both integrals use Lebesgue measure. -/
theorem normalized_diagonal_sub_uncut (F : Fock H hbar) (hh : 0 < hbar)
    {s : Schedule} {j : ℕ} (D : Stage s j) {L r₀ cap : ℝ} (hL : 0 < L) (hr : 0 < r₀)
    (M : Op H) {A : RegularCutPairAnalysis H (Fin D.count)}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic cap)) r₀
      (fun i => dilate L (D.probe i)) A) {z : Amp} (hz : Amplitude z)
    (hW : Integrable (fun y : Space3 => probePower D.probe (DS.translate y z) ^ 2)) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let u := F.D (r₀ • dilate L z) F.o
    (ev u ((L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont S hbar) A)).re -
      (∫ y : Space3, probePower D.probe (DS.translate y z) ^ 2 * (ev (U (L • y) u) M).re) =
      ∫ y : Space3, probePower D.probe (DS.translate y z) ^ 2 * survivorError F cap M u (L • y) := by
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let u := F.D (r₀ • dilate L z) F.o
  let P := F.number.P (Iic (cap - 2))
  let W (y : Space3) := probePower D.probe (DS.translate y z) ^ 2
  have hi := integrable_weighted_diagonal U (spatialTranslation_cont S hbar) P M u L hW
  have h₀ := integrable_weighted_diagonal U (spatialTranslation_cont S hbar) 1 M u L hW
  change _ - (∫ y, W y * (ev (U (L • y) u) M).re) = _
  rw [normalized_diagonal F hh D hL hr M hA hz]
  change (∫ y, W y * (ev (P (U (L • y) u)) M).re) -
    (∫ y, W y * (ev (U (L • y) u) M).re) =
      ∫ y, W y * survivorError F cap M u (L • y)
  rw [← integral_sub hi (by simpa only [one_apply_eq_self] using h₀)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [survivorError, W, P, U, S, mul_sub]

theorem native_diagonal_difference_germ {c : Constants} (x : Realized c)
    {s : Schedule} {R cap : ℝ} {j n : ℕ} (D : Stage s j) (ha : active R j)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    (M : Op x.H) {A : RegularCutPairAnalysis x.H (Fin D.count)}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic cap)) (r j)
      (fun i => dilate (length c (r j)) (D.probe i)) A) :
    let z := nativePlane R j y v
    let u := fun p => nativeVector (x := x) j (z p)
    let S := NativeAntiWickOperator.sectors x.F
    let U := spatialTranslation S c.hbar
    let L := length c (r j)
    let Z := (L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont S c.hbar) A
    (fun p => (ev (u p) Z).re -
      ∫ a : Space3, probePower D.probe (DS.translate a (z p)) ^ 2 *
        (ev (U (L • a) (u p)) M).re) =ᶠ[𝓝 (0 : Fin n → ℝ)]
    fun p => ∫ a : Space3, probePower D.probe (DS.translate a (z p)) ^ 2 *
      survivorError x.F cap M (u p) (L • a) := by
  have hr : 0 < r j := by unfold r; positivity
  have hR : 0 < R := by linarith [ha.2]
  have hL : 0 < length c (r j) := mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hw := amplitude_native hR j hy
  have hd (i : Fin n) := amplitude_native_direction hR j (hv i).1
  obtain ⟨W, hWi, _, hPrice⟩ := affine_probePower_sq_jet_price D hw hd
  obtain ⟨C, _, hPrice⟩ := hPrice 0
  filter_upwards [ball_mem_nhds (0 : Fin n → ℝ) zero_lt_one] with p hp
  have hInt : Integrable (fun a : Space3 => probePower D.probe (DS.translate a (nativePlane R j y v p)) ^ 2) := by
    rw [nativePlane_eq_affine R j y v p]
    refine (hWi.const_mul C).mono' ?_ (Eventually.of_forall fun a => ?_)
    · exact ((((affine_outerPower_contDiff D hw hd 0).pow 2).continuous).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · have h := hPrice p (ball_subset_closedBall hp) a
      exact (by simpa only [norm_iteratedFDeriv_zero] using h)
  exact normalized_diagonal_sub_uncut x.F c.quantum D hL hr M hA
    (nativePlane_amplitude hR j hy (fun i => (hv i).1) p) hInt

end QG.Scalar.Geometry.NativeFractionExactDiagonal
