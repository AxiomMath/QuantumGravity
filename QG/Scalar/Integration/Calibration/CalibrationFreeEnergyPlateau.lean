import QG.Scalar.Geometry.Radial.Evolution.RadialADMPhysicalFloor
import QG.Scalar.Integration.Calibration.FittedCalibrationResidual
import QG.Scalar.Integration.Calibration.PacketFreeEnergySlope
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Canonical.BlackHoles.Recenter

/-! The scalar floor is a lower bound for the free energy of the
original calibration packets on each compact entrance-date set. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.Null QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow QG.Canonical.BH.Calibration QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (native fitted)
open private spectralMultiplier spectralMultiplier_ae spectralMultiplier_norm
  weightedSpectrum_ae realInverseAngular_toLp_ae realInverseAngular_norm toLp_norm_sq
  spatialWeight_norm_le spatialWeight_measurable from QG.Scalar.Geometry.Dirichlet.Plancherel

private theorem physicalSpectrum_integral_sq_le
    {y : Amp} (hy : X 0 y) (s : ℝ) (i : Component) (w : Space3 → ℂ)
    (hw : Measurable w) (hBound : ∀ k, ‖w k‖ ≤ 1)
    (hInt : Integrable (fun k => w k * (y k i + s • realMate y k i))) :
    let f := inverseReal (fun k => w k * (y k i + s • realMate y k i))
    Integrable (fun x => f x ^ 2) ∧
      (∫ x, f x ^ 2) ≤ ((1 + ‖s‖) * normAmp y) ^ 2 := by
  let b := spectralMultiplier hw hBound (fourierSlot s i (coordinates 0 y))
  let c := fun k => w k * (y k i + s • realMate y k i)
  let f := inverseReal c
  have hb : ⇑b =ᵐ[volume] c := (spectralMultiplier_ae hw hBound _).trans (by
    simpa [c, energyFourierWeight, Complex.real_smul] using weightedSpectrum_ae (w := w) hy s i)
  have hc : MemLp c 2 volume := (memLp_congr_ae hb).mp (Lp.memLp b)
  have he : hc.toLp c = b := Lp.ext (hc.coeFn_toLp.trans hb.symm)
  have hf := realInverseAngular_toLp_ae hInt hc
  have hF : MemLp f 2 volume := (memLp_congr_ae hf).mp (Lp.memLp _)
  have hFp : hF.toLp f = _ := Lp.ext (hF.coeFn_toLp.trans hf.symm)
  refine ⟨(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF, ?_⟩
  change (∫ x, f x ^ 2) ≤ _
  have hSq := toLp_norm_sq hF
  simp only [Real.norm_eq_abs, sq_abs] at hSq
  rw [← hSq, hFp, he]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  refine (realInverseAngular_norm b).trans ((spectralMultiplier_norm hw hBound _).trans ?_)
  refine ((fourierSlot s i).le_opNorm (coordinates 0 y)).trans ?_
  rw [← xNorm_zero_eq_normAmp]
  exact mul_le_mul (fourierSlot_norm s i) (coordinates_norm_le_xNorm hy)
    (norm_nonneg _) (by positivity)

private theorem positionWeight_first_le (i : Axis) (k : Space3) :
    ‖spatialWeight [i] positionFourierWeight k‖ ≤ 1 := by
  have h := spatialWeight_norm_le [i] positionFourierWeight k
  simp only [List.length_cons, List.length_nil, zero_add, pow_one, positionFourierWeight, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ Real.sqrt 2 * ‖k‖ by positivity), mul_inv_rev] at h
  refine h.trans ?_
  by_cases hk : ‖k‖ = 0
  · simp [hk]
  · rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    exact inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt])

private theorem velocityWeight_zero_le (k : Space3) :
    ‖spatialWeight [] velocityFourierWeight k‖ ≤ 1 := by
  simp only [spatialWeight, List.foldr_nil, velocityFourierWeight, norm_div, norm_neg, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]
  exact inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt])

/-- In spatial Lebesgue measure the scalar position gradients and
velocity are controlled by the same unweighted Fourier energy that
appears in the fitted schedule. -/
theorem scalarSliceEnergy_le_freeEnergy (y : Amp) (hy : SmoothEnergy y) :
    scalarSliceEnergy y ≤ 16 * e₀ y := by
  have hDeriv (i : Axis) : Integrable (fun x => partialD (position y sc) i x ^ 2) ∧
      (∫ x, partialD (position y sc) i x ^ 2) ≤ 4 * normAmp y ^ 2 := by
    let w := spatialWeight [i] positionFourierWeight
    obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := 3) (a := [i]) (by simp) hy sc
    have hi := spectrum_integrable (hy 3) hw 1 sc
    have hb := physicalSpectrum_integral_sq_le (hy 0) 1 sc w
      (spatialWeight_measurable [i] (by unfold positionFourierWeight; fun_prop))
      (positionWeight_first_le i) hi
    have he' : partialD (position y sc) i = inverseReal (fun k => w k * (y k sc + (1 : ℝ) • realMate y k sc)) := he
    rw [he']
    norm_num [mul_pow] at hb ⊢
    exact hb
  have hVel : Integrable (fun x => velocity y sc x ^ 2) ∧
      (∫ x, velocity y sc x ^ 2) ≤ 4 * normAmp y ^ 2 := by
    let w := spatialWeight [] velocityFourierWeight
    obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := 2) (a := []) (by decide) hy sc
    have hi := spectrum_integrable (hy 2) hw (-1) sc
    have hb := physicalSpectrum_integral_sq_le (hy 0) (-1) sc w
      (spatialWeight_measurable [] measurable_const) velocityWeight_zero_le hi
    have he' : velocity y sc = inverseReal (fun k => w k * (y k sc + (-1 : ℝ) • realMate y k sc)) := he
    rw [he']
    norm_num [mul_pow] at hb ⊢
    exact hb
  unfold scalarSliceEnergy e₀
  rw [integral_add (integrable_finsetSum _ fun i _ => (hDeriv i).1) hVel.1,
    integral_finsetSum _ (fun i _ => (hDeriv i).1)]
  refine (add_le_add (Finset.sum_le_sum fun i _ => (hDeriv i).2) hVel.2).trans_eq ?_
  simp [Axis]
  ring

/-- The compact entrance-date floor survives the original finite
packet throughout its physical scale segment. The gate is on the
positive plateau eventually, uniformly over the date and packet. -/
theorem continuation_packet_positivePlateau
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (s : Schedule)
    {K : Set ℝ} (hK : IsCompact K) (v : ℝ → Amp) {B : ℝ}
    (hV : ∀ a ∈ K, SmoothEnergy (toEnergy units (v a)) ∧
      xNorm 6 (toEnergy units (v a)) ≤ B) :
    ∃ e > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K, ∀ t ∈ Icc 0 (R⁻¹ ^ 2),
      e ≤ e₀ (packet (A.y a) (v a) t) ∧
      2 * r s.floor < R * e₀ (packet (A.y a) (v a) t) := by
  obtain ⟨d, hd, m, hm, hFloor⟩ := continuation_scalarSliceEnergy_floor A hK
  let e := m / 16
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨e, he, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_gt_atTop (max (2 * r s.floor / e) (B / d))] with R hR hLarge a ha t ht
  obtain ⟨hv, hSize⟩ := hV a ha
  have hs : SmoothEnergy (packet (A.y a) (v a) t) :=
    fun k => x_add ((A.lift a).2.1 k) (x_smul t (hv k))
  have hSmall : xNorm 6 (packet (A.y a) (v a) t - A.y a) < d := by
    rw [packet, add_sub_cancel_left, xNorm_smul _ (hv 6), abs_of_nonneg ht.1]
    have hRt : 0 < R := zero_lt_one.trans_le hR
    have hInv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have ht' : t ≤ R⁻¹ := ht.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hInv (inv_nonneg.mpr hRt.le)])
    calc
      _ ≤ R⁻¹ * B := mul_le_mul ht' hSize (by unfold xNorm normAmp; positivity) (inv_nonneg.mpr hRt.le)
      _ < d := by
        have hp := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hLarge)
        rw [mul_comm, ← div_eq_mul_inv]
        exact (div_lt_iff₀ hRt).2 (by simpa [mul_comm] using hp)
  have hE := (hFloor a ha _ hs hSmall).trans (scalarSliceEnergy_le_freeEnergy _ hs)
  have hLow : e ≤ e₀ (packet (A.y a) (v a) t) := by
    dsimp [e]
    linarith
  refine ⟨hLow, ?_⟩
  have h := (div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hLarge)
  exact h.trans_le (mul_le_mul_of_nonneg_left hLow (zero_le_one.trans hR))


/-- On the common schedule with the dyadic gates installed, the original
compact-date packet has a uniform relative slope. For every such date,
the signed fitted increment is bounded by the native row value and
slope errors against the same reference energy on the whole segment. -/
theorem continuation_fittedPacketIncrement_le
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (s : Schedule) (b : QG.Canonical.BH.Fits)
    {K : Set ℝ} (hK : IsCompact K) (v : ℝ → Amp) {B : ℝ}
    (hV : ∀ a ∈ K, SmoothEnergy (toEnergy units (v a)) ∧
      xNorm 6 (toEnergy units (v a)) ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K, ∀ (E : ℝ → ℝ) (e₀' e₁ : ℝ),
      0 ≤ e₀' →
      (∀ t ∈ Icc 0 (R⁻¹ ^ 2),
        (∀ j, ContDiffAt ℝ 2 (fun z => b.energy j (native R j (packet (A.y a) (v a) z))) t) ∧
        ContDiffAt ℝ 2 E t ∧
        (∀ j, (withDyadicGates s).χ j (R * e₀ (packet (A.y a) (v a) t)) ≠ 0 →
          let g := fun z => (r j / R) * b.energy j (native R j (packet (A.y a) (v a) z)) - E z
          |g t| ≤ e₀' ∧ |deriv g t| ≤ e₁)) →
      |R ^ 2 * ((fitted (withDyadicGates s) b R (packet (A.y a) (v a) (R⁻¹ ^ 2)) -
        fitted (withDyadicGates s) b R (packet (A.y a) (v a) 0)) -
        (E (R⁻¹ ^ 2) - E 0))| ≤ e₁ + C * e₀' := by
  let σ := withDyadicGates s
  obtain ⟨e, he, hPlateau⟩ := continuation_packet_positivePlateau A σ hK v hV
  obtain ⟨C, hC, hFit⟩ := fittedCalibration_packet_increment_of_dyadicGates_le σ b rfl
  let L := 2 * max 0 B / Real.sqrt e
  refine ⟨C * L, mul_nonneg hC (by dsimp [L]; positivity), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hPlateau] with R hR hP a ha E e₀' e₁ he₀' hRows
  apply hFit hR (packet (A.y a) (v a)) E e₀' e₁ L he₀'
  intro t ht
  obtain ⟨hLow, hHigh⟩ := hP a ha t ht
  obtain ⟨hv, hb⟩ := hV a ha
  obtain ⟨hSmooth, hSlope⟩ := packetFreeEnergy_regular_relativeSlope
    (A.lift a).2.1 hv (hb.trans (le_max_right 0 B)) he hLow hR
  obtain ⟨hRowsSmooth, hEnergySmooth, hResidual⟩ := hRows t ht
  exact ⟨hHigh, hSmooth.contDiffAt, hRowsSmooth, hEnergySmooth, hResidual, hSlope⟩

end QG.Scalar.Integration
