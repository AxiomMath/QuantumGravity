import QG.Scalar.Measurements.Survey.Apparatus.PilotRealPhaseGram

/-! The Cartesian Frobenius restriction is dominated by the original Fourier amplitude
norm. -/

noncomputable section
open MeasureTheory Filter Set WithLp
open scoped ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels
open private fourierSlice_pair from QG.Scalar.Geometry.Flow.LabelHessianEnergy
open private complexify from QG.Boson.Labels.Fourier
set_option autoImplicit false

private theorem memLp_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hPower : Complex.ofReal (‖hf.toLp f‖ ^ 2) = Complex.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := calc
    _ = ∫ x, Complex.ofReal (‖f x‖ ^ 2) ∂μ := by
      rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
        L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl
    _ = _ := integral_complex_ofReal
  exact Complex.ofReal_injective hPower

private def sliceSpatialEntry (b : Axis × Axis) (s : Slice) : 𝓢(Space3, ℂ) :=
  complexify (sliceComponent (tt b.1 b.2) s)

def grazingRestrictSlice (a : Fin 3 → ℝ) (d : ℝ) (s : Slice) : GrazingCubeTensor a d :=
  toLp 2 fun b => (((sliceSpatialEntry b s).memLp 2 volume).restrict
    (s := grazingOriginalCube a d)).toLp (sliceSpatialEntry b s)

theorem grazingRestrictSlice_ae (a : Fin 3 → ℝ) (d : ℝ) (s : Slice) (b : Axis × Axis) :
    grazingRestrictSlice a d s b =ᵐ[(volume : Measure Space3).restrict (grazingOriginalCube a d)]
      fun x => ((s.1.val b.1 b.2) x : ℂ) :=
  (((sliceSpatialEntry b s).memLp 2 volume).restrict (s := grazingOriginalCube a d)).coeFn_toLp

private theorem flat_norm_slice (s : Slice) :
    (normAmp (fourierSlice s)) ^ 2 =
      (∫ x, s.2 x ^ 2) + ∑ b : Axis × Axis, ∫ x, (s.1.val b.1 b.2 x) ^ 2 := by
  have hInt (f : Test) : Integrable (fun x => f x ^ 2) := by
    rw [show (fun x => f x ^ 2) = (f : Space3 → ℝ) * (f : Space3 → ℝ) from
      funext fun x => pow_two (f x)]
    exact (f.memLp 2 volume).integrable_mul (f.memLp 2 volume)
  have hflat : flat s s = (∫ x, s.2 x ^ 2) + ∑ b : Axis × Axis, ∫ x, (s.1.val b.1 b.2 x) ^ 2 := by
    unfold flat
    simp only [← pow_two]
    rw [integral_add (hInt s.2)]
    · simp_rw [Fintype.sum_prod_type, integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => hInt (s.1.val i j))),
        integral_finsetSum _ (fun j _ => hInt (s.1.val _ j))]
    · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt (s.1.val i j)
  rw [normAmp, fourierSlice_pair, Complex.ofReal_re, Real.sq_sqrt, hflat]
  unfold flat
  exact integral_nonneg fun x => add_nonneg (mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem grazingRestrictSlice_le_normAmp (a : Fin 3 → ℝ) (d : ℝ) (s : Slice) :
    ‖grazingRestrictSlice a d s‖ ≤ normAmp (fourierSlice s) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (show 0 ≤ normAmp (fourierSlice s) from Real.sqrt_nonneg _)
  rw [flat_norm_slice, PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ b : Axis × Axis, ∫ x, (s.1.val b.1 b.2 x) ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      change ‖(((sliceSpatialEntry b s).memLp 2 volume).restrict
        (s := grazingOriginalCube a d)).toLp (sliceSpatialEntry b s)‖ ^ 2 ≤ _
      rw [memLp_norm_sq]
      simp only [sliceSpatialEntry, show ∀ x, complexify (sliceComponent (tt b.1 b.2) s) x =
        (s.1.val b.1 b.2 x : ℂ) from fun _ => rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hInt := (s.1.val b.1 b.2).memLp 2 volume
      apply setIntegral_le_integral
      · exact ((memLp_two_iff_integrable_sq_norm hInt.aestronglyMeasurable).mp hInt).congr (Filter.Eventually.of_forall fun x => by
          change |s.1.val b.1 b.2 x| ^ 2 = _
          exact sq_abs _ )
      · exact ae_of_all volume fun _ => sq_nonneg _
    _ ≤ _ := le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

/-- Literal TT packaging gives the exact restricted (L²) synthesis read. -/
theorem grazingRestrictRawTensor_ae {I : Type} [Fintype I]
    (a : Fin 3 → ℝ) (d : ℝ) (T : I → TT) (c : I → ℝ) (b : Axis × Axis) :
    grazingRestrictSlice a d (∑ p, c p • ((T p, 0) : Slice)) b =ᵐ[
      (volume : Measure Space3).restrict (grazingOriginalCube a d)]
      fun x => ∑ p, (c p : ℂ) * ((T p).val b.1 b.2 x : ℂ) := by
  filter_upwards [grazingRestrictSlice_ae a d (∑ p, c p • ((T p, 0) : Slice)) b] with x hx
  rw [hx]
  change ((sliceComponent (tt b.1 b.2) (∑ p, c p • ((T p, 0) : Slice))) x : ℂ) = _
  rw [map_sum, sum_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_smul, smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rfl


end QG.Scalar.Laboratory.NativePilotAdmission
