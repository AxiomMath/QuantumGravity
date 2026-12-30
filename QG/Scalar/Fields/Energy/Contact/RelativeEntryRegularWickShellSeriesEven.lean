import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Identify the cosine reconstruction with the continuous even Fourier
series on the period-two circle. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private def wickShellEvenCircle (f : ℝ → ℂ) (hf : Continuous f) : C(AddCircle (2 : ℝ), ℂ) :=
  ⟨AddCircle.liftIoc 2 (-1) (fun y => f |y|), by
    apply AddCircle.liftIoc_continuous
    · exact congrArg f (by norm_num : |(-1 : ℝ)| = |(-1 : ℝ) + 2|)
    · exact (hf.comp continuous_abs).continuousOn⟩

private theorem wickShellEvenCircle_apply (f : ℝ → ℂ) (hf : Continuous f) (x : ℝ)
    (hx : x ∈ Ioc (-1 : ℝ) 1) :
    wickShellEvenCircle f hf (x : AddCircle (2 : ℝ)) = f |x| := by
  exact AddCircle.liftIoc_coe_apply (a := (-1 : ℝ)) (f := fun y => f |y|)
    (by rwa [show (-1 : ℝ) + 2 = 1 by norm_num])

private theorem wickShellCircle_exp (n : ℤ) (x : ℝ) :
    fourier (T := (2 : ℝ)) n (x : AddCircle (2 : ℝ)) =
      Complex.exp (Complex.I * (((n : ℝ) * Real.pi * x : ℝ) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem wickShellCircle_add (n : ℕ) (x : ℝ) :
    fourier (T := (2 : ℝ)) (n : ℤ) (x : AddCircle (2 : ℝ)) +
      fourier (T := (2 : ℝ)) (-(n : ℤ)) (x : AddCircle (2 : ℝ)) =
      2 * wickShellCosine n x := by
  rw [wickShellCircle_exp, wickShellCircle_exp]
  have hz : Complex.I * (((-(n : ℤ) : ℝ) * Real.pi * x : ℝ) : ℂ) =
    -(Complex.I * (((n : ℝ) * Real.pi * x : ℝ) : ℂ)) := by push_cast; ring
  push_cast at hz ⊢
  rw [hz, wickShellCosine, Complex.ofReal_cos]
  unfold Complex.cos
  push_cast
  ring

/-- The Fourier coefficient of the even reflection is the raw cosine
coefficient with the absolute frequency. No almost-everywhere
identification on the cube is used at the final point evaluation. -/
theorem relativeEntry_wickShellCosine_evenCoeff (f : ℝ → ℂ) (hf : Continuous f) (n : ℤ) :
    fourierCoeff (wickShellEvenCircle f hf) n = relativeEntry_wickShellCosineCoeff f n.natAbs := by
  let A (k : ℤ) (x : ℝ) := fourier (T := (2 : ℝ)) k (x : AddCircle (2 : ℝ))
  let J (x : ℝ) := A (-n) x * f |x|
  have hJ : Continuous J := ((fourier (T := (2 : ℝ)) (-n)).continuous.comp
    (AddCircle.continuous_mk' (2 : ℝ))).mul (hf.comp continuous_abs)
  have hCoeff : fourierCoeff (wickShellEvenCircle f hf) n =
      (2 : ℂ)⁻¹ * (∫ x in (-1 : ℝ)..1, J x) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ (-1 : ℝ)]
    rw [show (-1 : ℝ) + 2 = 1 by norm_num]
    rw [Complex.real_smul]
    congr 1
    · norm_num
    · apply intervalIntegral.integral_congr_ae
      exact ae_of_all _ fun x hx => by
        have hx' : x ∈ Ioc (-1 : ℝ) 1 := by simpa using hx
        rw [smul_eq_mul, wickShellEvenCircle_apply f hf x hx']
  have hNeg : (∫ x in (-1 : ℝ)..0, J x) = ∫ x in (0 : ℝ)..1, J (-x) := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have hJneg : Continuous (fun x => J (-x)) := hJ.comp continuous_neg
  rw [hCoeff, ← intervalIntegral.integral_add_adjacent_intervals
    (hJ.intervalIntegrable _ _) (hJ.intervalIntegrable _ _), hNeg,
    ← intervalIntegral.integral_add (hJneg.intervalIntegrable _ _) (hJ.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul, relativeEntry_wickShellCosineCoeff]
  apply intervalIntegral.integral_congr_ae
  exact ae_of_all _ fun x hx => by
    have hx' : x ∈ Ioc (0 : ℝ) 1 := by simpa using hx
    have ha : A (-n) (-x) = A n x := by
      unfold A
      rw [wickShellCircle_exp, wickShellCircle_exp]
      congr 1
      push_cast
      ring
    have hsum : A n x + A (-n) x = 2 * wickShellCosine n.natAbs x := by
      cases n with
      | ofNat n => exact wickShellCircle_add n x
      | negSucc k =>
        change A (-(k+1 : ℕ) : ℤ) x + A ((k+1 : ℕ) : ℤ) x = 2 * wickShellCosine (k+1) x
        rw [add_comm]
        exact wickShellCircle_add (k+1) x
    change (2 : ℂ)⁻¹ * (J (-x) + J x) = _
    unfold J
    rw [ha, abs_neg, abs_of_nonneg hx'.1.le, ← add_mul, hsum]
    ring

/-- Absolute summability of the raw cosine coefficients reconstructs a
continuous function at every point of its closed chart. Positive modes
carry the factor two from the two Fourier frequencies of the reflection. -/
theorem relativeEntry_wickShellCosine_reconstruct (f : ℝ → ℂ) (hf : Continuous f)
    (hc : Summable (fun n : ℕ => ‖relativeEntry_wickShellCosineCoeff f n‖))
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (if n = 0 then 1 else 2) *
      relativeEntry_wickShellCosineCoeff f n * wickShellCosine n x) (f x) := by
  let F := wickShellEvenCircle f hf
  have hCoeff (n : ℤ) : fourierCoeff F n = relativeEntry_wickShellCosineCoeff f n.natAbs :=
    relativeEntry_wickShellCosine_evenCoeff f hf n
  have hF : Summable (fourierCoeff F) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa only [hCoeff, Int.natAbs_neg, Int.natAbs_natCast] using hc.of_norm
  let A (n : ℤ) := fourierCoeff F n * fourier (T := (2 : ℝ)) n (x : AddCircle (2 : ℝ))
  have hA : HasSum A (f x) := by
    have h := has_pointwise_sum_fourier_series_of_summable hF (x : AddCircle (2 : ℝ))
    change HasSum A (F (x : AddCircle (2 : ℝ))) at h
    have he : F (x : AddCircle (2 : ℝ)) = f x := by
      rw [show F (x : AddCircle (2 : ℝ)) = f |x| from wickShellEvenCircle_apply f hf x
        ⟨by linarith [hx.1], hx.2⟩, abs_of_nonneg hx.1]
    rwa [he] at h
  have hSum : Summable (fun n : ℕ => A (n : ℤ) + A (-(n : ℤ))) :=
    let h := summable_int_iff_summable_nat_and_neg.mp hA.summable
    h.1.add h.2
  let C (n : ℕ) := (if n = 0 then (1 : ℂ) else 2) *
    relativeEntry_wickShellCosineCoeff f n * wickShellCosine n x
  have hPair (n : ℕ) (hn : n ≠ 0) : A n + A (-(n : ℤ)) = C n := by
    simp only [A, hCoeff, Int.natAbs_neg, Int.natAbs_natCast, C, ite_eq_right hn]
    rw [← mul_add, wickShellCircle_add]
    ring
  have hZero : A 0 = C 0 := by
    simp only [A, hCoeff, Int.natAbs_zero, fourier_zero, mul_one, C, ite_true, one_mul,
      wickShellCosine, Nat.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one]
  have hInt := tsum_int_eq_zero_add_tsum_pnat hA.summable
  have hC : Summable C := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr hSum).congr (fun n => hPair (n+1) (by omega))
  apply hC.hasSum_iff.mpr
  rw [← hA.tsum_eq, hInt, ← hC.sum_add_tsum_nat_add 1, add_assoc]
  simp only [Finset.sum_range_one, hZero]
  congr 1
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => A (n : ℤ)),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => A (-(n : ℤ)))]
  have hPos := summable_int_iff_summable_nat_and_neg.mp hA.summable
  rw [← ((summable_nat_add_iff 1).mpr hPos.1).tsum_add
    ((summable_nat_add_iff 1).mpr hPos.2)]
  exact tsum_congr (fun n => (hPair (n+1) (by omega)).symm)

end QG.Scalar.Fields
