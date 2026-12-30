import QG.Scalar.Fields.Flight.Time.FlightFrameTimeNegative

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

theorem flight_frame_time_adjoint_bound {c : Constants} {m : ℕ}
    {A B : Amp → Amp} {K D C : ℝ} (hK : 1 ≤ K) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (ha : CoreOperator c K A) (hb : CoreOperator c K B)
    (hpair : ∀ v w, AmpCore c v → AmpCore c w →
        (pairAmp (toAmp c (A v)) (toAmp c w)).im =
          (pairAmp (toAmp c v) (toAmp c (B w))).im)
    (hGrowth : ∀ w, SmoothEnergy w → xNorm m (B w) ≤ D * xNorm m w)
    (hDual : ∀ {f : Amp}, Amplitude f → ∀ {v : Amp}, AmpCore c v →
      ‖pairAmp f (toAmp c v)‖ ≤
        normAmp (weightedAmp f (fun k => (bracket k)⁻¹ ^ m)) *
          (C * (normAmp (toAmp c v) + xNorm m v)))
    {x f : Amp} (hx : AmpCore c x) (hf : Amplitude f) {η : ℝ}
    (hnear : ‖ampLp (toAmp c x) - ampLp f‖ ≤ η) :
    normAmp (weightedAmp (toAmp c (A x)) (fun k => (bracket k)⁻¹ ^ (m+1))) ≤
      K * η + C * (K + D * Real.sqrt c.hbar) *
        normAmp (weightedAmp f (fun k => (bracket k)⁻¹ ^ m)) := by
  let n := normAmp (weightedAmp (toAmp c (A x)) (fun k => (bracket k)⁻¹ ^ (m + 1)))
  let q := normAmp (weightedAmp f (fun k => (bracket k)⁻¹ ^ m))
  change n ≤ K * η + C * (K + D * Real.sqrt c.hbar) * q
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans hnear
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have hn₀ : 0 ≤ n := Real.sqrt_nonneg _
  obtain ⟨_, w, hw, hwNorm, hwX, hRead⟩ := flight_frame_time_negative c m (ha.maps x hx)
  let z := toAmp c (B w)
  have hz : Amplitude z := (hb.maps w hw).2
  have hzNorm : normAmp z ≤ K * n :=
    (hb.bound w hw).trans (mul_le_mul_of_nonneg_left hwNorm hK₀)
  have hzX : xNorm m (B w) ≤ D * (Real.sqrt c.hbar * n) :=
    (hGrowth w hw.1).trans (mul_le_mul_of_nonneg_left hwX hD₀)
  have hSplit : pairAmp (toAmp c x) z =
      ⟪ampLp (toAmp c x) - ampLp f, ampLp z⟫_ℂ + pairAmp f z := by
    rw [inner_sub_left, ampLp_inner hx.2 hz, ampLp_inner hf hz, sub_add_cancel]
  have hError : ‖⟪ampLp (toAmp c x) - ampLp f, ampLp z⟫_ℂ‖ ≤ η * normAmp z := by
    rw [← ampLp_norm hz]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg _))
  have hPairBound : ‖pairAmp (toAmp c x) z‖ ≤
      η * normAmp z + q * (C * (normAmp z + xNorm m (B w))) := by
    rw [hSplit]
    exact (norm_add_le _ _).trans (add_le_add hError (hDual hf (hb.maps w hw)))
  have hSq : n * n ≤ (K * η + C * (K + D * Real.sqrt c.hbar) * q) * n := calc
    n * n = (pairAmp (toAmp c (A x)) (toAmp c w)).im :=
      (hRead.trans (pow_two n)).symm
    _ = (pairAmp (toAmp c x) z).im := hpair x w hx hw
    _ ≤ ‖pairAmp (toAmp c x) z‖ := Complex.im_le_norm _
    _ ≤ η * normAmp z + q * (C * (normAmp z + xNorm m (B w))) := hPairBound
    _ ≤ η * (K * n) + q * (C * (K * n + D * (Real.sqrt c.hbar * n))) :=
      add_le_add (mul_le_mul_of_nonneg_left hzNorm hη₀)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hzNorm hzX) hC₀) hq₀)
    _ = (K * η + C * (K + D * Real.sqrt c.hbar) * q) * n := by ring
  rcases hn₀.eq_or_lt with hn | hn
  · rw [← hn]
    positivity
  · exact (mul_le_mul_iff_left₀ hn).mp hSq

end QG.Scalar.Fields
