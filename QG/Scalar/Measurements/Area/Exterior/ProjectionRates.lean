import QG.Scalar.Measurements.Area.Exterior.RadialRepresentative
import QG.Scalar.Measurements.Area.Exterior.Rates

/-! The exterior estimates on the infrared complement of the moment space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private bounded_radial_integrable from QG.Scalar.Measurements.Area.Exterior.Mask

/-- The exponential correction rate is uniform in the angular row and in
the two physical real slots of the same projected input. -/
theorem infraredResidual_correction_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (K : ℝ) (imag : Bool) (M : ℕ) (q : realFrameSpace) (j : ModeIndex),
      400 ≤ K →
      let β := Real.exp (-K+2*Real.sqrt K)
      let f := infraredResidualRep β M q j
      let G (p : ℝ) := (1+p)*
        (correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j) f p-f p)^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤
        C * (Real.exp (-(9/10)*(M : ℝ)*K) * ‖whiteRadialEquiv (whiteInfraredResidual β M q) j‖)^2 := by
  obtain ⟨C, hC, hBound⟩ := infrared_exponential_correction_bound R hR
  refine ⟨C, hC, ?_⟩
  intro K imag M q j hK β f G
  have hN : exteriorCorrectionOrder M j = M+1 ∨
      (exteriorCorrectionOrder M j = 0 ∧ ∀ m ≤ M,
        (∫ p in Ioi (0 : ℝ), p^m * (Real.sqrt p * f p)) = 0) := by
    by_cases hj : j.type = .scalar ∧ M < j.degree
    · exact Or.inl (ite_eq_left hj)
    · have hj' : momentRow M j := by
        unfold momentRow
        by_cases hs : j.type = .scalar
        · exact Or.inr (le_of_not_gt fun h => hj ⟨hs, h⟩)
        · exact Or.inl hs
      exact Or.inr ⟨ite_eq_right hj, fun _ hm => infraredResidualRep_moment hj' hm q⟩
  obtain ⟨hG, hEstimate⟩ :=
    hBound K (whiteSlotOdd imag j) M (exteriorCorrectionOrder M j) f hK
      (radialCutRep_measurable _ _) (radialCutRep_memLp _ _) (fun _ _ hp => radialCutRep_outside _ hp) hN
  refine ⟨hG, ?_⟩
  rw [← infraredResidualRep_norm β M q j]
  exact hEstimate

open private mode_norm_sq mode_sq_summable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMomentum

/-- Summing the weighted correction over the full angular family costs
the same exponential factor as a single row. -/
theorem infraredResidual_total_correction_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (K : ℝ) (imag : Bool) (M : ℕ) (q : realFrameSpace),
      400 ≤ K →
      let β := Real.exp (-K+2*Real.sqrt K)
      let E (j : ModeIndex) := ∫ p in Ioi (0 : ℝ), (1+p) *
        (correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j)
          (infraredResidualRep β M q j) p-infraredResidualRep β M q j p)^2
      Summable E ∧ (∑' j, E j) ≤
        C * (Real.exp (-(9/10)*(M : ℝ)*K) * ‖whiteInfraredResidual β M q‖)^2 := by
  obtain ⟨C, hC, hBound⟩ := infraredResidual_correction_bound R hR
  refine ⟨C, hC, ?_⟩
  intro K imag M q hK β E
  let gain := Real.exp (-(9/10)*(M : ℝ)*K)
  let v := whiteInfraredResidual β M q
  have hE (j : ModeIndex) : E j ≤ (C * gain^2) * ‖whiteRadialEquiv v j‖^2 := by
    rw [mul_assoc, ← mul_pow]
    exact (hBound K imag M q j hK).2
  have h₀ (j : ModeIndex) : 0 ≤ E j := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with p hp
    exact mul_nonneg (by linarith [show 0 < p from hp]) (sq_nonneg _)
  have hS := (mode_sq_summable (whiteRadialEquiv v)).mul_left (C * gain^2)
  have hEs := hS.of_nonneg_of_le h₀ hE
  refine ⟨hEs, (hEs.tsum_le_tsum hE hS).trans_eq ?_⟩
  rw [tsum_mul_left]
  calc
    _ = (C * gain^2) * ‖whiteRadialEquiv v‖^2 :=
      congrArg (fun x : ℝ => (C * gain^2) * x) (mode_norm_sq (whiteRadialEquiv v)).symm
    _ = (C * gain^2) * ‖v‖^2 :=
      congrArg (fun x : ℝ => (C * gain^2) * x^2) (whiteRadialEquiv.norm_map v)
    _ = _ := by change _ = C * (gain * ‖v‖)^2; ring

/-- The fitted difference can be passed to the real exterior estimate
using Hilbert-space moments and Hilbert-space input bounds. -/
theorem radialCut_difference_correction_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (K T : ℝ) (odd : Bool) (m : ℕ) (y z : WhiteRadialLp),
      1 ≤ T → R*T^3+R*T ≤ (m : ℝ)*Real.log T →
      8*((m : ℝ)+2) ≤ Real.sqrt K → 2*(m : ℝ)*Real.log T ≤ K →
      let β := Real.exp (-K+2*Real.sqrt K)
      ‖radialCut T y‖ ≤ 1 → ‖radialCut β z‖ ≤ Real.exp (((m : ℝ)+5/4)*K) →
      (∀ j ≤ m, ⟪radialMoment T j, y⟫_ℝ = ⟪radialMoment β j, z⟫_ℝ) →
      let f (p : ℝ) := radialCutRep T y p-radialCutRep β z p
      let G (p : ℝ) := (1+p)*(correctedPacket R odd 0 f p-f p)^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤
        C*Real.exp (-(m : ℝ)*Real.log T)^2 := by
  obtain ⟨C, hC, hBound⟩ := difference_exponential_correction_bound R hR
  refine ⟨C, hC, ?_⟩
  intro K T odd m y z hT hHigh hLow hK β hy hz hMatch f G
  have hI (B : ℝ) (q : WhiteRadialLp) (j : ℕ) :
      (∫ p in Ioi (0 : ℝ), p^j * (Real.sqrt p * radialCutRep B q p)) =
        ⟪radialMoment B j, q⟫_ℝ := by
    simp only [← mul_assoc]
    rw [radialCutRep_integral_eq, radialMoment_inner]
    apply integral_congr_ae
    filter_upwards [radialCut_ae B q] with p hp
    rw [hp]
    split <;> simp [mul_assoc]
  have hIntegrable (B : ℝ) (q : WhiteRadialLp) (j : ℕ) :
      IntegrableOn (fun p => p^j * (Real.sqrt p * radialCutRep B q p)) (Ioi 0) := by
    simpa only [mul_assoc] using bounded_radial_integrable (radialCutRep_memLp B q)
      (fun _ _ h => radialCutRep_outside q h)
      (show Continuous (fun p : ℝ => p^j * Real.sqrt p) by fun_prop)
  have hMom (j : ℕ) (hj : j ≤ m) :
      (∫ p in Ioi (0 : ℝ), p^j * (Real.sqrt p * (radialCutRep T y p-radialCutRep β z p))) = 0 := by
    simp_rw [mul_sub]
    change (∫ p in Ioi (0 : ℝ), (fun p => p^j * (Real.sqrt p * radialCutRep T y p) -
      p^j * (Real.sqrt p * radialCutRep β z p)) p) = 0
    rw [integral_sub (hIntegrable T y j) (hIntegrable β z j), hI, hI, hMatch j hj, sub_self]
  exact hBound K T odd m (radialCutRep T y) (radialCutRep β z) hT hHigh hLow hK
    (radialCutRep_measurable T y) (radialCutRep_measurable β z)
    (radialCutRep_memLp T y) (radialCutRep_memLp β z)
    ((radialCutRep_norm T y).trans_le hy) ((radialCutRep_norm β z).trans_le hz)
    (fun _ _ hp => radialCutRep_outside y hp) (fun _ _ hp => radialCutRep_outside z hp) hMom

end QG.Scalar.Measurements.Area.Exterior
