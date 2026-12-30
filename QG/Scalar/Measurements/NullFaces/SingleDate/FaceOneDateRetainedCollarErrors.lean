import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCollarWeightedNorm
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCompactInverse
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedCollarProjection

/-! Simultaneous weighted errors of one physical cutoff on the retained collar. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding (CollarCauchyRead collarBump scaledCollarCutoff scaledCollarCutoff_bump_tsupport
  exists_gatedCollarCauchy gatedCollarCauchyCompactAmplitudeMoment_tail
  gatedCollarCauchyCompactAmplitudeInverseEnergy_tail)
open QG.Scalar.Binding.PressureFillingCauchyInverse (sliceOfPotentials cutSlice cutSlice_support)
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum (gatedCollarMomentum gatedCollarMomentum_spec)
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator)
open QG.Scalar.Binding.PressureFillingOneParticle (physicalAmp)
open QG.Scalar.Binding.PressureFillingRetainedRange (retained)

/-- The two individual physical Cauchy slices have the same cutoff support. -/
private theorem oneDate_compactCauchy_support {ℓ r R : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) (hR : r < R)
    (q p : Test) (Q P : TensorTest) :
    let χ := scaledCollarCutoff hℓ (collarBump hr hR)
    pairSupport (Metric.closedBall 0 (ℓ * R)) (cutSlice χ q Q, cutSlice χ p P) := by
  intro χ
  have hχ := scaledCollarCutoff_bump_tsupport hℓ hr hR
  obtain ⟨hq, hQ⟩ := cutSlice_support χ q Q
  obtain ⟨hp, hP⟩ := cutSlice_support χ p P
  exact ⟨⟨hq.trans hχ, fun i j => (hQ i j).trans hχ⟩,
    ⟨hp.trans hχ, fun i j => (hP i j).trans hχ⟩⟩

set_option maxHeartbeats 1300000 in
/-- The same compact real Cauchy label works in every ordinary moment and
inverse-energy norm. The constants are fixed before `K`, physical chart
length, collar input, and the scalar field normalization. The annular gate
parameters are fixed in this quantifier. -/
theorem oneDate_compactCollar_simultaneous_errors {αGate βGate d b ρ R : ℝ}
    (hα : 0 < αGate) (hβ : 0 ≤ βGate) (hd : 0 < d) (hρ : 0 < ρ)
    (hr : 0 < b + ρ) (hR : b + ρ < R) :
    ∃ (Cm : ℕ → ℕ → ℝ) (Ci : ℕ → ℝ), (∀ m N, 0 ≤ Cm m N) ∧ (∀ N, 0 ≤ Ci N) ∧
    ∀ (K ℓ : ℝ), 1 ≤ K → ∀ hℓ : 0 < ℓ,
      ∀ {α β δ η : ℝ} (_W : FillingOperators b α β δ η αGate βGate d K)
        (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ), 0 < ℏ → ∀ z : ℂ,
        let f := z • gatedCollarMomentum αGate βGate d K ℓ h
        let χ := scaledCollarCutoff hℓ (collarBump hr hR)
        ∃ q p : Test, ∃ Q P : TensorTest,
          CollarCauchyRead ℏ f q p Q P ∧
          amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) = f ∧
          pairSupport (Metric.closedBall 0 (ℓ * R)) (cutSlice χ q Q, cutSlice χ p P) ∧
          let error := amplitude ℏ (cutSlice χ q Q, cutSlice χ p P) - f
          (∀ m N : ℕ,
            let e := weightAmp (fun k => Real.sqrt (‖k‖ ^ m)) error
            Amplitude e ∧ ‖ampLp e‖ ≤ Real.sqrt ((K / ℓ) ^ m) *
              (Cm m N * (K ^ N)⁻¹ * (‖z‖ * ‖h‖))) ∧
          (∀ N : ℕ,
            let e := weightAmp (fun k => Real.sqrt (‖k‖⁻¹)) error
            Amplitude e ∧ ‖ampLp e‖ ≤ Real.sqrt (ℓ / K) *
              (Ci N * (K ^ N)⁻¹ * (‖z‖ * ‖h‖))) := by
  choose Cm hCm hm using fun m N =>
    gatedCollarCauchyCompactAmplitudeMoment_tail hα hβ hd hρ hr hR m N
  choose Ci hCi hi using fun N =>
    gatedCollarCauchyCompactAmplitudeInverseEnergy_tail hα hβ hd hρ hr hR N
  refine ⟨Cm,Ci,hCm,hCi,?_⟩
  intro K ℓ hK hℓ α β δ η W h hSupp ℏ hℏ z f χ
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨q,p,Q,P,hAmp,hRead⟩ := exists_gatedCollarCauchy hK₀ hℓ hα hβ hd hℏ W h hSupp z
  change amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) = f at hAmp
  refine ⟨q,p,Q,P,hRead,hAmp,oneDate_compactCauchy_support hℓ hr hR q p Q P,?_⟩
  let e := amplitude ℏ (cutSlice χ q Q, cutSlice χ p P) - f
  have hf : Amplitude f := by rw [← hAmp]; exact amplitude_valid hℏ _
  have he : Amplitude e := amplitude_sub (amplitude_valid hℏ _) hf
  have hRate (N : ℕ) : 0 ≤ (K ^ N)⁻¹ := inv_nonneg.mpr (pow_nonneg hK₀.le _)
  have hSize : 0 ≤ ‖z‖ * ‖h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  constructor
  · intro m N
    obtain ⟨hInt,hBound⟩ := hm m N K ℓ hK hℓ W h hSupp ℏ hℏ z q p Q P hRead
    let error := amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) -
      amplitude ℏ (cutSlice χ q Q, cutSlice χ p P)
    change ∀ i : Component, Integrable (fun k => ‖k‖ ^ m * ‖error k i‖ ^ 2) volume at hInt
    change (∑ i : Component, ∫ k, ‖k‖ ^ m * ‖error k i‖ ^ 2) ≤ _ at hBound
    have hNeg : error = -e := by dsimp only [error]; rw [hAmp]; exact (neg_sub _ _).symm
    simp only [hNeg, Pi.neg_apply, norm_neg] at hInt hBound
    refine oneDate_squareRootWeight_norm_le (fun _ => by positivity) (by fun_prop) he ?_
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (hCm m N) (hRate N)) hSize)) ?_
    · exact hInt
    · rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hBound
  · intro N
    obtain ⟨hInt,hBound⟩ := hi N K ℓ hK hℓ W h hSupp ℏ hℏ z q p Q P hRead
    refine oneDate_squareRootWeight_norm_le (fun _ => by positivity) (by fun_prop) he hInt
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (hCi N) (hRate N)) hSize)) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hBound

/-- The norm-two lift represents each retained vector by the exact smooth
screened amplitude used by the compact Cauchy cutoff. -/
theorem oneDate_retainedCollar_momentum_ae {b K l u r R ℓ : ℝ}
    (G : OneDateMarkedCollarProjection b K l u r R)
    (hK : 0 < K) (hℓ : 0 < ℓ) (hl : 0 < l) (hu : 0 ≤ u)
    (v : retained G.basis G.keep) :
    gatedCollarMomentum (l/2) (2*u) (l^2/2) K ℓ (G.lift v) =ᵐ[volume]
      physicalAmp ℓ v := by
  have h := gatedCollarMomentum_spec hK hℓ (by positivity : 0 < l/2)
    (by positivity : 0 ≤ 2*u) (by positivity : 0 < l^2/2) G.gate (G.lift v)
    Metric.isBounded_ball (G.lift_support v)
  have hAE := h.2.2.2.2
  rw [G.gate_lift v] at hAE
  exact hAE

end QG.Scalar.Laboratory
