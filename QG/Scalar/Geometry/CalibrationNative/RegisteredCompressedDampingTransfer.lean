import QG.Scalar.Geometry.CalibrationNative.RegisteredSignedFittedComparison
import QG.Scalar.Integration.Calibration.ReceiverCenteredMomentColumns

/-! Transfer of native centered moments to active damping, with the
remaining crossed spectral estimate stated on the actual first row. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH Recognition QG.Spectral
open private damping norm_damping damping_bb from QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpClockBin
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {F : Factors x} {J : ℝ}

/-- The exact original row entering the corrected spectral windows. -/
def principalFirstRow (d : Canonical.BH.HighClock x F J) : Op x.H :=
  d.data.guard.rows 0 * d.data.P

theorem principalFirstRow_contract (d : Canonical.BH.HighClock x F J) (v : x.H.E) :
    ‖principalFirstRow d v‖ ≤ ‖v‖ := by
  let P := d.data.P
  let b := d.data.guard
  have hP : IsStarProjection P := ⟨d.data.projected.2.1, d.data.projected.1⟩
  have hPg : b.Pg * P = P := by
    have h := congrArg (star : Op x.H → Op x.H) d.data.projected.2.2.1
    rwa [star_mul, b.region.1.star_eq, hP.isSelfAdjoint.star_eq] at h
  have hp : b.Pg (P v) = P v := DFunLike.congr_fun hPg v
  have hSplit := b.split.2 (P v) hp
  have hRow := (hSplit.summable.sum_le_tsum {0} (fun j _ => sq_nonneg _)).trans_eq hSplit.tsum_eq
  rw [Finset.sum_singleton] at hRow
  change ‖b.rows 0 (P v)‖ ≤ ‖v‖
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hRow).trans
    (by simpa only [one_mul] using P.le_of_opNorm_le hP.norm_le v)

private theorem spectralProjection_contract {H : Hilbert} (A : Spectrum H)
    {I : Set ℝ} (hI : MeasurableSet I) (v : H.E) : ‖A.P I v‖ ≤ ‖v‖ := by
  rw [← boundedInd A hI]
  simpa only [one_mul] using (A.bounded (ind I)).le_of_opNorm_le
    (boundedNorm A (indBB hI) zero_le_one (fun e => by by_cases h : e ∈ I <;> simp [ind, h])) v

private theorem spectrum_split {H : Hilbert} (A : Spectrum H) (t : ℝ) (v : H.E) :
    A.P (Ici t) v + A.P (Iio t) v = v := by
  have hInd : ind (Ici t) + ind (Iio t) = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : t ≤ e <;> simp [ind, he, not_lt_of_ge, lt_of_not_ge]
  rw [← boundedInd A measurableSet_Ici, ← boundedInd A measurableSet_Iio,
    ← boundedAdd A (indBB measurableSet_Ici) (indBB measurableSet_Iio), hInd, boundedOne]

/-- The physical clock damping needs only the low spectral projection of
the corrected first-row input. No corrected high-energy graph is required
for this step. -/
theorem principalActiveEntry_damped_le_of_lowProjection
    (d : Canonical.BH.HighClock x F J) (t : ℝ) (v : x.H.E) :
    Real.sqrt (damped d.block (principalActiveEntry d v)) ≤
      Real.exp (-(t / 6)) * ‖v‖ + ‖d.data.C.P (Iio t) (principalFirstRow d v)‖ := by
  let C := d.data.C
  let u := principalFirstRow d v
  let g (e : ℝ) : ℂ := damping (e / 6)
  let hi : ℝ → ℂ := (Ici t).indicator g
  let lo : ℝ → ℂ := (Iio t).indicator g
  have hg : IsBoundedBorel g := by
    obtain ⟨hMeas, M, hM⟩ := damping_bb
    exact ⟨hMeas.comp (measurable_id.div_const _), M, fun e => hM (e / 6)⟩
  have hhi : IsBoundedBorel hi := bbInd measurableSet_Ici hg
  have hlo : IsBoundedBorel lo := bbInd measurableSet_Iio hg
  have hs : g = hi + lo := by
    funext e
    by_cases he : t ≤ e
    · simp [hi, lo, he, not_lt_of_ge he]
    · simp [hi, lo, he, lt_of_not_ge he]
  have hHigh : ‖C.bounded hi u‖ ≤ Real.exp (-(t / 6)) * ‖u‖ := by
    apply (C.bounded hi).le_of_opNorm_le
    apply boundedNorm C hhi (Real.exp_nonneg _)
    intro e
    change ‖(Ici t).indicator g e‖ ≤ _
    by_cases he : e ∈ Ici t
    · rw [indicator_of_mem he,
        show ‖g e‖ = Real.exp (-(max 0 (e / 6))) from norm_damping _]
      exact Real.exp_le_exp.mpr (neg_le_neg
        ((div_le_div_of_nonneg_right (mem_Ici.mp he) (by norm_num)).trans (le_max_right _ _)))
    · rw [indicator_of_notMem he, norm_zero]
      exact Real.exp_nonneg _
  have hLow : ‖C.bounded lo u‖ ≤ ‖C.P (Iio t) u‖ := by
    have hSymbol : g * ind (Iio t) = lo := by
      funext e
      by_cases he : e ∈ Iio t <;> simp [lo, ind, he]
    rw [← hSymbol, ← boundedMul C hg (indBB measurableSet_Iio), boundedInd C measurableSet_Iio]
    simpa only [one_mul] using (C.bounded g).le_of_opNorm_le
      (boundedNorm C hg zero_le_one fun e => by
        rw [show ‖g e‖ = Real.exp (-(max 0 (e / 6))) from norm_damping _]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))) (C.P (Iio t) u)
  refine (principalActiveEntry_damped_le d v).trans ?_
  change ‖C.bounded g u‖ ≤ _
  rw [hs, boundedAdd C hhi hlo]
  exact (norm_add_le _ _).trans (add_le_add
    (hHigh.trans (mul_le_mul_of_nonneg_left (principalFirstRow_contract d v) (Real.exp_nonneg _)))
    hLow)

private theorem nativeLowProjection_le_centeredPower {H : Hilbert} (A : Spectrum H)
    (v z : H.E) {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (m : ℕ)
    (hMoment : Graph (A.mult fun e => ((e / L - a : ℝ) : ℂ) ^ m) v z) :
    ‖A.P (Iio (L * a / 2)) v‖ ≤ (2 / a) ^ m * ‖z‖ := by
  let I := Iio (L * a / 2)
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (indBB (measurableSet_Iio (a := L * a / 2))).1
    (by fun_prop) hMoment (show 0 ≤ (2 / a) ^ m by positivity)
    (Eventually.of_forall fun e => by
      change ‖ind I e‖ ≤ (2 / a) ^ m * ‖((e / L - a : ℝ) : ℂ) ^ m‖
      by_cases he : e ∈ I
      · have hE : e / L ≤ a / 2 := by
          apply (div_le_iff₀ hL).mpr
          exact (mem_Iio.mp he).le.trans_eq (by ring)
        have hMargin : a / 2 ≤ |e / L - a| := by
          rw [abs_of_nonpos (by linarith)]
          linarith
        have hBase : 1 ≤ (2 / a) * |e / L - a| := by
          have h := mul_le_mul_of_nonneg_left hMargin (by positivity : 0 ≤ 2 / a)
          rwa [show (2 / a) * (a / 2) = 1 by field_simp] at h
        rw [show ind I e = 1 by simp [ind, he], norm_one,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
        exact one_le_pow₀ hBase
      · simp only [ind, indicator_of_notMem he, norm_zero]
        positivity)
  have hz := graphUnique (graphBounded A (indBB (measurableSet_Iio (a := L * a / 2))) v) hy
  rwa [← boundedInd A (measurableSet_Iio (a := L * a / 2)), hz]

/-- The input-native centered moment pays for the native low portion of the
same prepared column, possibly by a norm approximation. The transfer
premise acts on the literal input's native high projection. -/
theorem principalActiveEntry_damped_le_of_nativeLowProjection
    (d : Canonical.BH.HighClock x F J) (v : x.H.E) (k t η : ℝ)
    (hCross : ‖d.data.C.P (Iio t) (principalFirstRow d
      (x.F.energy.P (Ici k) v))‖ ≤ η) :
    Real.sqrt (damped d.block (principalActiveEntry d v)) ≤
      Real.exp (-(t / 6)) * ‖v‖ + (η + ‖x.F.energy.P (Iio k) v‖) := by
  refine (principalActiveEntry_damped_le_of_lowProjection d t v).trans (add_le_add le_rfl ?_)
  let E := x.F.energy
  let C := d.data.C
  let A := principalFirstRow d
  let hi := E.P (Ici k) v
  let lo := E.P (Iio k) v
  have he : hi + lo = v := spectrum_split E _ v
  have hLow : ‖C.P (Iio t) (A lo)‖ ≤ ‖lo‖ :=
    (spectralProjection_contract C measurableSet_Iio _).trans (principalFirstRow_contract d lo)
  change ‖C.P (Iio t) (A v)‖ ≤ η + ‖lo‖
  calc
    _ = ‖C.P (Iio t) (A hi) + C.P (Iio t) (A lo)‖ := by rw [← he, map_add, map_add]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hCross hLow)

/-- A native centered graph supplies the low native projection price,
with the crossed projection still measured in the corrected spectrum. -/
theorem principalActiveEntry_damped_le_of_nativePower
    (d : Canonical.BH.HighClock x F J) (v z : x.H.E) {L a : ℝ}
    (hL : 0 < L) (ha : 0 < a) (m : ℕ) (t η : ℝ)
    (hMoment : Graph (x.F.energy.mult fun e => ((e / L - a : ℝ) : ℂ) ^ m) v z)
    (hCross : ‖d.data.C.P (Iio t) (principalFirstRow d
      (x.F.energy.P (Ici (L * a / 2)) v))‖ ≤ η) :
    Real.sqrt (damped d.block (principalActiveEntry d v)) ≤
      Real.exp (-(t / 6)) * ‖v‖ + (η + (2 / a) ^ m * ‖z‖) :=
  (principalActiveEntry_damped_le_of_nativeLowProjection d v _ t η hCross).trans
    (add_le_add le_rfl (add_le_add le_rfl
      (nativeLowProjection_le_centeredPower x.F.energy v z hL ha m hMoment)))

/-- The sixth moment in the registered native energy units supplies the
third-power input to the crossed low projection estimate. -/
theorem principalActiveEntry_damped_le_of_nativeSixth
    (d : Canonical.BH.HighClock x F J) (v : x.H.E) {L a : ℝ}
    (hL : 0 < L) (ha : 0 < a) (t η : ℝ)
    (hMoment : Integrable (fun e => |e / L - a| ^ 6) (x.F.energy.law v))
    (hCross : ‖d.data.C.P (Iio t) (principalFirstRow d
      (x.F.energy.P (Ici (L * a / 2)) v))‖ ≤ η) :
    Real.sqrt (damped d.block (principalActiveEntry d v)) ≤
      Real.exp (-(t / 6)) * ‖v‖ + (η +
        (2 / a) ^ 3 * Real.sqrt (∫ e, |e / L - a| ^ 6 ∂x.F.energy.law v)) := by
  obtain ⟨_, _, z, _, _, hz, hNorm⟩ := receiverCentered_columns x.F.energy v L a hMoment
  have hPow : ((fun e => ((e / L - a : ℝ) : ℂ)) ^ (3 : ℕ)) =
      fun e => ((e / L - a : ℝ) : ℂ) ^ (3 : ℕ) := by
    funext e
    rw [Pi.pow_apply]
  rw [hPow] at hz
  have h := principalActiveEntry_damped_le_of_nativePower d v z hL ha 3 t η hz hCross
  simpa only [← hNorm, Real.sqrt_sq (norm_nonneg _)] using h

/-- A square-summed native sixth moment and crossed projection bound give
the original carrier's squared damping price. Every date uses its own
prepared columns on the same installed clock. -/
theorem principalActiveEntry_damped_sum_le_of_nativeSixth
    (d : Canonical.BH.HighClock x F J) (v : ℕ → x.H.E) (η : ℕ → ℝ)
    {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (t : ℝ)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (hη : Summable (fun i => η i ^ 2))
    (hInt : ∀ i, Integrable (fun e => |e / L - a| ^ 6) (x.F.energy.law (v i)))
    (hSix : Summable (fun i => ∫ e, |e / L - a| ^ 6 ∂x.F.energy.law (v i)))
    (hCross : ∀ i, ‖d.data.C.P (Iio t) (principalFirstRow d
      (x.F.energy.P (Ici (L * a / 2)) (v i)))‖ ≤ η i) :
    Summable (fun i => damped d.block (principalActiveEntry d (v i))) ∧
      (∑' i, damped d.block (principalActiveEntry d (v i))) ≤
        3 * ((Real.exp (-(t / 6))) ^ 2 * (∑' i, ‖v i‖ ^ 2) +
          (∑' i, η i ^ 2) + (2 / a) ^ 6 * (∑' i, ∫ e, |e / L - a| ^ 6
            ∂x.F.energy.law (v i))) := by
  let D (i : ℕ) := damped d.block (principalActiveEntry d (v i))
  let A := Real.exp (-(t / 6))
  let B := (2 / a) ^ 3
  let M (i : ℕ) := ∫ e, |e / L - a| ^ 6 ∂x.F.energy.law (v i)
  have hD (i : ℕ) : 0 ≤ D i := tsum_nonneg fun j => sq_nonneg _
  have hM (i : ℕ) : 0 ≤ M i := integral_nonneg fun _ => by positivity
  have hPrice (i : ℕ) : D i ≤ 3 * (A ^ 2 * ‖v i‖ ^ 2 + η i ^ 2 + B ^ 2 * M i) := by
    have hPoint := principalActiveEntry_damped_le_of_nativeSixth d (v i) hL ha t (η i)
      (hInt i) (hCross i)
    have hSquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hPoint 2
    change (Real.sqrt (D i)) ^ 2 ≤ (A * ‖v i‖ + (η i + B * Real.sqrt (M i))) ^ 2 at hSquare
    rw [Real.sq_sqrt (hD i)] at hSquare
    calc
      _ ≤ _ := hSquare
      _ ≤ 3 * ((A * ‖v i‖) ^ 2 + η i ^ 2 + (B * Real.sqrt (M i)) ^ 2) := by
        nlinarith only [sq_nonneg (A * ‖v i‖ - η i),
          sq_nonneg (A * ‖v i‖ - B * Real.sqrt (M i)),
          sq_nonneg (η i - B * Real.sqrt (M i))]
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (hM i)]
  have hBound := (((hv.mul_left (A ^ 2)).add hη).add (hSix.mul_left (B ^ 2))).mul_left (3 : ℝ)
  have hSum := Summable.of_nonneg_of_le hD hPrice hBound
  refine ⟨hSum, ?_⟩
  have h := hSum.tsum_le_tsum hPrice hBound
  rw [tsum_mul_left, ((hv.mul_left (A ^ 2)).add hη).tsum_add (hSix.mul_left (B ^ 2)),
    (hv.mul_left (A ^ 2)).tsum_add hη, tsum_mul_left, tsum_mul_left] at h
  simpa only [A, B, M, ← pow_mul] using h

end QG.Scalar.Geometry
