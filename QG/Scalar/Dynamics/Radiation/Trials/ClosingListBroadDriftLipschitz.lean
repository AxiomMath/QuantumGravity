import QG.Scalar.Dynamics.Einstein.Fluctuations.DriftWeight
import QG.Scalar.Integration.Propagation.RegisteredChargeShearRay
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Polarization of the exact comoving kick drift in the weighted label norms. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Geometry.Dirichlet (ae_of_ampLp_eq)
open private dilate_add_amp dilate_smul_amp dilate_congr_amp
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private configuration_sub from QG.Scalar.Integration.Propagation.RegisteredChargeShearRay
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private def driftInput (l : ℝ) (f : Amp) : realFrameSpace := shift (dilate l (l • f))

private def driftVector {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    (u : realFrameSpace) : realFrameSpace :=
  (dilationFrame hl).symm ((A.form u).drift (-1 / c.hbar))

private theorem drift_eq {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l) (f : Amp) :
    responseLargeKickCenterLabel A hl f - f =
      (l⁻¹ : ℂ) • configuration (driftVector A hl (driftInput l f)) := by
  rw [responseLargeKickCenterLabel, add_sub_cancel_left]
  rfl

private theorem driftInput_add {l : ℝ} (hl : 0 < l) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) : driftInput l (u + v) = driftInput l u + driftInput l v := by
  simp only [driftInput, smul_add, dilate_add_amp]
  exact shift_add (dilate_valid hl (line_valid hu l)) (dilate_valid hl (line_valid hv l))

private theorem driftInput_sub {l : ℝ} (hl : 0 < l) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) : driftInput l (u - v) = driftInput l u - driftInput l v := by
  unfold driftInput
  rw [show l • (u - v) = l • u - l • v from smul_sub _ _ _, sub_eq_add_neg,
    ← neg_one_smul ℂ (l • v), dilate_add_amp, dilate_smul_amp, neg_one_smul, ← sub_eq_add_neg]
  exact shift_sub (dilate_valid hl (line_valid hu l)) (dilate_valid hl (line_valid hv l))

private theorem driftInput_smul {l : ℝ} (hl : 0 < l) {u : Amp} (hu : Amplitude u) (t : ℝ) :
    driftInput l (t • u) = t • driftInput l u := by
  rw [driftInput, smul_comm l t]
  change shift (dilate l ((t : ℂ) • (l • u))) = _
  rw [dilate_smul_amp]
  exact shift_smul t (dilate_valid hl (line_valid hu l))

/-- Real scaling of the incident amplitude scales the exact drift quadratically. -/
theorem broad_drift_smul {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    {x : Amp} (hx : Amplitude x) (b : ℝ) :
    let d := fun u => responseLargeKickCenterLabel A hl u - u
    d (b • x) =ᵐ[volume] (b^2) • d x := by
  intro d
  change responseLargeKickCenterLabel A hl (b • x) - b • x =ᵐ[volume]
    (b^2) • (responseLargeKickCenterLabel A hl x - x)
  rw [drift_eq, drift_eq, driftInput_smul hl hx]
  have hLab : (A.form (b • driftInput l x)).drift (-1 / c.hbar) =
      b^2 • (A.form (driftInput l x)).drift (-1 / c.hbar) := by
    unfold driftInput
    rw [← shift_smul b (dilate_valid hl (line_valid hx l))]
    exact A.wick_drift_smul (dilate_valid hl (line_valid hx l)) b _
  have hVec : driftVector A hl (b • driftInput l x) = b^2 • driftVector A hl (driftInput l x) := by
    simp only [driftVector, hLab, map_smul]
  rw [hVec]
  exact ((config_smul (b^2) _).const_smul (l⁻¹ : ℂ)).trans
    (EventuallyEq.of_eq (smul_comm (l⁻¹ : ℂ) (↑(b^2) : ℂ) _))

set_option backward.isDefEq.respectTransparency false in
private theorem driftVector_polar {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    (u v : realFrameSpace) (t : ℝ) :
    driftVector A hl (t • (u + v) + (u - v)) - driftVector A hl (t • (u + v) - (u - v)) =
      (4*t) • (driftVector A hl u - driftVector A hl v) := by
  let P := A.form (t • (u + v) + (u - v))
  let Q := A.form (t • (u + v) - (u - v))
  have hCoeff : P.L - Q.L = (4*t) • ((A.form u).L - (A.form v).L) := by
    ext k
    simp only [P, Q, sub_apply, smul_apply, smul_eq_mul, A.form_L, map_add, map_sub,
      map_smul, add_apply]
    ring
  let τ : ℝ := -1 / c.hbar
  let R := (InnerProductSpace.toDual ℝ realFrameSpace).symm
  have hLab : P.drift τ - Q.drift τ = (4*t) • ((A.form u).drift τ - (A.form v).drift τ) := by
    change (-τ) • R P.L - (-τ) • R Q.L = (4*t) • ((-τ) • R (A.form u).L - (-τ) • R (A.form v).L)
    calc
      _ = (-τ) • R (P.L - Q.L) := by rw [R.map_sub, smul_sub]
      _ = _ := by rw [hCoeff, R.map_smul, smul_comm (-τ) (4*t), R.map_sub, smul_sub]
  change (dilationFrame hl).symm (P.drift τ) - (dilationFrame hl).symm (Q.drift τ) = _
  rw [← map_sub, hLab, map_smul, map_sub]
  rfl

/-- The difference of the two quadratic drifts is bounded by the product
of the norms of the sum and difference of their incident labels. -/
theorem broad_drift_lipschitz {c : Constants} (A : Shear c) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l) {x y : Amp}, Amplitude x → Amplitude y →
      (∀ i, Amplitude (weightAmp (labelWeight i) x)) →
      (∀ i, Amplitude (weightAmp (labelWeight i) y)) →
      let d := fun u => responseLargeKickCenterLabel A hl u - u
      let N := fun u => normAmp (weightAmp (labelWeight (m+2)) u)
      normAmp (weightAmp (labelWeight m) (d x - d y)) ≤ K * N (x+y) * N (x-y) := by
  obtain ⟨K, hK, hDrift⟩ := kick_drift_weight A m
  refine ⟨2*K, mul_nonneg (by norm_num) hK, ?_⟩
  intro l hl x y hx hy hwx hwy d N
  let w := weightAmp (labelWeight (m+2))
  let W := weightAmp (labelWeight m)
  have hu : Amplitude (x + y) := amplitude_add hx hy
  have hv : Amplitude (x - y) := amplitude_sub hx hy
  have huW : Amplitude (w (x + y)) := by
    rw [show w (x + y) = w x + w y from weighted_amp_add _ _ _]
    exact amplitude_add (hwx (m+2)) (hwy (m+2))
  have hvW : Amplitude (w (x - y)) := by
    rw [show w (x - y) = w x - w y from weightAmp_sub _ _ _]
    exact amplitude_sub (hwx (m+2)) (hwy (m+2))
  have hZero {u : Amp} (huW : Amplitude (w u)) (hN : N u = 0) : u =ᵐ[volume] 0 := by
    have hLp : ampLp (w u) = 0 := norm_eq_zero.mp ((ampLp_norm huW).trans hN)
    have he := ae_of_ampLp_eq huW zero_amplitude (by simpa only [ampLp_zero] using hLp)
    filter_upwards [he] with k hk
    have hPos : 0 < labelWeight (m+2) k := by unfold labelWeight; positivity
    exact (smul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hPos.ne')).mp hk
  have hCongr {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) (he : u =ᵐ[volume] v) :
      d u =ᵐ[volume] d v := by
    have hs : (l • u : Amp) =ᵐ[volume] l • v := he.mono fun k hk => by
      simp only [Pi.smul_apply, hk]
    have hShift := shift_congr (dilate_valid hl (line_valid hu l))
      (dilate_valid hl (line_valid hv l)) (dilate_congr_amp hl hs)
    dsimp only [d]
    rw [drift_eq, drift_eq, show driftInput l u = driftInput l v from hShift]
  have hZeroDiff (he : d x =ᵐ[volume] d y) : normAmp (W (d x - d y)) = 0 := by
    have hw : W (d x - d y) =ᵐ[volume] 0 := by
      filter_upwards [he] with k hk
      simp [W, weightAmp, Pi.sub_apply, hk]
    exact (normAmp_ae_eq hw).trans normAmp_zero
  have hN (u : Amp) : 0 ≤ N u := Real.sqrt_nonneg _
  rcases (hN (x+y)).eq_or_lt with hU | hU
  · have hxy : x =ᵐ[volume] -y := (hZero huW hU.symm).mono fun k hk => by
      exact (eq_neg_iff_add_eq_zero).2 hk
    have he : d (-y) =ᵐ[volume] d y := by
      simpa only [neg_one_smul, neg_sq, one_pow, one_smul] using broad_drift_smul A hl hy (-1)
    rw [hZeroDiff ((hCongr hx (amplitude_neg hy) hxy).trans he), ← hU, mul_zero, zero_mul]
  rcases (hN (x-y)).eq_or_lt with hV | hV
  · have hxy : x =ᵐ[volume] y := (hZero hvW hV.symm).mono fun _ hk => sub_eq_zero.mp hk
    rw [hZeroDiff (hCongr hx hy hxy), ← hV, mul_zero]
  let t := N (x-y) / N (x+y)
  have ht : 0 < t := div_pos hV hU
  have htN : t * N (x+y) = N (x-y) := div_mul_cancel₀ _ hU.ne'
  let p := t • (x+y) + (x-y)
  let q := t • (x+y) - (x-y)
  have htw : Amplitude (w (t • (x+y))) := by
    rw [show w (t • (x+y)) = t • w (x+y) from weightAmp_real_smul _ _ _]
    exact line_valid huW t
  have hp : Amplitude p := amplitude_add (line_valid hu t) hv
  have hq : Amplitude q := amplitude_sub (line_valid hu t) hv
  have hpW : Amplitude (w p) := by
    rw [show w p = w (t • (x+y)) + w (x-y) from weighted_amp_add _ _ _]
    exact amplitude_add htw hvW
  have hqW : Amplitude (w q) := by
    rw [show w q = w (t • (x+y)) - w (x-y) from weightAmp_sub _ _ _]
    exact amplitude_sub htw hvW
  have htW : N (t • (x+y)) = N (x-y) := by
    change normAmp (w (t • (x+y))) = _
    rw [show w (t • (x+y)) = t • w (x+y) from weightAmp_real_smul _ _ _,
      normAmp_real_smul t huW, abs_of_pos ht]
    exact htN
  have hpN : N p ≤ 2*N (x-y) := by
    change normAmp (w p) ≤ _
    rw [show w p = w (t • (x+y)) + w (x-y) from weighted_amp_add _ _ _]
    exact (normAmp_add_bound htw hvW).trans_eq (by change N (t • (x+y)) + N (x-y) = _; rw [htW, two_mul])
  have hqN : N q ≤ 2*N (x-y) := by
    change normAmp (w q) ≤ _
    rw [show w q = w (t • (x+y)) - w (x-y) from weightAmp_sub _ _ _,
      ← ampLp_norm (amplitude_sub htw hvW), ampLp_sub htw hvW]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [ampLp_norm htw, ampLp_norm hvW]
    change N (t • (x+y)) + N (x-y) = _
    rw [htW, two_mul]
  let F (u : Amp) := driftVector A hl (driftInput l u)
  have hPolar : F p - F q = (4*t) • (F x - F y) := by
    simp only [F, p, q, driftInput_add hl (line_valid hu t) hv,
      driftInput_sub hl (line_valid hu t) hv, driftInput_smul hl hu,
      driftInput_add hl hx hy, driftInput_sub hl hx hy]
    exact driftVector_polar A hl _ _ _
  have hPolarAmp : d p - d q =ᵐ[volume] (4*t) • (d x - d y) := by
    have h := (configuration_sub (F p) (F q)).symm.trans
      ((EventuallyEq.of_eq (congrArg configuration hPolar)).trans
        ((config_smul (4*t) (F x - F y)).trans ((configuration_sub (F x) (F y)).const_smul _)))
    change responseLargeKickCenterLabel A hl p - p - (responseLargeKickCenterLabel A hl q - q) =ᵐ[volume] _
    change _ =ᵐ[volume] (4*t) • ((responseLargeKickCenterLabel A hl x - x) -
      (responseLargeKickCenterLabel A hl y - y))
    simp only [drift_eq, ← smul_sub]
    exact (h.const_smul (l⁻¹ : ℂ)).trans (EventuallyEq.of_eq (smul_comm (l⁻¹ : ℂ) (↑(4*t) : ℂ) _))
  have hWeighted : W (d p - d q) =ᵐ[volume] (4*t) • W (d x - d y) := by
    rw [← weightAmp_real_smul]
    exact hPolarAmp.mono fun k hk => by simp only [W, weightAmp, hk]
  obtain ⟨_, hxD, _⟩ := hDrift hl hx (hwx (m+2))
  obtain ⟨_, hyD, _⟩ := hDrift hl hy (hwy (m+2))
  obtain ⟨_, hpD, hpBound⟩ := hDrift hl hp hpW
  obtain ⟨_, hqD, hqBound⟩ := hDrift hl hq hqW
  have hDiff : Amplitude (W (d x - d y)) := by
    rw [show W (d x - d y) = W (d x) - W (d y) from weightAmp_sub _ _ _]
    exact amplitude_sub hxD hyD
  have hCost : (4*t) * normAmp (W (d x - d y)) ≤ 8*K*(N (x-y))^2 := by
    rw [← abs_of_pos (show 0 < 4*t by positivity), ← normAmp_real_smul _ hDiff,
      ← normAmp_ae_eq hWeighted, show W (d p - d q) = W (d p) - W (d q) from weightAmp_sub _ _ _,
      ← ampLp_norm (amplitude_sub hpD hqD), ampLp_sub hpD hqD]
    calc
      _ ≤ ‖ampLp (W (d p))‖ + ‖ampLp (W (d q))‖ := norm_sub_le _ _
      _ ≤ K*(N p)^2 + K*(N q)^2 := by
        rw [ampLp_norm hpD, ampLp_norm hqD]
        exact add_le_add hpBound hqBound
      _ ≤ K*(2*N (x-y))^2 + K*(2*N (x-y))^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hN p) hpN _) hK)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hN q) hqN _) hK)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < 4*t by positivity)
  refine hCost.trans_eq ?_
  calc
    _ = 8*K*((t*N (x+y))*N (x-y)) := by rw [htN]; ring
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
