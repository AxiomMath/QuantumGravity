import QG.Scalar.Fields.Reconstruction.ReadingOrbit
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Geometry.Radial.Evolution.RadialWeakAmplitudeEndpoint
import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPhysical
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDriftCompact
import QG.Scalar.Dynamics.Einstein.Transport.OrbitKickPolarApprox
import QG.Scalar.Dynamics.Einstein.Transport.OrbitUndoFit

/-! The physical kick tangent on a fixed pair of energy inputs. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (AmpCore lower_X x_add xNorm_eq_of_ae)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub radial_amplitude_of_energy_limit x_of_ae x_sub)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open QG.Scalar.Laboratory (newtonStrongCentre newton_strong_centre newton_shear_physical newton_shear_stable)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private coordinates_dist_le from QG.Scalar.Fields.Reconstruction.ReadingOrbit
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private orbit_drift_valid from QG.Scalar.Dynamics.Einstein.Transport.OrbitDriftCompact
open private orbit_kick_annular_approx from QG.Scalar.Dynamics.Einstein.Transport.OrbitKickPolarApprox
open private orbit_drift_difference_bound from QG.Scalar.Dynamics.Einstein.Transport.OrbitUndoFit
open private response_drift_polar_tangent from QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftPolar

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

private theorem orbit_kick_amplitude_limit (c : Constants) {y : ℕ → Amp} {z : Amp}
    (hy : ∀ n, X 2 (y n)) (hz : X 2 z)
    (hEnergy : Tendsto (fun n => xNorm 2 (y n - z)) atTop (𝓝 0))
    (hAmp : ∀ n, Amplitude (toAmp c (y n)))
    (hCauchy : CauchySeq (fun n => ampLp (toAmp c (y n)))) :
    Amplitude (toAmp c z) ∧
      Tendsto (fun n => ampLp (toAmp c (y n))) atTop (𝓝 (ampLp (toAmp c z))) := by
  have hy₀ (n : ℕ) : X 0 (y n) := (lower_X (by decide) (hy n)).1
  have hz₀ : X 0 z := (lower_X (by decide) hz).1
  have hCoordinates : Tendsto (fun n => coordinates 0 (y n)) atTop (𝓝 (coordinates 0 z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hEnergy
    exact (coordinates_dist_le (hy₀ n) hz₀).trans
      (lower_X (n := 0) (by decide) (x_sub (hy n) hz)).2
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hCauchy.isBounded_range
  have hyBound (n : ℕ) : Amplitude (toAmp c (y n)) ∧ normAmp (toAmp c (y n)) ≤ M := by
    refine ⟨hAmp n, ?_⟩
    rw [← ampLp_norm (hAmp n)]
    exact hM _ ⟨n, rfl⟩
  have hzAmp := (radial_amplitude_of_energy_limit c hy₀ hz₀ hCoordinates hyBound).1
  refine ⟨hzAmp, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hCauchy (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hDifference : Tendsto (fun n => coordinates 0 (y j - y (n + N))) atTop
      (𝓝 (coordinates 0 (y j - z))) := by
    simpa only [Function.comp_apply, fun n => coordinates_sub (hy₀ j) (hy₀ (n + N)),
      coordinates_sub (hy₀ j) hz₀] using
        (hCoordinates.comp (tendsto_add_atTop_nat N)).const_sub (coordinates 0 (y j))
  have hBound (n : ℕ) : Amplitude (toAmp c (y j - y (n + N))) ∧
      normAmp (toAmp c (y j - y (n + N))) ≤ ε / 2 := by
    rw [toAmp_sub_eq]
    refine ⟨amplitude_sub (hAmp j) (hAmp (n+N)), ?_⟩
    rw [← ampLp_norm (amplitude_sub (hAmp j) (hAmp (n+N))), ampLp_sub (hAmp j) (hAmp (n+N)),
      ← dist_eq_norm]
    exact (hN j hj (n + N) (Nat.le_add_left N n)).le
  have hjBound := (radial_amplitude_of_energy_limit c (fun n => x_sub (hy₀ j) (hy₀ (n + N)))
    (x_sub (hy₀ j) hz₀) hDifference hBound).2
  rw [toAmp_sub_eq, ← ampLp_norm (amplitude_sub (hAmp j) hzAmp),
    ampLp_sub (hAmp j) hzAmp, ← dist_eq_norm] at hjBound
  exact hjBound.trans_lt (half_lt_self hε)

private theorem orbit_kick_centre_limit {c : Constants} (A : Shear c) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) {u : Amp} (hu : AmpCore c u) :
    Amplitude (toAmp c (newtonStrongCentre c u)) ∧
      Tendsto (fun n => ampLp (scaleKickCentre A (L n) (toAmp c u))) atTop
        (𝓝 (ampLp (toAmp c (newtonStrongCentre c u)))) := by
  let a := toAmp c u
  let S (n : ℕ) (f : Amp) := scaleKickCentre A (L n) f
  let D (n : ℕ) (f : Amp) := S n f - f
  have ha : Amplitude a := hu.2
  have haX : X 2 (toEnergy c a) := x_of_ae (hu.1 2) (toEnergy_toAmp c u).symm
  have hD (n : ℕ) (f : Amp) : Amplitude (D n f) := orbit_drift_valid A (hl n) f
  have hS (n : ℕ) {f : Amp} (hf : Amplitude f) : Amplitude (S n f) := by
    simpa only [D, sub_add_cancel] using amplitude_add (hD n f) hf
  obtain ⟨B, hB, hDrift⟩ := orbit_drift_difference_bound A
  let K := B * (2 * normAmp a + 1) + 1
  have hK : 0 < K :=
    add_pos_of_nonneg_of_pos (mul_nonneg hB
      (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) zero_le_one)) zero_lt_one
  have hUniform {f : Amp} (hf : Annular f) (hfX : X 2 (toEnergy c f))
      {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hNear : normAmp (f - a) ≤ η)
      (hNearX : xNorm 2 (toEnergy c f - toEnergy c a) ≤ η) (n : ℕ) :
      dist (ampLp (D n f)) (ampLp (D n a)) ≤ B * (2 * normAmp a + 1) * η := by
    have hfNorm : normAmp f ≤ normAmp a + 1 := by
      simpa only [sub_add_cancel] using (normAmp_add_bound (amplitude_sub hf.1 ha) ha).trans
        (show normAmp (f - a) + normAmp a ≤ normAmp a + 1 by linarith only [hNear, hη₁])
    have hSum : normAmp (f + a) ≤ 2 * normAmp a + 1 :=
      (normAmp_add_bound hf.1 ha).trans (by linarith only [hfNorm])
    rw [dist_eq_norm, ← ampLp_sub (hD n f) (hD n a), ampLp_norm (amplitude_sub (hD n f) (hD n a))]
    calc
      _ ≤ B * xNorm 2 (toEnergy c f - toEnergy c a) * normAmp (f + a) :=
        hDrift (hl n) hf.1 ha hfX haX
      _ ≤ B * η * (2 * normAmp a + 1) := mul_le_mul (mul_le_mul_of_nonneg_left hNearX hB)
        hSum (Real.sqrt_nonneg _) (mul_nonneg hB hη)
      _ = _ := mul_right_comm ..
  have hCauchy : CauchySeq (fun n => ampLp (D n a)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let η := min 1 (ε / (4 * K))
    have hη : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hK))
    obtain ⟨f, hf, hNear, hNearX⟩ := orbit_kick_annular_approx ha haX hη
    have hfX := (newton_shear_physical A (hl 0) hf.1 (response_annular_label_weight hf)).1
    have hGap (n : ℕ) : dist (ampLp (D n f)) (ampLp (D n a)) ≤ ε / 4 := by
      calc
        _ ≤ B * (2 * normAmp a + 1) * η :=
          hUniform hf hfX hη.le (min_le_left ..) hNear.le hNearX.le n
        _ ≤ K * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
        _ ≤ ε / 4 := by
          rw [mul_comm, ← le_div_iff₀ hK, div_div]
          exact min_le_right ..
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (orbit_drift_cauchy A hL hl hf) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn m hm => ?_⟩
    calc
      _ ≤ dist (ampLp (D n a)) (ampLp (D n f)) +
          dist (ampLp (D n f)) (ampLp (D m f)) +
          dist (ampLp (D m f)) (ampLp (D m a)) := dist_triangle4 _ _ _ _
      _ < ε := by
        rw [dist_comm (ampLp (D n a))]
        linarith only [hGap n, hGap m, hN n hn m hm]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hActual : Tendsto (fun n => ampLp (S n a)) atTop (𝓝 (p + ampLp a)) := by
    refine (hp.add_const (ampLp a)).congr fun n => ?_
    rw [← ampLp_add (hD n a) ha]
    simp only [D, sub_add_cancel]
  let η (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hη₁ (n : ℕ) : η n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hηZero : Tendsto η atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  choose f hf hNear hNearX using fun n : ℕ => orbit_kick_annular_approx ha haX (hη n)
  let y (n : ℕ) := toEnergy c (S n (f n))
  let z := newtonStrongCentre c u
  have hPhysical (n : ℕ) : X 2 (toEnergy c (f n)) ∧ X 2 (y n) ∧
      y n =ᵐ[volume] QG.Scalar.Laboratory.newtonMaskedCentre c A.cut (L n) (toEnergy c (f n)) := by
    simpa only [y, S, scaleKickCentre, dite_eq_left (hl n)] using
      newton_shear_physical A (hl n) (hf n).1 (response_annular_label_weight (hf n))
  have hNearY : Tendsto (fun n => xNorm 2 (y n - z)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (Real.sqrt_nonneg _), ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hStable⟩ := newton_shear_stable c A.cut (hu.1 2) (half_pos hε)
    filter_upwards [hL.eventually hStable, hηZero.eventually_lt_const hδ] with n hAt hn
    have hIn : xNorm 2 (toEnergy c (f n) - u) ≤ δ := by
      rw [xNorm_eq_of_ae 2 (EventuallyEq.rfl.sub (toEnergy_toAmp c u).symm)]
      exact ((hNearX n).trans hn).le
    rw [xNorm_eq_of_ae 2 ((hPhysical n).2.2.sub EventuallyEq.rfl)]
    exact (hAt (hPhysical n).1 hIn).trans_lt (half_lt_self hε)
  have hClose : Tendsto (fun n => dist (ampLp (S n (f n))) (ampLp (S n a))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [mul_zero] using hηZero.const_mul K)
    have hEq (b : Amp) (hb : Amplitude b) :
        ampLp (S n b) = ampLp (D n b) + ampLp b := by
      rw [← ampLp_add (hD n b) hb]
      simp only [D, sub_add_cancel]
    calc
      _ ≤ dist (ampLp (D n (f n))) (ampLp (D n a)) + dist (ampLp (f n)) (ampLp a) := by
        rw [hEq _ (hf n).1, hEq _ ha]
        simp only [dist_eq_norm, add_sub_add_comm]
        exact norm_add_le _ _
      _ ≤ _ := by
        dsimp only [K]
        rw [dist_eq_norm (ampLp (f n)), ← ampLp_sub (hf n).1 ha,
          ampLp_norm (amplitude_sub (hf n).1 ha), add_mul, one_mul]
        exact add_le_add (hUniform (hf n) (hPhysical n).1 (hη n).le (hη₁ n)
          (hNear n).le (hNearX n).le n) (hNear n).le
  have hApprox : Tendsto (fun n => ampLp (S n (f n))) atTop (𝓝 (p + ampLp a)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (ampLp (S n a)) _) ?_
    simpa only [add_zero] using hClose.add (tendsto_iff_dist_tendsto_zero.mp hActual)
  have hRound (n : ℕ) : toAmp c (y n) =ᵐ[volume] S n (f n) := toAmp_toEnergy c _
  have hyA (n : ℕ) : Amplitude (toAmp c (y n)) :=
    (amplitude_congr (hRound n)).mpr (hS n (hf n).1)
  have hApproxAmp : Tendsto (fun n => ampLp (toAmp c (y n))) atTop (𝓝 (p + ampLp a)) :=
    hApprox.congr fun n => (ampLp_congr (hyA n) (hS n (hf n).1) (hRound n)).symm
  obtain ⟨_, _, hCentre⟩ := newton_strong_centre c
  obtain ⟨hz, hToZ⟩ := orbit_kick_amplitude_limit c (fun n => (hPhysical n).2.1)
    (hCentre (hu.1 2)).1 hNearY hyA hApproxAmp.cauchySeq
  exact ⟨hz, (tendsto_nhds_unique hApproxAmp hToZ) ▸ hActual⟩

/-- At fixed amplitude-core inputs, the physical kick tangent tends strongly
to the polarization of the uncut centre, with the incident direction restored. -/
theorem orbit_kick_polar {c : Constants} (A : Shear c) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) {u v : Amp}
    (hu : AmpCore c u) (hv : AmpCore c v) :
    Amplitude (toAmp c (newtonStrongCentre c (u + v) - newtonStrongCentre c u -
      newtonStrongCentre c v + v)) ∧
    Tendsto (fun n => normAmp ((kickTangent A (hl n) (toAmp c u)).direct (toAmp c v) -
      toAmp c (newtonStrongCentre c (u + v) - newtonStrongCentre c u -
        newtonStrongCentre c v + v))) atTop (𝓝 0) := by
  have huv : AmpCore c (u + v) := ⟨fun m => x_add (hu.1 m) (hv.1 m),
    by rw [toAmp_add]; exact amplitude_add hu.2 hv.2⟩
  obtain ⟨hCuv, hUV⟩ := orbit_kick_centre_limit A hL hl huv
  obtain ⟨hCu, hU⟩ := orbit_kick_centre_limit A hL hl hu
  obtain ⟨hCv, hV⟩ := orbit_kick_centre_limit A hL hl hv
  let a := toAmp c u
  let b := toAmp c v
  let T (n : ℕ) := (kickTangent A (hl n) a).direct b
  let z := toAmp c (newtonStrongCentre c (u + v) - newtonStrongCentre c u - newtonStrongCentre c v + v)
  have hT (n : ℕ) : Amplitude (T n) := mapValid (kickTangent A (hl n) a).continuous.1 hv.2
  have hz : Amplitude z := by
    dsimp only [z]
    rw [toAmp_add, toAmp_sub_eq, toAmp_sub_eq]
    exact amplitude_add (amplitude_sub (amplitude_sub hCuv hCu) hCv) hv.2
  have hLimitEq : ampLp z = ampLp (toAmp c (newtonStrongCentre c (u+v))) -
      ampLp (toAmp c (newtonStrongCentre c u)) - ampLp (toAmp c (newtonStrongCentre c v)) + ampLp b := by
    dsimp only [z]
    rw [toAmp_add, toAmp_sub_eq, toAmp_sub_eq,
      ampLp_add (amplitude_sub (amplitude_sub hCuv hCu) hCv) hv.2,
      ampLp_sub (amplitude_sub hCuv hCu) hCv, ampLp_sub hCuv hCu]
  have hFinite (n : ℕ) : ampLp (T n) = ampLp (scaleKickCentre A (L n) (a + b)) -
      ampLp (scaleKickCentre A (L n) a) - ampLp (scaleKickCentre A (L n) b) + ampLp b := by
    let S (x : Amp) := scaleKickCentre A (L n) x
    have hValid {x : Amp} (hx : Amplitude x) : Amplitude (S x) := by
      simpa only [S, sub_add_cancel] using amplitude_add (orbit_drift_valid A (hl n) x) hx
    have he : S (a + b) - S a - S b =ᵐ[volume] T n - b := by
      have hPolar : S (a + b) - (a + b) - (S a - a) - (S b - b) =ᵐ[volume] T n - b := by
        simpa only [S, scaleKickCentre, dite_eq_left (hl n), QuadraticMap.polar] using
          response_drift_polar_tangent A (hl n) hu.2 hv.2
      have hCancel : S (a + b) - S a - S b =
          S (a + b) - (a + b) - (S a - a) - (S b - b) := by abel
      rw [hCancel]
      exact hPolar
    have hEq := ampLp_congr (amplitude_sub (amplitude_sub (hValid (amplitude_add hu.2 hv.2))
      (hValid hu.2)) (hValid hv.2)) (amplitude_sub (hT n) hv.2) he
    rw [ampLp_sub (amplitude_sub (hValid (amplitude_add hu.2 hv.2)) (hValid hu.2)) (hValid hv.2),
      ampLp_sub (hValid (amplitude_add hu.2 hv.2)) (hValid hu.2), ampLp_sub (hT n) hv.2] at hEq
    change ampLp (T n) = ampLp (S (a+b)) - ampLp (S a) - ampLp (S b) + ampLp b
    rw [hEq, sub_add_cancel]
  have hLimit : Tendsto (fun n => ampLp (T n)) atTop (𝓝 (ampLp z)) := by
    rw [hLimitEq]
    refine (((hUV.sub hU).sub hV).add_const (ampLp b)).congr fun n => ?_
    rw [toAmp_add, ← hFinite n]
  refine ⟨hz, (tendsto_iff_norm_sub_tendsto_zero.mp hLimit).congr fun n => ?_⟩
  rw [← ampLp_sub (hT n) hz, ampLp_norm (amplitude_sub (hT n) hz)]

end QG.Scalar.Dynamics.Einstein
