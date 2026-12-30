import QG.Scalar.Geometry.Normalization.FixedCalibration
import QG.Scalar.Geometry.Normalization.RecenterBlank
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
import QG.Scalar.Integration.Calibration.RegisteredReceiverSchedule

/-! The stationary scale derivative and fixed-stage covariance costs on
the original registered continuations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness
open Canonical Canonical.BH.Calibration Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof (normCongr covarianceDifference_totalWeight
  covarianceDifference_directionBound)

set_option maxHeartbeats 1200000

/-- Every native scale direction of a vacuum energy amplitude represents
zero in the ordinary amplitude Hilbert space. -/
theorem nativeScaleGen_zero {y v : Amp} (hy : Amplitude y) (hz : normAmp y = 0)
    (hgen : scaleGen (toAmp units y) v) : v =ᵐ[volume] 0 := by
  have hy₀ := norm_eq_zero_ae hy hz
  have hf : toAmp units y =ᵐ[volume] (0 : Amp) := by
    filter_upwards [hy₀] with k hk
    simp [toAmp, weightedAmp, hk]
  have hq (t : ℝ) (ht : 0 < 1 + t) :
      t⁻¹ • ((1 + t) • dilate (1 + t) (toAmp units y) - toAmp units y) =ᵐ[volume] (0 : Amp) := by
    have hd := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) ht.ne').ae hf
    filter_upwards [hf, hd] with k hk hdk
    change toAmp units y ((1 + t) • k) = 0 at hdk
    have he : dilate (1 + t) (toAmp units y) k = 0 := by
      funext i
      simp [dilate, hdk]
    simp only [Pi.smul_apply, Pi.sub_apply, hk, he, Pi.zero_apply, smul_zero, sub_self]
  have hc : ContinuousAt (fun t : ℝ => 1 + t) (0 : ℝ) :=
    (continuous_const.add continuous_id).continuousAt
  have hpos : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < 1 + t := by
    have hT : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
      have h' : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 (1 + 0)) := hc
      simpa only [add_zero] using h'
    have hN : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t :=
      hT.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact hN.filter_mono nhdsWithin_le_nhds
  have hlim : Tendsto (fun _ : ℝ => normAmp (-v)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine hgen.2.2.congr' ?_
    filter_upwards [hpos] with t ht
    rw [← zero_sub v]
    exact normCongr ((hq t ht).sub EventuallyEq.rfl)
  have hnorm : normAmp (-v) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have he := norm_eq_zero_ae (amplitude_neg hgen.1) hnorm
  filter_upwards [he] with k hk
  exact neg_eq_zero.mp hk

/-- The stationary lift at the entrance comes from the same small
stationary class as the analytic covariance branch. -/
def stationaryCalibrationBranch (E : StationaryEnergy units)
    {y : Amp} {z : Aux} {δ : ℝ} (hy : SmoothEnergy y) (hsize : xNorm 6 y ≤ δ)
    (hδ : δ < E.radius) (hz : Energy.Stationary units y 0 z)
    (hsmall : SmallBranch.smallAux E.stationaryBranch.auxRadius z) : Branch y z where
  lift := E.lift
  base := (E.stationaryBranch.unique y
    ⟨hy 2, ((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans hsize).trans_lt hδ⟩ hy z hz hsmall).symm
  stationarity := (E.calibrationBranch hy hsize hδ).stationarity
  smooth := (E.calibrationBranch hy hsize hδ).smooth

/-- The order-two derivative of the actual scale orbit fixes the ADM
mass derivative on the affine packet. Local membership of the dilated
auxiliary in the stationary uniqueness class is used at each scale. -/
theorem stationaryCalibration_scale_deriv (E : StationaryEnergy units)
    {y v : Amp} {z : Aux} (M : Branch y z) (hLift : M.lift = E.lift)
    (hy : SmoothEnergy y) (hball : inBall E.radius y) (hv : SmoothEnergy (toEnergy units v))
    (hstationary : Energy.Stationary units y 0 z)
    (hsmall : ∀ᶠ t : ℝ in 𝓝 0,
      SmallBranch.smallAux E.stationaryBranch.auxRadius (dilatedAux (1 + t) z))
    (hscale : HasDerivAt (fun t : ℝ => coordinates 2 (dilatedEnergy (1 + t) y))
      (coordinates 2 (toEnergy units v)) 0) :
    HasDerivAt (M.energy ∘ packet y v) (M.energy y) 0 := by
  let q (t : ℝ) := dilatedEnergy (1 + t) y
  have hq₀ : q 0 = y := by
    funext k i
    simp [q, dilatedEnergy]
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, 1 + t ∈ Set.Icc (1 / 4 : ℝ) 4 := by
    have hc : ContinuousAt (fun t : ℝ => 1 + t) (0 : ℝ) :=
      (continuous_const.add continuous_id).continuousAt
    apply hc.eventually_mem
    simpa only [add_zero] using Icc_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 4)
  have hSmooth : ∀ᶠ t in 𝓝 (0 : ℝ), SmoothEnergy (q t) :=
    hNear.mono fun t ht m => (dilatedEnergy_X_active ht (hy m)).1
  have hCoord : Tendsto (fun t : ℝ => coordinates 2 (q t)) (𝓝 0) (𝓝 (coordinates 2 y)) := by
    have hc : Tendsto (fun t : ℝ => coordinates 2 (q t)) (𝓝 0) (𝓝 (coordinates 2 (q 0))) :=
      hscale.continuousAt
    rwa [hq₀] at hc
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), inBall E.radius (q t) := by
    let C := Real.sqrt (Fintype.card Component)
    have hlim : Tendsto (fun t : ℝ => C * ‖coordinates 2 (q t) - coordinates 2 y‖) (𝓝 0) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using (hCoord.sub (tendsto_const_nhds (x := coordinates 2 y))).norm.const_mul C
    filter_upwards [hSmooth, hlim.eventually (gt_mem_nhds (sub_pos.mpr hball.2))] with t ht hnear
    have he : q t = y + (q t - y) := by abel
    refine ⟨ht 2, ?_⟩
    calc
      xNorm 2 (q t) ≤ xNorm 2 y + xNorm 2 (q t - y) := by
        conv_lhs => rw [he]
        exact xNorm_add_le (hy 2) (x_sub (ht 2) (hy 2))
      _ ≤ xNorm 2 y + C * ‖coordinates 2 (q t) - coordinates 2 y‖ := by
        rw [← coordinates_sub (ht 2) (hy 2)]
        exact add_le_add_right (xNorm_le_coordinates (x_sub (ht 2) (hy 2))) _
      _ < E.radius := by linarith
  have hOrbit : (fun t : ℝ => E.e (coordinates 2 (q t))) =ᶠ[𝓝 0]
      fun t => (1 + t) * M.energy y := by
    filter_upwards [hNear, hSmooth, hb, hsmall] with t ht hts htb ha
    have hpos : 0 < 1 + t := lt_of_lt_of_le (by norm_num) ht.1
    have haux := E.stationaryBranch.unique (q t) htb hts _
      (stationary_dilated hpos hstationary) ha
    change dilatedAux (1 + t) z = E.lift (q t) at haux
    rw [(E.constrained (q t) htb hts).2.2.1]
    change Energy.action units (q t) 0 (E.lift (q t)) = _
    rw [← haux]
    change Energy.action units (dilatedEnergy (1 + t) y) 0 (dilatedAux (1 + t) z) = _
    rw [action_dilated hpos, Branch.energy, M.base]
  have hdiff := (E.energy_analytic _ (by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm (hy 2)).trans_lt hball.2)).differentiableAt.hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ => (1 + t) * M.energy y) (M.energy y) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const (M.energy y))
  have hslope : (fderiv ℝ E.e (coordinates 2 y)) (coordinates 2 (toEnergy units v)) = M.energy y :=
    (hdiff.comp_hasDerivAt_of_eq 0 hscale (congrArg (coordinates 2) hq₀.symm)).unique
      (hr.congr_of_eventuallyEq hOrbit)
  have hPacketCoord : HasDerivAt (fun t : ℝ => coordinates 2 (packet y v t))
      (coordinates 2 (toEnergy units v)) 0 := by
    simp only [packet, coordinates_add (hy 2) (x_smul _ (hv 2)), coordinates_smul _ (hv 2)]
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const
      (coordinates 2 (toEnergy units v))).const_add (coordinates 2 y))
  rw [← hslope]
  refine (hdiff.comp_hasDerivAt_of_eq 0 hPacketCoord (by simp [packet])).congr_of_eventuallyEq ?_
  have hPacketBall : ∀ᶠ t : ℝ in 𝓝 0, inBall E.radius (packet y v t) := by
    have hj : Tendsto (fun t : ℝ => |t| * xNorm 2 (toEnergy units v)) (𝓝 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ => |t| * xNorm 2 (toEnergy units v)) (𝓝 0)
          (𝓝 (|(0 : ℝ)| * xNorm 2 (toEnergy units v))) :=
        ((continuous_abs.mul continuous_const).continuousAt :
          ContinuousAt (fun t : ℝ => |t| * xNorm 2 (toEnergy units v)) 0)
      simpa only [abs_zero, zero_mul] using hc
    filter_upwards [hj.eventually (gt_mem_nhds (sub_pos.mpr hball.2))] with t ht
    have hbound := xNorm_add_le (hy 2) (x_smul t (hv 2))
    rw [xNorm_smul _ (hv 2)] at hbound
    exact ⟨x_add (hy 2) (x_smul t (hv 2)), hbound.trans_lt (by linarith)⟩
  filter_upwards [hPacketBall] with t ht
  simp only [Function.comp_apply, Branch.energy, hLift]
  exact (E.constrained _ ht (fun m => x_add (hy m) (x_smul t (hv m)))).2.2.1.symm


section Continuation

variable {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
  (A : Canonical.BH.Continuation g J) (p : Prior) (a : ℝ) (n : ℕ)

/-- Keep the prior tangent and the exact finite projected covariance.
At zero entrance the isometry gives an empty signed difference. -/
def nativeCalibrationDifference
    (isometric : normAmp (A.y a) = 0 →
      ∀ f, Amplitude f → normAmp ((A.tangent a p.date).direct f) = normAmp f)
    (regular : normAmp (A.y a) ≠ 0 → ∀ i : Fin (p.count n),
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e i)))) :
    Difference p n (A.tangent a p.date) :=
  if h : normAmp (A.y a) = 0 then
    isometricCovarianceDifference p n (A.tangent a p.date) (isometric h)
  else covarianceDifference p n (A.tangent a p.date) (regular h)

variable (isometric : normAmp (A.y a) = 0 →
    ∀ f, Amplitude f → normAmp ((A.tangent a p.date).direct f) = normAmp f)
  (regular : normAmp (A.y a) ≠ 0 → ∀ i : Fin (p.count n),
    SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e i))) ∧
    SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e i))))

/-- The schedule's blank hypothesis holds on the original tangent
and for any representative of the given native scale direction. -/
theorem nativeCalibration_zero {v : Amp} (hgen : scaleGen (toAmp units (A.y a)) v)
    (hzero : normAmp (A.y a) = 0) :
    (∀ i, (nativeCalibrationDifference A p a n isometric regular).weight i = 0) ∧
      v =ᵐ[volume] 0 := by
  refine ⟨?_, nativeScaleGen_zero ((amplitude_norm_of_order ((A.lift a).2.1 0)).1) hzero hgen⟩
  rw [nativeCalibrationDifference, dite_eq_left hzero]
  intro i
  exact Fin.elim0 i

/-- Positivity and the scale derivative are paid by the same stationary
lift used in the finite covariance Hessian. -/
theorem nativeCalibration_nonzero (E : StationaryEnergy units) {v : Amp}
    (M : Branch (A.y a) (A.a a)) (hLift : M.lift = E.lift)
    (hball : inBall E.radius (A.y a)) (hSmooth : SmoothEnergy (toEnergy units v))
    (hPositive : 0 < E.E (A.y a))
    (hsmall : ∀ᶠ t : ℝ in 𝓝 0,
      SmallBranch.smallAux E.stationaryBranch.auxRadius (dilatedAux (1 + t) (A.a a)))
    (hscale : HasDerivAt (fun t : ℝ => coordinates 2 (dilatedEnergy (1 + t) (A.y a)))
      (coordinates 2 (toEnergy units v)) 0) :
    0 < M.energy (A.y a) ∧
      HasDerivAt (M.energy ∘ packet (A.y a) v) (M.energy (A.y a)) 0 := by
  have hy := (A.lift a).2.1
  refine ⟨?_, stationaryCalibration_scale_deriv E M hLift hy hball hSmooth
    (A.lift a).2.2.2.2.2.1 hsmall hscale⟩
  rwa [Branch.energy, hLift, StationaryEnergy.lift, ← (E.constrained (A.y a) hball hy).2.2.1]

end Continuation


/-- At a fixed stage both the mass multiplier and every transported
annular reading have one compact-date budget, hence a uniform eventual
subpower bound. A positive mass floor is needed only off the blank. -/
theorem nativeCalibration_compact_cost (E : StationaryEnergy units)
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ δ > 0, δ < E.radius ∧
      ∀ (_hsize : ∀ a ∈ K, xNorm 6 (A.y a) ≤ δ)
        (isometric : ∀ a ∈ K, normAmp (A.y a) = 0 →
          ∀ f, Amplitude f → normAmp ((A.tangent a prior.date).direct f) = normAmp f)
        (regular : ∀ a ∈ K, normAmp (A.y a) ≠ 0 → ∀ i : Fin (prior.count n),
          SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ∧
          SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))))
        {U e₀ V : ℝ}, 0 ≤ U → 0 < e₀ →
        (∀ a ∈ K, normAmp (A.y a) ≠ 0 → ∀ i : Fin (prior.count n),
          xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ≤ U ∧
          xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))) ≤ U) →
        (∀ a ∈ K, normAmp (A.y a) ≠ 0 → e₀ ≤ E.E (A.y a)) →
        ∀ {c : Constants} {x : Realized c} {w : Field x}
          (T : ∀ a ∈ K, Control prior w A a n),
        (∀ a (ha : a ∈ K), (T a ha).diff =
          nativeCalibrationDifference A prior a n (isometric a ha) (regular a ha)) →
        (∀ a (ha : a ∈ K), (T a ha).mass.lift = E.lift) →
        (∀ a (ha : a ∈ K), Amplitude (T a ha).velocity ∧ normAmp (T a ha).velocity ≤ V) →
        (∃ M > 0, ∀ a (ha : a ∈ K), |multiplier (T a ha).diff (T a ha).mass| ≤ M) ∧
        (∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a (ha : a ∈ K),
          |multiplier (T a ha).diff (T a ha).mass| ≤ R ^ ε) ∧
        ∃ C : Amp → ℝ, ∀ f, Annular f →
          (∀ a (ha : a ∈ K), ∀ t ∈ K, |relative (T a ha) t f| ≤ C f) ∧
          ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a (ha : a ∈ K), ∀ t ∈ K,
            |relative (T a ha) t f| ≤ R ^ ε := by
  obtain ⟨δ, hδ₀, hδ, H, hH, hHess⟩ := E.calibration_hessian_uniform
  refine ⟨δ, hδ₀, hδ, ?_⟩
  intro hsize iso reg U e₀ V hU he₀ orderSix floor c x w T hdiff hlift hvel
  obtain ⟨L, hL, hnorm⟩ := continuation_prior_inverse_norm A hK
  let W : ℝ := prior.count n
  let Eₙ := (2 + W * L ^ 2) * U
  let cost := W * (H * Eₙ ^ 2) / (2 * e₀)
  let M := max 1 cost
  have hEₙ : 0 ≤ Eₙ := by dsimp [Eₙ, W]; positivity
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hWeights (a : ℝ) (ha : a ∈ K) :
      (∑ j, |(T a ha).diff.weight j|) ≤ W := by
    by_cases hn : normAmp (A.y a) = 0
    · rw [hdiff a ha, nativeCalibrationDifference, dite_eq_left hn]
      change (∑ j : Fin 0, |(Fin.elim0 j : ℝ)|) ≤ W
      rw [Fin.sum_univ_zero]
      exact Nat.cast_nonneg _
    · rw [hdiff a ha, nativeCalibrationDifference, dite_eq_right hn, covarianceDifference_totalWeight]
  have hRays (a : ℝ) (ha : a ∈ K) : ∀ j : Fin (T a ha).diff.size,
      xNorm 6 (toEnergy units ((T a ha).diff.dir j)) ≤ Eₙ := by
    by_cases hn : normAmp (A.y a) = 0
    · rw [hdiff a ha, nativeCalibrationDifference, dite_eq_left hn]
      intro j
      exact Fin.elim0 j
    · rw [hdiff a ha, nativeCalibrationDifference, dite_eq_right hn]
      exact covarianceDifference_directionBound prior n 6 (A.tangent a prior.date)
        (reg a ha hn) (fun i => hnorm a ha i) (orderSix a ha hn)
  have hMultiplier (a : ℝ) (ha : a ∈ K) :
      |multiplier (T a ha).diff (T a ha).mass| ≤ M := by
    by_cases hn : normAmp (A.y a) = 0
    · have hz : ∀ j, (T a ha).diff.weight j = 0 := by
        rw [hdiff a ha, nativeCalibrationDifference, dite_eq_left hn]
        intro j
        exact Fin.elim0 j
      rw [blank _ _ hz, abs_zero]
      exact hM.le
    · let D := (T a ha).diff
      let B := (T a ha).mass
      have hy := (A.lift a).2.1
      have hb : inBall E.radius (A.y a) := ⟨hy 2,
        ((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans (hsize a ha)).trans_lt hδ⟩
      have hEnergy : B.energy = (E.calibrationBranch hy (hsize a ha) hδ).energy := by
        funext y
        simp only [B, Branch.energy, hlift a ha, StationaryEnergy.calibrationBranch]
      have hHessian : B.hessian = (E.calibrationBranch hy (hsize a ha) hδ).hessian := by
        unfold Branch.hessian
        rw [hEnergy]
      have hmass : e₀ ≤ B.energy (A.y a) := by
        rw [hEnergy]
        exact (floor a ha hn).trans_eq (E.constrained (A.y a) hb hy).2.2.1
      have hBound := mass_multiplier_bound D B hH.le hEₙ he₀ hmass
        (fun i => by rw [hHessian]; exact hHess hy (hsize a ha) (D.regular i).2) (hRays a ha)
      refine hBound.trans ((div_le_div_of_nonneg_right ?_ (by positivity)).trans (le_max_right 1 cost))
      exact mul_le_mul_of_nonneg_right (hWeights a ha) (by positivity)
  refine ⟨⟨M, hM, hMultiplier⟩, ?_, ?_⟩
  · intro ε hε
    filter_upwards [(tendsto_rpow_atTop hε).eventually_ge_atTop M] with R hR a ha
    exact (hMultiplier a ha).trans hR
  · obtain ⟨L', _, C, _, hRel⟩ :=
      relative_reading_bound A prior hK n T hM.le hMultiplier hvel hWeights hRays
    refine ⟨fun f => M * (2 * (L' * V) * normAmp f) + W * (C f * Eₙ ^ 2) / 2, ?_⟩
    intro f hf
    refine ⟨fun a ha t ht => hRel a ha t ht f hf, fun ε hε => ?_⟩
    filter_upwards [(tendsto_rpow_atTop hε).eventually_ge_atTop _] with R hR a ha t ht
    exact (hRel a ha t ht f hf).trans hR


section RegisteredPair

open QG.Approximation

variable {c : Constants} {P : WeightedAxes} {m : ℕ}
  {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
  {o : OperatingData completedHilbert}
  {J : ℝ} {barrier : ScalarModel.BH.Barrier} (prior : Prior)
  (B : Canonical.BH.System (Fields.field F.finalLaws p o)
    (registeredFactors F p o) J barrier)

/-- The zero and nonzero inputs to the receiver schedule, on its original
two references and the same branch and scale direction at every stage. -/
theorem registeredNativeCalibration_scheduleInputs (E : Bool → StationaryEnergy units)
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))
    (iso : ∀ i a, normAmp ((B.pair.ref i).evolution.y a) = 0 →
      ∀ f, Amplitude f → normAmp (((B.pair.ref i).evolution.tangent a prior.date).direct f) = normAmp f)
    (reg : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 → ∀ j : Fin (prior.count n),
      SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ∧
      SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a prior.date).inverse (Complex.I • prior.e j))))
    (hLift : ∀ i a n, (M i a n).lift = (E i).lift)
    (hStationary : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
      inBall (E i).radius ((B.pair.ref i).evolution.y a) ∧ 0 < (E i).E ((B.pair.ref i).evolution.y a) ∧
      (∀ᶠ t : ℝ in 𝓝 0, SmallBranch.smallAux (E i).stationaryBranch.auxRadius
        (dilatedAux (1 + t) ((B.pair.ref i).evolution.a a))) ∧
      HasDerivAt (fun t : ℝ =>
        Canonical.BH.RegularFlow.coordinates 2 (dilatedEnergy (1 + t) ((B.pair.ref i).evolution.y a)))
        (Canonical.BH.RegularFlow.coordinates 2 (toEnergy units (v i a n))) 0) :
    let D := fun i a n => nativeCalibrationDifference (B.pair.ref i).evolution prior a n (iso i a) (reg i a n)
    (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 →
      (∀ j, (D i a n).weight j = 0) ∧ v i a n =ᵐ[volume] 0) ∧
    (∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
      0 < (M i a n).energy ((B.pair.ref i).evolution.y a) ∧
      HasDerivAt ((M i a n).energy ∘ packet ((B.pair.ref i).evolution.y a) (v i a n))
        ((M i a n).energy ((B.pair.ref i).evolution.y a)) 0) := by
  refine ⟨fun i a n hz => nativeCalibration_zero (B.pair.ref i).evolution prior a n _ _ (hScale i a n) hz, ?_⟩
  intro i a n hn
  obtain ⟨hBall, hPos, hAux, hDeriv⟩ := hStationary i a n hn
  exact nativeCalibration_nonzero (B.pair.ref i).evolution a (E i) (M i a n) (hLift i a n)
    hBall (hSmooth i a n) hPos hAux hDeriv

end RegisteredPair

end QG.Scalar.Integration
