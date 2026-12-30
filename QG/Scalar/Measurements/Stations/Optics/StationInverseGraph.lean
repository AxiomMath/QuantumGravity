import QG.Scalar.Measurements.Stations.Variation.StationVaryMatched
import QG.Scalar.Measurements.Stations.Variation.StationVaryHalf
import QG.Scalar.Measurements.Stations.Variation.StationVaryGrowth
import QG.Scalar.Measurements.Stations.Variation.StationVaryWeights
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Fields.Slices.SliceProbeEnergy

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations Set Metric

set_option autoImplicit false

open Filter MeasureTheory
open scoped ComplexConjugate
open QG.Scalar.Geometry (AmpCore boundedReal_congr weighted_amplitude_of_X)
open QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)
open QG.Scalar.Geometry.Dirichlet (amplitude_velocity x_sub)
open private amplitude_congr norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem inverseGraph_half_input {q : Amp} (hq : SmoothEnergy q) :
    normAmp (weightedAmp q (fun p => Real.sqrt (ScalarModel.bracket p))) ≤
      Real.sqrt (xNorm 0 q * xNorm 1 q) := by
  let v := weightedAmp q (fun p => Real.sqrt (ScalarModel.bracket p))
  have hq₀ : Amplitude q := by simpa only [X, xWeight_zero_eq] using hq 0
  have hq₁ : Amplitude (xWeight 1 q) := hq 1
  have hv : Amplitude v := by
    apply (weighted_amplitude_of_X (hq 1) (B := 1) (by unfold ScalarModel.bracket; fun_prop) ?_).1
    intro p
    rw [abs_of_nonneg (Real.sqrt_nonneg _), one_mul, pow_one]
    have hBracket : 1 ≤ ScalarModel.bracket p :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hPair : pairAmp v v = pairAmp (xWeight 1 q) q := by
    apply integral_congr_ae
    refine Eventually.of_forall fun p => Finset.sum_congr rfl fun j _ => ?_
    have hRoot : Real.sqrt (ScalarModel.bracket p) * Real.sqrt (ScalarModel.bracket p) =
        ScalarModel.bracket p := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hRootC := congrArg Complex.ofReal hRoot
    push_cast at hRootC
    simp only [v, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
      Complex.conj_ofReal, pow_one]
    calc
      _ = ((Real.sqrt (ScalarModel.bracket p) : ℂ) * (Real.sqrt (ScalarModel.bracket p) : ℂ)) *
          (q p j * conj (q p j)) := by ring
      _ = _ := by rw [hRootC]; ring
  have hBound := (Complex.abs_re_le_norm _).trans (pair_bound hq₁ hq₀)
  rw [← hPair, pair_norm_sq hv, ← Complex.ofReal_pow, Complex.ofReal_re,
    abs_of_nonneg (sq_nonneg _), mul_comm] at hBound
  exact Real.le_sqrt_of_sq_le
    (by simpa only [xNorm, xWeight_zero_eq] using hBound)

private theorem inverseGraph_weighted_part (c : Constants) {b W : ℝ} (hb : 0 ≤ b)
    (hW : ∀ {u : Amp}, X 2 u →
      normAmp (toAmp c (vectorField u)) ≤ W *
        normAmp (weightedAmp u (fun p => Real.sqrt (ScalarModel.bracket p))))
    {u : Amp} (hu : X 2 u) :
    let v := weightedAmp (toAmp c u) (fun p => b*‖p‖)
    Amplitude v ∧ normAmp v ≤ b*W * normAmp (weightedAmp u (fun p => Real.sqrt (ScalarModel.bracket p))) := by
  have hValid := amplitude_velocity c hu
  have hEq : weightedAmp (toAmp c u) (fun p => b*‖p‖) =
      ((b:ℂ)*Complex.I) • toAmp c (vectorField u) := by
    funext p j
    simp only [weightedAmp, toAmp, vectorField, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul,
      smul_eq_mul]
    let a : ℂ := ((Real.sqrt (c.hbar * ‖p‖))⁻¹ : ℝ)
    change (b:ℂ) * ‖p‖ * (a * u p j) =
      (b:ℂ) * Complex.I * (a * (-Complex.I * ‖p‖ * u p j))
    have hPhase : Complex.I * (-Complex.I) = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc
      _ = (Complex.I * (-Complex.I)) * ((b:ℂ) * ‖p‖ * (a * u p j)) := by rw [hPhase, one_mul]
      _ = _ := by ring
  dsimp only
  rw [hEq]
  have hv := amplitude_smul ((b:ℂ)*Complex.I) hValid
  refine ⟨hv, ?_⟩
  rw [← ampLp_norm hv, ampLp_smul _ hValid, norm_smul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb, ampLp_norm hValid]
  exact (mul_le_mul_of_nonneg_left (hW hu) hb).trans_eq (by ring)

/-- The physical first graph follows from the actual reverse tangent on
a small restarted seed. Its constant precedes the date and the input. -/
theorem stationInverseGraph {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {τ : ℝ} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p),
    (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∃ K ≥ (1:ℝ), ∀ θ ∈ closedBall p B.r, ∀ t ∈ Icc 0 (τ/2),
    ∀ f : Amp, Amplitude f → SmoothEnergy (toEnergy c f) →
    let z := (S [(B.z θ,t)]).inverse f
    let y := weightedAmp z (fun p => 1+b*‖p‖)
    let q := toEnergy c f
    Amplitude y ∧ normAmp y ≤ K*(normAmp f + Real.sqrt (xNorm 0 q * xNorm 1 q)) := by
  let r := 3*τ/4
  have hr : 0 < r := by dsimp only [r]; positivity
  have hGrow : 1 ≤ Φ.growth := Φ.bound_ge_one.trans Φ.sizes.2.2.1
  have hGrowPos := zero_lt_one.trans_le hGrow
  obtain ⟨dMatch, hdMatch, _, C₁, _, A, hA, hMatch⟩ := stationVary_matched hΦ hr
  obtain ⟨dGrowth, hdGrowth, hdGrowthSize, C₂, hC₂, hGrowth⟩ :=
    stationVary_growth Φ hr (R := 1) zero_lt_one
  let d := min dMatch (min (dGrowth/Φ.growth) (Φ.time/r))
  have hd : 0 < d := lt_min hdMatch
    (lt_min (div_pos hdGrowth hGrowPos) (div_pos Φ.sizes.2.1 hr))
  have hdGrowth' : d ≤ dGrowth/Φ.growth := (min_le_right _ _).trans (min_le_left _ _)
  have hdSize : d ≤ Φ.size :=
    (hdGrowth'.trans (div_le_self hdGrowth.le hGrow)).trans hdGrowthSize
  have hTime : r ≤ Φ.time/d := by
    have hdTime : d ≤ Φ.time/r := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ hd).mpr (by
      simpa only [mul_comm] using (le_div_iff₀ hr).mp hdTime)
  refine ⟨d, hd, ?_⟩
  intro χ hχ p b B hSize
  have hb : 0 < b := B.spans.1
  obtain ⟨W, hWge, hW, _⟩ := stationVary_weights c hb
  let K := max A (b*W*(2*C₂))
  refine ⟨K, hA.trans (le_max_left _ _), ?_⟩
  intro θ hθ t ht f hf hq z y q
  let seed := energyData c (B.z θ)
  have hSeed : SmoothEnergy seed := Canonical.CarrierLabels.smoothLabels c (B.z θ)
  have hSeedSmall : xNorm 6 seed ≤ d := (hSize θ hθ).le
  have hReg (s : ℝ) (hs : |s| = r) : Canonical.Regular e [(B.z θ,s)] := by
    apply (B.D θ).regular.2.2.2.2.2.2.2
    rw [B.slab]
    exact abs_lt.mp (hs.trans_lt (by dsimp only [r]; linarith only [hτ]))
  have htAbs : |t| < r := by
    rw [abs_of_nonneg ht.1]
    dsimp only [r]
    linarith only [ht.2, hτ]
  obtain ⟨T, U, htT, htU, hForward, hReverse, hBack, hAmplitude, _, hDirect⟩ :=
    hMatch (hSeedSmall.trans (min_le_left _ _)) (hReg (-r) (by rw [abs_neg, abs_of_pos hr]))
      (hReg r (abs_of_pos hr)) t (abs_lt.mp htAbs)
  have htPublic : |t| ≤ Φ.time/d := htAbs.le.trans hTime
  have hDynamics := Φ.dynamics hSeed hSeedSmall ⟨hd, hdSize⟩
  have hReached : SmoothEnergy (Φ.flow seed t) :=
    (hDynamics.1.2 t (abs_le.mp htPublic)).2.1
  have hReachedSmall : xNorm 6 (Φ.flow seed t) ≤ dGrowth :=
    (hDynamics.2.2 t htPublic).1.trans
      (by simpa only [mul_comm] using (le_div_iff₀ hGrowPos).mp hdGrowth')
  have htReverse : |-t| ≤ U := by
    rw [abs_neg]
    linarith only [abs_nonneg t, htU]
  let reverse (u : Amp) := Φ.tangent (Φ.flow seed t) u (-t)
  let w := reverse q
  have hEqF : toAmp c q =ᵐ[volume] f := QG.Scalar.Fields.toAmp_toEnergy c f
  have hqCore : AmpCore c q := ⟨hq, amplitude_congr hEqF.symm hf⟩
  have hwCore : AmpCore c w := ((hReverse.physical hqCore).1 (-t) htReverse).1
  have hRoundTrip : Φ.tangent seed w t =ᵐ[volume] q := by
    simpa only [neg_neg] using hReverse.inverse hForward (t := -t) (by rwa [abs_neg])
      (by rw [abs_neg]; exact htT.le) hBack hq
  let R := S [(B.z θ,t)]
  have hImage : R.direct (toAmp c w) =ᵐ[volume] f := by
    refine (hDirect.self_of_nhds w hwCore).trans (EventuallyEq.trans ?_ hEqF)
    refine hRoundTrip.mono fun p hp => ?_
    change (Real.sqrt (c.hbar * ‖p‖))⁻¹ • Φ.tangent seed w t p =
      (Real.sqrt (c.hbar * ‖p‖))⁻¹ • q p
    rw [hp]
  have hInv : z =ᵐ[volume] toAmp c w :=
    (boundedReal_congr R.continuous.2 hf (mapValid R.continuous.1 hwCore.2) hImage.symm).trans
      ((R.onto _ hwCore.2).2)
  have hMap (u : Amp) (hu : SmoothEnergy u) :
      X 2 (reverse u) ∧ normAmp (reverse u) ≤ C₂*normAmp u ∧
        xNorm 2 (reverse u) ≤ C₂*xNorm 2 u := by
    obtain ⟨hSmooth, hNorm⟩ := (hGrowth hReached hReachedSmall (-t)
      (by rw [abs_neg]; exact htAbs.le)).2.2 hu
    exact ⟨hSmooth 2, hNorm⟩
  have hSub (u v : Amp) (hu : SmoothEnergy u) (hv : SmoothEnergy v) :
      reverse (u-v) =ᵐ[volume] reverse u - reverse v := by
    by_cases htZero : t = 0
    · have hZero (a : Amp) (ha : SmoothEnergy a) : reverse a =ᵐ[volume] a := by
        simpa only [reverse, htZero, neg_zero] using hReverse.initial a ha
      exact (hZero (u-v) (fun n => x_sub (hu n) (hv n))).trans
        ((hZero u hu).sub (hZero v hv)).symm
    · have hStrict : |-t| < U := by
        rw [abs_neg]
        linarith only [abs_pos.mpr htZero, htU]
      simpa only [reverse, neg_smul, one_smul, sub_eq_add_neg, add_comm] using
        hReverse.linear hStrict hv hu (-1)
  have hHalf := stationVary_half (zero_le_one.trans hC₂) reverse hMap hSub hq
  let extra := weightedAmp z (fun p => b*‖p‖)
  let ww := weightedAmp (toAmp c w) (fun p => b*‖p‖)
  have hWeighted : extra =ᵐ[volume] ww :=
    hInv.mono fun p hp => by simp only [extra, ww, weightedAmp, hp]
  obtain ⟨hw, hwBound⟩ := inverseGraph_weighted_part c hb.le hW (hwCore.1 2)
  have hExtra := amplitude_congr hWeighted.symm hw
  have hz := mapValid R.continuous.2 hf
  have hy : y = z + extra := by
    funext p j
    simp only [y, extra, weightedAmp, Pi.smul_apply, Pi.add_apply, add_smul, one_smul]
  have hzBound : normAmp z ≤ A*normAmp f := (hAmplitude.self_of_nhds.2 f hf).2
  rw [hy]
  refine ⟨amplitude_add hz hExtra, ?_⟩
  calc
    _ ≤ normAmp z + normAmp extra := norm_add_le_amp hz hExtra
    _ ≤ A*normAmp f + b*W*normAmp (weightedAmp w (fun p => Real.sqrt (ScalarModel.bracket p))) :=
      add_le_add hzBound ((normCongr hWeighted).le.trans hwBound)
    _ ≤ A*normAmp f + b*W*(2*C₂*Real.sqrt (xNorm 0 q*xNorm 1 q)) := by
      have hWC := mul_nonneg hb.le (zero_le_one.trans hWge)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hHalf.trans (mul_le_mul_of_nonneg_left (inverseGraph_half_input hq)
          (mul_nonneg zero_le_two (zero_le_one.trans hC₂)))) hWC)
    _ = A*normAmp f + (b*W*(2*C₂))*Real.sqrt (xNorm 0 q*xNorm 1 q) := by ring
    _ ≤ K*normAmp f + K*Real.sqrt (xNorm 0 q*xNorm 1 q) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
