import QG.Scalar.Measurements.Area.Synthesis.AngularTail
import QG.Scalar.Measurements.Area.Synthesis.ConcreteFar
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Rapid one-body projection and the physical far tail on the marked inverse. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement
open QG.Scalar.Measurements.Area.Cone QG.Scalar.Measurements.Area.Physical
open QG.Scalar.Geometry.NativeCoherentAnalytic
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

open private dialScreen_valid dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private inverseScreen inverseScreen_rep momentumCut_norm_le
  from QG.Scalar.Measurements.Area.Synthesis.Projection
open private norm_congr from QG.Scalar.Geometry.Flow.Composition
open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private norm_le_bracket from QG.Geometry.Constraints.WeightedEvaluation

private theorem screen_norm_sub (u v : dialScreen) :
    normAmp (frameRep (u : RealFrameAmbient) - frameRep (v : RealFrameAmbient)) = ‖u - v‖ := by
  rw [← ampLp_norm (amplitude_sub (dialScreen_valid u) (dialScreen_valid v)),
    ampLp_sub (dialScreen_valid u) (dialScreen_valid v), dialScreen_rep, dialScreen_rep]
  rfl

private theorem momentumCut_rapid (c : Constants) (v : dialScreen)
    (hE : SmoothEnergy (toEnergy c (frameRep (v : RealFrameAmbient)))) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ T ≥ 1,
      ‖v - areaEnclosureScreenMomentum.P (Iic T) v‖ ≤ C * T ^ (-(k : ℤ)) := by
  let f := frameRep (v : RealFrameAmbient)
  let E := xWeight k (toEnergy c f)
  let d := Real.sqrt c.hbar
  have hd : 0 < d := Real.sqrt_pos.2 c.quantum
  refine ⟨d⁻¹ * normAmp E, mul_nonneg (inv_nonneg.mpr hd.le) (Real.sqrt_nonneg _), fun T hT => ?_⟩
  let ω (p : Space3) := bracket p ^ k * Real.sqrt (c.hbar * ‖p‖)
  let w (p : Space3) := if T < ‖p‖ then (ω p)⁻¹ else 0
  have hω : Measurable ω := by unfold ω bracket; fun_prop
  have hw : Measurable w := (hω.inv).ite (measurableSet_lt measurable_const continuous_norm.measurable)
    measurable_const
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hBound (p : Space3) : |w p| ≤ d⁻¹ * T ^ (-(k : ℤ)) := by
    by_cases hp : T < ‖p‖
    · have hden : d * T^k ≤ ω p := by
        rw [show ω p = bracket p ^ k * Real.sqrt (c.hbar * ‖p‖) from rfl, mul_comm d]
        apply mul_le_mul
        · exact pow_le_pow_left₀ hT₀.le (hp.le.trans (norm_le_bracket p)) _
        · exact Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le (hT.trans hp.le))
        · exact hd.le
        · exact pow_nonneg (Real.sqrt_nonneg _) _
      have hpos := mul_pos hd (pow_pos hT₀ k)
      rw [show w p = (ω p)⁻¹ from ite_eq_left hp, abs_of_nonneg
        (inv_nonneg.mpr (hpos.le.trans hden)), zpow_neg, zpow_natCast, ← mul_inv]
      exact inv_anti₀ hpos hden
    · rw [show w p = 0 from ite_eq_right hp, abs_zero]
      positivity
  have hMask := dialScreenMask_rep (continuous_norm.measurable (measurableSet_Iic (a := T))) v
  have hEq : f - frameRep (areaEnclosureScreenMomentum.P (Iic T) v : RealFrameAmbient) =ᵐ[volume]
      weightedAmp E w := by
    rw [areaEnclosureScreenMomentum_mask _ measurableSet_Iic]
    filter_upwards [hMask] with p hp
    have hE' : E p = ω p • f p := by
      simp only [E, xWeight, toEnergy, weightedAmp, ω, mul_smul]
    by_cases hP : ‖p‖ ≤ T
    · rw [Pi.sub_apply, hp, indicator_of_mem (show p ∈ (fun p : Space3 => ‖p‖) ⁻¹' Iic T from hP)]
      rw [sub_self, weightedAmp, show w p = 0 from ite_eq_right (not_lt.mpr hP), zero_smul]
    · have hp₀ : 0 < ‖p‖ := hT₀.trans (lt_of_not_ge hP)
      have hω₀ : 0 < ω p := by
        have hb : 0 < bracket p := lt_of_lt_of_le hp₀ (norm_le_bracket p)
        exact mul_pos (pow_pos hb _) (Real.sqrt_pos.2 (mul_pos c.quantum hp₀))
      rw [Pi.sub_apply, hp, indicator_of_notMem (show p ∉ (fun p : Space3 => ‖p‖) ⁻¹' Iic T from hP),
        sub_zero, weightedAmp, show w p = (ω p)⁻¹ from ite_eq_left (lt_of_not_ge hP), hE',
        smul_smul, inv_mul_cancel₀ hω₀.ne', one_smul]
  rw [← screen_norm_sub, norm_congr hEq]
  exact (normAmp_weighted_le (hE k) hw (by positivity) hBound).trans_eq (by ring)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H H' : Harmonics} {I : Band}

/-- At every order the actual joint cutoff converges in the original
one-body amplitude norm, using smooth energy only for the momentum tail. -/
theorem projectedAmplitude_rapid (B : FlatInverse e H I)
    (hB : B.inverse = (markedModeInverse c I).inverse) {Y : Profile} (hY : B.Admitted Y)
    (k : ℕ) : ∃ C > (0 : ℝ), ∀ T ≥ 1,
      normAmp (B.test Y - projectedAmplitude c hY.1 T) ≤ C * T ^ (-(k : ℤ)) := by
  let v := inverseScreen c hY.1
  have hf : B.test Y = frameRep (v : RealFrameAmbient) := by
    rw [QG.Canonical.Null.FlatInverse.test, hB, ← inverseScreen_rep c hY.1]
  obtain ⟨C₁, hC₁, hAng⟩ := markedAngularCut_rapid c hY.1 k
  obtain ⟨C₂, hC₂, hRad⟩ := momentumCut_rapid c v (hf ▸ hY.2) k
  refine ⟨C₁+C₂+1, by positivity, fun T hT => ?_⟩
  let P := areaEnclosureScreenMomentum.P (Iic T)
  let u := angularScreenCut (2*I.center) T v
  change normAmp (B.test Y - frameRep (P u : RealFrameAmbient)) ≤ _
  rw [hf, screen_norm_sub]
  have hsplit : v - P u = (v - P v) + P (v - u) := by rw [map_sub]; abel
  rw [hsplit]
  calc
    _ ≤ ‖v - P v‖ + ‖P (v - u)‖ := norm_add_le _ _
    _ ≤ C₂ * T ^ (-(k : ℤ)) + C₁ * T ^ (-(k : ℤ)) :=
      add_le_add (hRad T hT) ((momentumCut_norm_le T _).trans (hAng T (zero_lt_one.trans_le hT)))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The concrete far-tail estimate with the actual joint projection
and the marked mode enclosure. The bounded commutant monomial approximation
is the synthesis input on these fixed projected amplitudes. -/
theorem interval_farTail_of_projected_white_monomials (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' (enclosureBand I))
    (hB : B.inverse = (markedModeInverse c I).inverse) (a : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary (sectors x.F) b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (species : Set Species) {Y : Profile} (hY : chosen species Y) (hAdmit : B.Admitted Y)
    {D : ℝ} (hD : 1 ≤ D) {m : ℝ} (hm : 1 < m)
    {U₀ : ℝ} (hMono : ∀ L ≥ 1, ∀ U ≥ max U₀ (1 + Real.log L), ∀ T ≥ 2, T ≤ U →
      ∀ k : ℕ, (k : ℝ) ≤ T → ∃ A : Op x.H,
        A ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
        ‖((sectors x.F).gaussian b).symm (sqRep Gaussian.law
          (fun y => whiteMonomialCoordinate b (projectedAmplitude c hAdmit.1 T)
            (projectedAmplitude_valid c hAdmit.1 T) (max 1 (normAmp (B.test Y))) y ^ k)) - A x.F.o‖ ≤
          Real.exp (-U^2) ∧ Real.log (1 + ‖A‖) ≤ U ^ D) :
    ∃ T₀ ≥ (2 : ℝ), ∃ C > (0 : ℝ), ∃ E > (0 : ℝ), ∀ L ≥ 1,
      ∀ Λ ≥ max T₀ (1 + Real.log L),
      let N := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
      let p := 4 * Λ ^ (2*D+2+2)
      let v := column w B L Y
      (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-p)), ENNReal.ofReal
        (u⁻¹ * areaPrimalColumn N u⁻¹ v v x.F.o)) ≤
        2 * (ENNReal.ofReal ((C * 4 ^ m) * (p ^ (1-m) / (m-1)) +
          2 * ‖v‖ ^ 2 * Real.exp (-(p / 2))) + ENNReal.ofReal (E * (1 + Real.log L)^5 / L)) := by
  let fT := projectedAmplitude c hAdmit.1
  have hNorm (T : ℝ) : normAmp (fT T) ≤ normAmp (B.test Y) := by
    rw [QG.Canonical.Null.FlatInverse.test, hB]
    exact projectedAmplitude_norm_le c hAdmit.1 T
  have hApprox (k : ℕ) : ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      normAmp (B.test Y - fT T) ≤ C * T ^ (-(k : ℤ)) := by
    obtain ⟨C, hC, hRate⟩ := projectedAmplitude_rapid B hB hAdmit k
    exact ⟨C, hC, eventually_atTop.2 ⟨1, hRate⟩⟩
  obtain ⟨T₀, hT₀, C, hC, E, hE, hFar⟩ := interval_farTail_of_concrete_white_monomials
    w B B' (2*I.center+3) a b hBoundary hAssigned species hY hAdmit hD hm fT
    (projectedAmplitude_valid c hAdmit.1) (Real.sqrt_nonneg _) (fun T _ => hNorm T) hApprox hMono
  refine ⟨T₀, hT₀, C, hC, E, hE, fun L hL Λ hΛ => hFar L hL Λ hΛ ?_⟩
  intro Z _ hZ
  rw [QG.Canonical.Null.FlatInverse.test, hB]
  exact inverse_enclosed B' hZ _

end QG.Scalar.Measurements.Area.Synthesis
