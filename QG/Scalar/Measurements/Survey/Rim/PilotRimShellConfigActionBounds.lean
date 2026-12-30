import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAuxNorm

/-! Direct estimates for the actual stationary position form. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open Set Metric Filter MeasureTheory Matrix
open scoped ENNReal Topology

open private configurationPlane configurationMetric configurationDifference_smooth
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAction
open private RimPlane rimConfigBase rimConfigDirection rimAuxDirection rimConfigLocal configurationLocal_read
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead
open private rimRatePrincipal from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigCoefficient
open private compactAux_iff from QG.Scalar.Geometry.Dirichlet.InverseHilbert

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

private theorem rimShell_localContinuous {c : Constants} {y : Amp} {a β : Aux} (q : TT)
    (hs : SmoothEnergy y) (hStat : Energy.Stationary c y 0 a) (hβ : QG.ScalarModel.variation β)
    (l : ℝ) :
    Continuous (fun x => rimConfigLocal c (rimConfigBase c y a x)
      (rimAuxDirection β x + l • rimConfigDirection c q x) (rimConfigDirection c q x)) := by
  let F := configurationPlane c y a q β
  let G := fun z : RimPlane => F z.1.1 (l*z.1.1+z.1.2) z.2 - F z.1.1 (l*z.1.1) z.2
  let I (x : Space3) : RimPlane := ((0,0),x)
  have hI : Continuous I := continuous_const.prodMk continuous_id
  have hPos (x : Space3) : 0 < (baseDensityValues c y a x).metric.det := (hStat.margins x).1.det_pos
  simp_rw [← configurationLocal_read q hs hStat hβ l _ (hPos _)]
  apply continuous_iff_continuousAt.mpr
  intro x
  have hM : 0 < (configurationMetric c y a q β 0 0 x).metric.det := by
    simpa [configurationMetric,DensityValues.shiftBy] using hPos x
  have hG : ContDiffAt ℝ 2 G (I x) := by
    exact @configurationDifference_smooth c y a β q hs hStat hβ l 0 0 x
      (by simpa only [mul_zero,add_zero] using hM) (by simpa only [mul_zero] using hM)
  have hD := ((hG.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((hD.comp hI.continuousAt).clm_apply continuousAt_const).clm_apply continuousAt_const

private theorem rimShell_diagLocalContinuous {c : Constants} {y : Amp} {a : Aux} (q : TT)
    (hs : SmoothEnergy y) (hStat : Energy.Stationary c y 0 a) :
    Continuous (fun x => rimConfigLocal c (rimConfigBase c y a x)
      (rimConfigDirection c q x) (rimConfigDirection c q x)) := by
  have hz : compactAux (0 : TestAux) :=
    (compactAux_iff _).mpr ⟨HasCompactSupport.zero,HasCompactSupport.zero,
      fun _ => HasCompactSupport.zero,fun _ => HasCompactSupport.zero⟩
  have hD (x : Space3) : rimAuxDirection (testAux (0 : TestAux)) x = 0 := by
    apply Prod.ext
    · ext <;> simp [rimAuxDirection,testAux,densityValuesDirection,DensityValues.coords]
    · funext i
      rcases i with (_ | _ | _ | _ | _ | _) <;>
        simp [rimAuxDirection,testAux,densityRatesDirection,DensityRates.entry,longitudinal,divergence,partialD]
  simpa only [hD,one_smul,zero_add] using rimShell_localContinuous q hs hStat hz 1

private theorem rimShell_weight_gradient_integrable (q : TT) {K : Set Space3}
    (hK : IsCompact K) (hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ K)
    {w : Function3} (hw : Continuous w) :
    Integrable (fun x => w x * tensorGradient q x) ∧
    Integrable (fun x => w x * tensorCrossGradient q x) := by
  have hd (i j k : Axis) := partialD_continuous ((q.val i j).smooth 1) k
  have hOff (i j k : Axis) (x : Space3) (hx : x ∉ K) : partialD (q.val i j) k x = 0 := by
    rw [partialD,fderiv_of_notMem_tsupport ℝ (fun h => hx (hq i j h)),_root_.zero_apply]
  constructor
  · apply (hw.mul ?_).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK ?_)
    · unfold tensorGradient gradientSquare
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => (hd i j k).pow 2
    · intro x hx
      by_contra h
      exact hx (by simp [tensorGradient,gradientSquare,hOff _ _ _ _ h])
  · apply (hw.mul ?_).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK ?_)
    · unfold tensorCrossGradient
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => (hd i j k).mul (hd i k j)
    · intro x hx
      by_contra h
      exact hx (by simp [tensorCrossGradient,hOff _ _ _ _ h])

/-- On a compact conformal, zero-shift background the diagonal error is
quadratic in the position norm or linear in each of the position and rate
norms. The compact mixed forcing has one radius factor on every term
with an undifferentiated auxiliary slot. -/
theorem StationaryEnergy.rimShell_configurationAction_bounds {c : Constants} :
    ∃ δ > (0:ℝ), ∀ (B : StationaryEnergy c) {S : Set ValueCoordinates}
      (_hS : IsCompact S) (_hP : ∀ z ∈ S, 0 < (DensityValues.ofCoords z).metric.det)
      {M W : ℝ} (_hM : 0 ≤ M) (_hW : 0 ≤ W),
      ∃ A ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ {y : Amp} (_hy : inBall B.radius y) (_hs : SmoothEnergy y),
        xNorm 2 y + ‖B.w (coordinates 2 y)‖ < δ →
        ∀ (q : TT) {z : Space3} {r : ℝ} (_hr : 0 ≤ r)
          (_hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ closedBall z r),
        let a := B.lift y
        (∀ x ∈ closedBall z r, (baseDensityValues c y a x).coords ∈ S ∧
          ‖(baseDensityRates c y a x).entry‖ ≤ M) →
        ∀ (ψ : Function3) (_hψ : ∀ x, 0 < ψ x),
          (∀ x, (baseDensityValues c y a x).metric = ψ x^4 • (1:Mat3)) →
          (∀ x, (baseDensityValues c y a x).shift = 0) →
          let w := fun x => (1+a.2.1 x) / ψ x^6
          ContDiff ℝ 3 w → (∀ j k x, x ∈ closedBall z r → ‖partialD (partialD w j) k x‖ ≤ W) →
          let Q := ∑ i, ∑ j, lpNorm (q.val i j : Function3) 2 volume
          let P := ∑ k, ∑ i, ∑ j, lpNorm (partialD (q.val i j) k) 2 volume
          let p := coordinates 2 y
          let u := coordinates 2 (energyData c ((q,0),(0,0)))
          let H := fderiv ℝ (fderiv ℝ B.A) (p,B.w p)
          |H (u,0) (u,0) - ∫ x, w x * tensorGradient q x| ≤ A*(Q^2+Q*P) ∧
          ∀ b : TestAux, compactAux b →
            |H (u,0) (0,includeAux 2 b)| ≤ D*(Q+r*(Q+P))*dirichlet (testAux b) := by
  obtain ⟨δ₁,hδ₁,hDiag⟩ := StationaryEnergy.rimShell_configurationDiagonalJet (c := c)
  obtain ⟨δ₂,hδ₂,hMix⟩ := StationaryEnergy.rimShell_configurationMixedJet (c := c)
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro B S hS hP M W hM hW
  obtain ⟨C,hC,hInt⟩ := rimShell_configuration_integral c hS hP hM
  obtain ⟨V,hV,hAux⟩ := rimShell_configurationAux_norm
  let α := |c.kappa|
  let β := (Real.pi * 4 / 3) ^ (1/3 : ℝ)
  let A := 2*C*α^2+2*W
  let D := C*α*V*(1+β)
  have hα : 0 ≤ α := abs_nonneg _
  have hβ : 0 ≤ β := Real.rpow_nonneg (by positivity) _
  refine ⟨A,by positivity,D,by positivity,?_⟩
  intro y hy hs hSmall q z r hr hq a hBase ψ hψ hMetric hShift w hw hW₂ Q P p u H
  let K := closedBall z r
  have hK : IsCompact K := isCompact_closedBall _ _
  let Z := rimConfigBase c y a
  let T := rimConfigDirection c q
  let L (x : Space3) := ‖(T x).1‖
  let J (x : Space3) := ‖(T x).2‖
  have hStat : Energy.Stationary c y 0 a := (B.constrained y hy hs).1
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hP₀ : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  obtain ⟨hOff,_,_,hL,hLB,hJ,hJB⟩ := rimShell_configurationTest_norm c q hq
  have hRestrict : K.indicator L = L := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · have he : T x = 0 := hOff x hx
      simp only [indicator_of_notMem hx,L,he,Prod.fst_zero,norm_zero]
  change lpNorm L 2 volume ≤ α*Q at hLB
  change lpNorm J 2 volume ≤ α*P at hJB
  have hL₀ : 0 ≤ lpNorm L 2 volume := lpNorm_nonneg
  have hJ₀ : 0 ≤ lpNorm J 2 volume := lpNorm_nonneg
  have hAQ : 0 ≤ α*Q := mul_nonneg hα hQ
  have hAP : 0 ≤ α*P := mul_nonneg hα hP₀
  have hDiagonal := hDiag B hy hs q hK hq (hSmall.trans_le (min_le_left _ _))
  have hMixed b hb := hMix B hy hs q hK hq b hb (hSmall.trans_le (min_le_right _ _))
  have hPrincipal (x : Space3) : rimRatePrincipal c (Z x) (T x) (T x) =
      w x * (tensorGradient q x - 2 * tensorCrossGradient q x) :=
    rimShell_configurationPrincipal_read c y a q x (hψ x) (hMetric x)
  have hPR : Continuous (fun x => rimRatePrincipal c (Z x) (T x) (T x)) := by
    simp_rw [hPrincipal]
    have hd (i j k : Axis) := partialD_continuous ((q.val i j).smooth 1) k
    exact hw.continuous.mul
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => (hd i j k).pow 2).sub
        (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_finsetSum _ fun k _ => (hd i j k).mul (hd i k j))))
  have hCont := (rimShell_diagLocalContinuous q hs hStat).sub hPR
  have hIntD := hInt hK.measurableSet Z T T hBase hOff hCont.aestronglyMeasurable
  change MemLp (K.indicator L) 2 volume → MemLp J 2 volume → MemLp L 2 volume → MemLp J 2 volume → _ at hIntD
  rw [hRestrict] at hIntD
  obtain ⟨hDi,hDb⟩ := hIntD hL hJ hL hJ
  obtain ⟨hiG,hiX⟩ := rimShell_weight_gradient_integrable q hK hq hw.continuous
  have hCross := rimShell_tt_weightedCross_bound q hK hq hw hW hW₂
  have hPrice : |∫ x, rimConfigLocal c (Z x) (T x) (T x) -
      rimRatePrincipal c (Z x) (T x) (T x)| ≤ C*α^2*(Q^2+2*Q*P) := by
    refine hDb.trans ?_
    calc
      _ ≤ C * ((α*Q)*(α*Q)+(α*Q)*(α*P)+(α*P)*(α*Q)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact add_le_add (add_le_add (mul_le_mul hLB hLB hL₀ hAQ)
          (mul_le_mul hLB hJB hJ₀ hAQ)) (mul_le_mul hJB hLB hL₀ hAP)
      _ = _ := by ring
  constructor
  · let R (x : Space3) := rimConfigLocal c (Z x) (T x) (T x) - rimRatePrincipal c (Z x) (T x) (T x)
    have heq : H (u,0) (u,0) - (∫ x, w x * tensorGradient q x) =
        (∫ x, R x) - 2*(∫ x, w x * tensorCrossGradient q x) := by
      rw [hDiagonal]
      have hfun (x : Space3) : rimConfigLocal c (Z x) (T x) (T x) =
        R x + (w x * tensorGradient q x - 2*(w x * tensorCrossGradient q x)) := by
        dsimp only [R]
        rw [hPrincipal]
        ring
      change (∫ x, rimConfigLocal c (Z x) (T x) (T x)) - (∫ x, w x * tensorGradient q x) = _
      rw [integral_congr_ae (.of_forall hfun)]
      have hX₂ : Integrable (fun x => 2 * (w x * tensorCrossGradient q x)) := hiX.const_mul 2
      have hAdd : (∫ x, R x + (w x * tensorGradient q x - 2 * (w x * tensorCrossGradient q x))) =
          (∫ x, R x) + (∫ x, w x * tensorGradient q x - 2 * (w x * tensorCrossGradient q x)) :=
        integral_add hDi (hiG.sub hX₂)
      have hSub : (∫ x, w x * tensorGradient q x - 2 * (w x * tensorCrossGradient q x)) =
          (∫ x, w x * tensorGradient q x) - (∫ x, 2 * (w x * tensorCrossGradient q x)) :=
        integral_sub hiG hX₂
      rw [hAdd,hSub,integral_const_mul]
      ring
    rw [heq]
    calc
      _ ≤ |∫ x, R x| + 2*|∫ x, w x * tensorCrossGradient q x| := by
        simpa only [← sub_eq_add_neg,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
          abs_add_le (∫ x, R x) (-(2 * ∫ x, w x * tensorCrossGradient q x))
      _ ≤ C*α^2*(Q^2+2*Q*P)+2*(W*Q^2) :=
        add_le_add hPrice (mul_le_mul_of_nonneg_left hCross (by norm_num))
      _ ≤ A*(Q^2+Q*P) := by
        dsimp only [A]
        nlinarith only [mul_nonneg (mul_nonneg hC (sq_nonneg α)) (sq_nonneg Q),
          mul_nonneg hW (mul_nonneg hQ hP₀)]
  · intro b hb
    let U := rimAuxDirection (testAux b)
    let v : Function3 := fun x => ‖(U x).1‖
    let d : Function3 := fun x => ‖(U x).2‖
    let N := dirichlet (testAux b)
    obtain ⟨hv,hvB,hd,hdB⟩ := hAux hb
    obtain ⟨hVBall,hVBallB⟩ := rimShell_restrict_value hr hv
    have hPV : ∀ x, rimRatePrincipal c (Z x) (U x) (T x) = 0 := fun x =>
      rimShell_configurationMixed_read c y a (testAux b) q x (hψ x) (hMetric x) (hShift x)
    have hContV := rimShell_localContinuous q hs hStat hb 0
    simp only [zero_smul,add_zero] at hContV
    have hMeas : AEStronglyMeasurable (fun x =>
        rimConfigLocal c (Z x) (U x) (T x) - rimRatePrincipal c (Z x) (U x) (T x)) volume := by
      simpa only [hPV,sub_zero] using hContV.aestronglyMeasurable
    have hB := (hInt hK.measurableSet Z U T hBase hOff hMeas hVBall hd hL hJ).2
    simp only [hPV,sub_zero] at hB
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hvBall : lpNorm (K.indicator v) 2 volume ≤ β*r*(V*N) :=
      hVBallB.trans (mul_le_mul_of_nonneg_left hvB (mul_nonneg hβ hr))
    rw [hMixed b hb]
    refine hB.trans ?_
    calc
      _ ≤ C * ((β*r*(V*N))*(α*Q)+(β*r*(V*N))*(α*P)+(V*N)*(α*Q)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        have hVR := mul_nonneg (mul_nonneg hβ hr) (mul_nonneg hV hN)
        exact add_le_add (add_le_add (mul_le_mul hvBall hLB hL₀ hVR)
          (mul_le_mul hvBall hJB hJ₀ hVR)) (mul_le_mul hdB hLB hL₀ (mul_nonneg hV hN))
      _ = C*α*V*(Q+β*r*(Q+P))*N := by ring
      _ ≤ D*(Q+r*(Q+P))*N := by
        dsimp only [D]
        have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hα) hV) hN)
          (add_nonneg (mul_nonneg hβ hQ) (mul_nonneg hr (add_nonneg hQ hP₀)))
        nlinarith only [h]


end QG.Scalar.Geometry.Dirichlet
