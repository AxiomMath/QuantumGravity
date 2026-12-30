import QG.Scalar.Fields.Peierls.WaitFreeBoundaryFourier
import QG.Scalar.Fields.Peierls.WaitLongitudinalBoundary
import QG.Scalar.Fields.Peierls.WaitRestoredBoundaryPair
import QG.Scalar.Fields.Peierls.WaitRestoredSymmetry

/-! Comparison of free label tests with the actual compact causal slice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private freeChartDirection from QG.Scalar.Fields.Peierls.WaitFreeBoundaryFourier
open private spatialCutoff_integrable spatialCutoff_integral_tendsto from QG.Scalar.Fields.Peierls.WaitMixedBoundaryFourier
open private canonicalPairing_skew from QG.Scalar.Fields.Peierls.WaitCanonicalBoundary
open private addCanonical_pairing from QG.Scalar.Fields.Peierls.PeierlsGaugePairing

private def chartAuxDirection (b : Auxiliary 2) (x : Space3) : Direction :=
  ⟨(realizeAux b).1.1 x • (1 : Mat3), longitudinalAt (realizeAux b).1.2 x, 0, 0⟩

private theorem candidateRayVelocity_split (c : Constants) (v : Amp) (b : Auxiliary 2) (x : Space3) :
    candidateRayVelocity c v b x =
      addCanonicalDirection (freeChartDirection c v x) (chartAuxDirection b x) := by
  unfold candidateRayVelocity addCanonicalDirection freeChartDirection chartAuxDirection
  simp only [add_zero]
  congr 1
  · apply Matrix.ext
    intro i j
    simp [candidateRayMetricRate,kr,Matrix.one_apply,add_comm]
    exact Or.inl rfl
  · apply Matrix.ext
    intro i j
    simp [candidateRayMomentumRate,longitudinalAt,div_eq_mul_inv,mul_comm]
    exact mul_comm _ _

private theorem cutoffPairing_integrable {U V : Space3 → Direction}
    (hM : ∀ i j, Continuous (fun x => (U x).metric i j))
    (hP : ∀ i j, Continuous (fun x => (U x).momentum i j))
    (hφ : Continuous (fun x => (U x).phi))
    (hπ : Continuous (fun x => (U x).pi)) (hV : CanonicalDirectionL2 V) (n : ℕ) :
    Integrable (fun x => sobolevCutoff n x * Hamiltonian.pairing (U x) (V x)) := by
  let D (x : Space3) : Direction :=
    ⟨sobolevCutoff n x • (U x).metric, sobolevCutoff n x • (U x).momentum,
      sobolevCutoff n x * (U x).phi, sobolevCutoff n x * (U x).pi⟩
  have hLp {f : Function3} (h : Continuous f) : MemLp (fun x => sobolevCutoff n x * f x) 2 volume :=
    ((sobolevCutoff n).continuous.mul h).memLp_of_hasCompactSupport (sobolevCutoff n).hasCompactSupport.mul_right
  apply (integrable_canonical_pairing_of_l2
    (U := D) ⟨fun i j => hLp (hM i j),fun i j => hLp (hP i j),hLp hφ,hLp hπ⟩ hV).congr
  exact .of_forall fun x => by simp only [D,Hamiltonian.pairing,dot3_scale]; ring

private theorem chartPairing_cutoff {c : Constants} {v w : Amp} (hv : AmpCore c v) (hw : AmpCore c w)
    (b : Auxiliary 2) {Z : Space3 → Direction} (hZ : CanonicalDirectionL2 Z)
    (hZ₀ : ∀ a, MemLp (fun k => ‖k‖⁻¹ • canonicalMomentumFourier hZ k a) 2 volume)
    (hM : MatSmooth 1 (fun x => (Z x).metric)) (hS : ∀ x, (Z x).metric.IsSymm)
    (hT : ∀ x, (Z x).momentum.trace = 0)
    (hD : ∀ i x, ∑ j, partialD (fun r => traceFree (Z r).metric i j) j x = 0)
    {a : Space3 → ℂ} {Y : Axis → Space3 → ℂ}
    (hq : canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum w) a)
    (hp : canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum w) Y) :
    Tendsto (fun n => ∫ x, sobolevCutoff n x * Hamiltonian.pairing (candidateRayVelocity c v b x) (Z x)) atTop
      (𝓝 (sourceSymplectic c (ampLp (toAmp c v)) (ampLp (toAmp c w)))) := by
  obtain ⟨hI,hZero⟩ := longitudinalBoundary_pair_zero hZ hS hM hD b
  have hL := (cutoffCanonicalForm_freeChart hv hw hZ hZ₀ hq hp).sub
    (show Tendsto (fun n => ∫ x, sobolevCutoff n x *
      dot3 (Z x).metric (longitudinalAt (realizeAux b).1.2 x)) atTop (𝓝 0) by
      rw [← hZero]
      exact spatialCutoff_integral_tendsto hI)
  simp only [sub_zero] at hL
  refine hL.congr ?_
  intro n
  have hF := cutoffPairing_integrable (U := freeChartDirection c v)
    (fun i j => (position_smooth_order hv.1 (tt i j) 0).continuous.const_mul _)
    (fun i j => (Canonical.Energy.velocity_smooth hv.1 (tt i j)).continuous.const_mul _)
    (position_smooth_order hv.1 sc 0).continuous
    (Canonical.Energy.velocity_smooth hv.1 sc).continuous hZ n
  rw [← integral_sub hF (spatialCutoff_integrable hI n)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    change sobolevCutoff n x * Hamiltonian.pairing (freeChartDirection c v x) (Z x) -
      sobolevCutoff n x * dot3 (Z x).metric (longitudinalAt (realizeAux b).1.2 x) =
      sobolevCutoff n x * Hamiltonian.pairing (candidateRayVelocity c v b x) (Z x)
    rw [candidateRayVelocity_split, addCanonical_pairing]
    have ht : dot3 ((realizeAux b).1.1 x • (1 : Mat3)) (Z x).momentum = 0 := by
      rw [dot3_scale,dot3_comm (1 : Mat3),trace_pair,hT,mul_zero]
    simp only [Hamiltonian.pairing,ht,chartAuxDirection,zero_mul,add_zero,sub_zero,
      dot3_comm (longitudinalAt _ _) (Z x).metric]
    ring

private theorem candidateChart_continuous {c : Constants} {v : Amp} (hv : SmoothEnergy v)
    (b : Auxiliary 2) :
    let A := candidateRayVelocity c v b
    (∀ i j, Continuous (fun x => (A x).metric i j)) ∧
      (∀ i j, Continuous (fun x => (A x).momentum i j)) ∧
      Continuous (fun x => (A x).phi) ∧ Continuous (fun x => (A x).pi) := by
  intro A
  have hC : ContDiff ℝ 1 (realizeAux b).1.1 := by
    change ContDiff ℝ 1 (auxiliarySlot (realizeAux b) (false,none))
    rw [auxiliarySlot_realizeAux]
    exact scalarDerivativeBCF_contDiff _
  have hV (i : Axis) : ContDiff ℝ 1 ((realizeAux b).1.2 i) := by
    change ContDiff ℝ 1 (auxiliarySlot (realizeAux b) (false,some i))
    rw [auxiliarySlot_realizeAux]
    exact scalarDerivativeBCF_contDiff _
  refine ⟨fun i j => ?_,fun i j => ?_,(position_smooth_order hv sc 0).continuous,
    (Canonical.Energy.velocity_smooth hv sc).continuous⟩
  · exact (hC.continuous.mul_const _).add ((position_smooth_order hv (tt i j) 0).continuous.const_mul _)
  · change Continuous (fun x => velocity v (tt i j) x / c.kappa + longitudinal (realizeAux b).1.2 i j x)
    simp only [longitudinal,divergence]
    exact ((Canonical.Energy.velocity_smooth hv (tt i j)).continuous.div_const _).add
      ((((partialD_continuous (hV j) i).add (partialD_continuous (hV i) j))).sub
        ((continuous_finsetSum _ fun k _ => partialD_continuous (hV k) k).const_mul _))

private theorem pairing_unrestored_integrable {U V : Space3 → Direction}
    (hUM : ∀ i j, Continuous (fun x => (U x).metric i j))
    (hUP : ∀ i j, Continuous (fun x => (U x).momentum i j))
    (hUφ : Continuous (fun x => (U x).phi)) (hUπ : Continuous (fun x => (U x).pi))
    (hVM : ∀ i j, Continuous (fun x => (V x).metric i j))
    (hVP : ∀ i j, Continuous (fun x => (V x).momentum i j))
    (hVφ : Continuous (fun x => (V x).phi)) (hVπ : Continuous (fun x => (V x).pi))
    {K : Set Space3} (hK : IsCompact K) (h₀ : ∀ x ∉ K, V x = ⟨0,0,0,0⟩) :
    Integrable (fun x => Hamiltonian.pairing (U x) (V x)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold Hamiltonian.pairing dot3
    exact (((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hUM i j).mul (hVP i j)).sub
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hUP i j).mul (hVM i j))).add (hUφ.mul hVπ)).sub (hUπ.mul hVφ)
  · exact HasCompactSupport.intro hK fun x hx => by
      rw [h₀ x hx]
      simp [Hamiltonian.pairing,dot3]

/-- The exact compact Green difference pairs with every smooth stationary
label tangent by the physical symplectic form of its restored amplitude. -/
theorem wait_causalDifference_labelBoundary {c : Constants} {x : Realized c}
    (B : StationaryEnergy c) (e : Canonical.Background x) (hl : e.lift = B.lift)
    (hR : e.radius ≤ B.radius) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hrC : WaitSpatialCarrier d i ret) (haC : WaitSpatialCarrier d i adv)
    {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {t : ℝ} (ht : t ∈ interior d i)
    (H : let y := Canonical.segment e d i t
      let a := e.lift y
      let z := Canonical.Energy.data y
      HamiltonianRateJetBounds (z.metric c (Canonical.Energy.potentials a))
        (z.momentum c (Canonical.Energy.potentials a)) (1 + a.2.1) a.2.2 z.pi (partialD z.phi))
    {w : Amp} (hw : AmpCore c w) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let Z (z : Space3) := boundaryLegendreDirection c g φ
      (Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)) (t,z)
    ∀ (hZ : CanonicalDirectionL2 Z),
    (∀ a, MemLp (fun k => ‖k‖⁻¹ • canonicalMomentumFourier hZ k a) 2 volume) →
    MatSmooth 1 (fun z => (Z z).metric) →
    (∀ z, (Z z).momentum.trace = 0) →
    (∀ j z, ∑ k, partialD (fun q => traceFree (Z q).metric j k) k z = 0) →
    ∀ {a : Space3 → ℂ} {Y : Axis → Space3 → ℂ},
    canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum w) a →
    canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum w) Y →
    ∀ v, AmpCore c v →
      let y := Canonical.segment e d i t
      let A := candidateRayVelocity c v (stationarySliceChartDirection B y v).2
      let U (z : Space3) := boundaryLegendreDirection c g φ (ret - adv) (t,z)
      fullCanonicalForm A U = sourceSymplectic c (ampLp (toAmp c v)) (ampLp (toAmp c w)) := by
  intro g φ Z hZ hZ₀ hM hT hD a Y hq hp v hv y A U
  let b : Auxiliary 2 := (0,u t)
  let G := generator c (Canonical.Energy.data y)
    (Canonical.Energy.potentials (e.lift y)) (realizeAux b).2.1 (realizeAux b).2.2
  have hOrb : ContDiff ℝ ∞ (fun z : Space3 => auxShift z b) := waitGauge_multiplierOrbit_slice hu ht
  have hBr := segment_branch e hd hi ht
  have hBall : inBall B.radius y := ⟨hBr.ball.1,hBr.ball.2.trans_le hR⟩
  have hG0 := stationarySlice_realizedGauge_cutoff_pair_tendsto B hBall hBr.smooth hv.1
    (by simpa only [hl] using H) hOrb
  rw [← hl] at hG0
  have hG : Tendsto (fun n => ∫ z, sobolevCutoff n z * Hamiltonian.pairing (A z) (G z)) atTop (𝓝 0) := by
    have hL := hG0.neg
    rw [neg_zero] at hL
    refine hL.congr ?_
    intro n
    rw [← integral_neg]
    apply integral_congr_ae
    exact .of_forall fun z => by
      change -(sobolevCutoff n z * Hamiltonian.pairing (G z) (A z)) = _
      rw [canonicalPairing_skew (G z),mul_neg,neg_neg]
  have hGL := (gaugeGenerator_sliceNorms (gaugeRateJetBounds_of_translation H hOrb)).1
  obtain ⟨hAM,hAP,hAs,hAp⟩ := candidateChart_continuous (c := c) hv.1
    (stationarySliceChartDirection B y v).2
  obtain ⟨hUM,hUP,hUs,hUp,K,hK,hU₀⟩ := wait_causalDifferenceLegendre_compact e hd hi hr ha hrC haC ht
  have hI : Integrable (fun z => Hamiltonian.pairing (A z) (U z)) :=
    pairing_unrestored_integrable hAM hAP hAs hAp (fun i j => (hUM i j).continuous)
      (fun i j => (hUP i j).continuous) hUs.continuous hUp.continuous hK hU₀
  have hL := (spatialCutoff_integral_tendsto hI).add hG
  rw [add_zero] at hL
  have hL' : Tendsto (fun n => ∫ z, sobolevCutoff n z * Hamiltonian.pairing (A z) (Z z)) atTop
      (𝓝 (fullCanonicalForm A U)) := by
    refine hL.congr ?_
    intro n
    rw [← integral_add (spatialCutoff_integrable hI n) (cutoffPairing_integrable hAM hAP hAs hAp hGL n)]
    apply integral_congr_ae
    exact .of_forall fun z => by
      change sobolevCutoff n z * Hamiltonian.pairing (A z) (U z) +
        sobolevCutoff n z * Hamiltonian.pairing (A z) (G z) =
        sobolevCutoff n z * Hamiltonian.pairing (A z) (Z z)
      rw [show Z z = addCanonicalDirection (U z) (G z) from
        wait_restoredLegendreDirection_eq_add_generator e hd hi hr ha hu ht z]
      rw [canonicalPairing_skew (A z) (addCanonicalDirection (U z) (G z)),addCanonical_pairing,
        canonicalPairing_skew (U z) (A z),canonicalPairing_skew (G z) (A z)]
      ring
  have hs (z : Space3) : (Z z).metric.IsSymm :=
    (wait_restoredLegendreDirection_symm e hd hi hr ha u ht z).1
  exact tendsto_nhds_unique hL' (chartPairing_cutoff hv hw _ hZ hZ₀ hM hs hT hD hq hp)

end QG.Scalar.Fields
