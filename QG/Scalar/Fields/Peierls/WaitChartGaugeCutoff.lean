import QG.Scalar.Fields.Peierls.WaitChartConstraintPair
import QG.Scalar.Fields.Peierls.WaitGaugeRatePair
import QG.Scalar.Geometry.ForwardRates.PositionInput

/-! Removing the spatial cutoff in the gauge pairing with a chart tangent. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private holder_three_halves_three from QG.Scalar.Geometry.Dirichlet.PerturbHolder

/-- The genuine chart direction has L⁶ configuration and L² momentum
at each fixed date. The conformal potential is measured in L⁶, which
allows the spatial cutoff argument on the Dirichlet completion. -/
theorem candidateRayVelocity_pairing_norms {c : Constants} {v : Amp}
    (hv : SmoothEnergy v) (b : Auxiliary 2) :
    let U := candidateRayVelocity c v b
    (∀ i j, MemLp (fun x => (U x).metric i j) 6 volume) ∧
      (∀ i j, MemLp (fun x => (U x).momentum i j) 2 volume) ∧
      MemLp (fun x => (U x).phi) 6 volume := by
  intro U
  have hC : MemLp (realizeAux b).1.1 6 volume := by
    change MemLp (auxiliarySlot (realizeAux b) (false,none)) 6 volume
    rw [auxiliarySlot_realizeAux]
    exact (Lp.memLp _).ae_eq (scalarDerivativeBCF_ae_L6 [] (by simp) (slot (false,none) b)).symm
  have hD (i j : Axis) : MemLp (partialD ((realizeAux b).1.2 i) j) 2 volume := by
    change MemLp (partialD (auxiliarySlot (realizeAux b) (false,some i)) j) 2 volume
    rw [auxiliarySlot_realizeAux]
    exact (Lp.memLp _).ae_eq (gradientRate_ae j (slot (false,some i) b))
  refine ⟨fun i j => ?_,fun i j => ?_, position_memLp_six hv sc⟩
  · exact (hC.mul_const (kr i j)).add ((position_memLp_six hv (tt i j)).const_mul c.kappa)
  · change MemLp (fun x => velocity v (tt i j) x / c.kappa +
      longitudinal (realizeAux b).1.2 i j x) 2 volume
    simp only [longitudinal,divergence,div_eq_mul_inv]
    exact (((velocityDerivative_l2_xNorm_two [] (by simp) hv (tt i j)).1).mul_const c.kappa⁻¹).add
      (((hD j i).add (hD i j)).sub ((memLp_finsetSum _ fun k _ => hD k k).const_mul _))

private theorem gaugeCutoffError_integrable
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials} {m : Function3}
    {Y : Vector3} {U : Space3 → Direction}
    (hR : RegularState c z p) (hm : ContDiff ℝ 2 m) (hY : Current Y)
    (hA : ∀ i, MemLp (gaugeCutoffFirstCoeff c z p m Y U i) (3/2) volume)
    (hB : ∀ i j, MemLp (gaugeCutoffSecondCoeff c z p m Y U i j) 3 volume) (n : ℕ) :
    Integrable (fun x => pairing (compactGaugeDirection c z p m Y n x) (U x) -
      sobolevCutoff n x * pairing (generator c z p m Y x) (U x)) := by
  let _ : ENNReal.HolderTriple (3/2) 3 1 := holder_three_halves_three
  have htop : (3/2 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  simp_rw [gauge_pairing_cutoff_coefficients hR hm hY U]
  apply Integrable.add
  · apply integrable_finsetSum
    intro i _
    exact (gaugeCutoffJet_mul_tendsto_L1 [i] (by simp) (p := 3)
      (by norm_num) (by norm_num) (by norm_num) htop (by norm_num) (hA i)).1 n
  · apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (gaugeCutoffJet_mul_tendsto_L1 [i,j] (by simp) (p := 3/2)
      (by norm_num) htop (by norm_num) (by norm_num) (by norm_num) (hB i j)).1 n

/-- The stationary chart tangent annihilates the realized normal and
tangential correction after removal of the spatial cutoff. Every
finite-cutoff pairing is an actual integral on spatial Lebesgue measure. -/
theorem stationarySlice_realizedGauge_cutoff_pair_tendsto {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : inBall B.radius y) (hyS : SmoothEnergy y) (hv : SmoothEnergy v)
    (H : let z := Canonical.Energy.data y
      let a := B.lift y
      HamiltonianRateJetBounds (z.metric c (Canonical.Energy.potentials a))
        (z.momentum c (Canonical.Energy.potentials a)) (1 + a.2.1) a.2.2 z.pi (partialD z.phi))
    {a : Auxiliary 2} (ha : ContDiff ℝ ∞ (fun x : Space3 => auxShift x a)) :
    let z := Canonical.Energy.data y
    let p := Canonical.Energy.potentials (B.lift y)
    let U := candidateRayVelocity c v (stationarySliceChartDirection B y v).2
    let G := generator c z p (realizeAux a).2.1 (realizeAux a).2.2
    Tendsto (fun n => ∫ x, sobolevCutoff n x * pairing (G x) (U x)) atTop (𝓝 0) := by
  intro z p U G
  let m := (realizeAux a).2.1
  let Y := (realizeAux a).2.2
  have hJet := gaugeRateJetBounds_of_translation H ha
  have hm (n : ℕ) : ContDiff ℝ n m := hJet.lapse.smooth n
  have hY (j : Axis) (n : ℕ) : ContDiff ℝ n (Y j) := (hJet.shift j).smooth n
  have hf (i : AuxiliarySlot) (n : ℕ) : ContDiff ℝ n (fun x => scalarValue x (slot i a)) := by
    change ContDiff ℝ n (⇑(scalarDerivativeBCF [] (by simp) (slot i a)))
    rw [← auxiliarySlot_realizeAux]
    exact ((spatialJets_realizeAux_of_translation ha i).1 0).smooth n
  have hM (i : Option Axis) := gaugeScalarMultiplier_norms (slot (true,i) a) (hf (true,i))
  obtain ⟨hUh,hUP,hUφ⟩ := candidateRayVelocity_pairing_norms (c := c) hv
    (stationarySliceChartDirection B y v).2
  obtain ⟨hA,hB⟩ := gaugeCutoffCoefficients_of_rateJets hJet (hM none).2.1 (hM none).2.2.1
    (fun j => (hM (some j)).2.1) hUh hUP hUφ
  have hStat := (B.constrained _ hy hyS).1
  have hReg := Canonical.Energy.regularPoint_of_stationary hStat hyS
  have hR : RegularState c z p := ⟨regularMetric_of_posDef hReg.metric hReg.positive,
    hReg.symmetric,hReg.momentum, (Canonical.Energy.position_smooth hyS sc).of_le (by simp),
    (Canonical.Energy.velocity_smooth hyS sc).of_le (by simp)⟩
  have hCur : Current Y := fun j => hY j 1
  have hCut (n : ℕ) : Integrable (fun x => pairing (compactGaugeDirection c z p m Y n x) (U x)) ∧
      fullCanonicalForm (compactGaugeDirection c z p m Y n) U = 0 :=
    stationarySlice_compactGaugePair B hy hyS hv ((sobolevCutoff n).contDiff.mul (hm 3))
      (show HasCompactSupport ((sobolevCutoff n : Function3) * m) from
        (sobolevCutoff n).hasCompactSupport.mul_right) (fun j => (sobolevCutoff n).contDiff.mul (hY j 2))
      (fun j => show HasCompactSupport ((sobolevCutoff n : Function3) * Y j) from
        (sobolevCutoff n).hasCompactSupport.mul_right)
  have hLim := gaugeCutoff_error_tendsto_of_dual hA hB
    (fun n x => gauge_pairing_cutoff_coefficients hR (hm 2) hCur U n x)
  have hNeg := hLim.neg
  rw [neg_zero] at hNeg
  refine hNeg.congr ?_
  intro n
  have hE := gaugeCutoffError_integrable hR (hm 2) hCur hA hB n
  have hWt : Integrable (fun x => sobolevCutoff n x * pairing (G x) (U x)) :=
    ((hCut n).1.sub hE).congr (.of_forall fun x => by
      change pairing (compactGaugeDirection c z p m Y n x) (U x) -
        (pairing (compactGaugeDirection c z p m Y n x) (U x) -
          sobolevCutoff n x * pairing (G x) (U x)) =
        sobolevCutoff n x * pairing (G x) (U x)
      ring)
  rw [integral_sub (hCut n).1 hWt,
    show (∫ x, pairing (compactGaugeDirection c z p m Y n x) (U x)) = 0 from (hCut n).2,
    zero_sub,neg_neg]

end QG.Scalar.Fields
