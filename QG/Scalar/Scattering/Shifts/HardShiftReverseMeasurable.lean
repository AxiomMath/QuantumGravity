import QG.Scalar.Scattering.Shifts.HardShiftReverseRow

/-! Joint measurability of the reverse coefficient, with the spatial total
left as a parameter for integration and the spectator lift. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_shiftTotal measurable_shiftMass measurable_shiftRadius measurable_shiftRatio
  measurable_shiftDirection measurable_shiftNominal measurable_shiftUnit measurable_shiftAngular
  measurable_shiftGuard measurable_shiftSpinEntry from QG.Scalar.Scattering.Shifts.HardShiftMeasurable
open private measurable_hardShiftMarkedFactor measurable_hardShiftSoft
  from QG.Scalar.Scattering.Shifts.HardShiftMarkedLimit
open private measurableSet_hardShiftCut from QG.Scalar.Scattering.Shifts.HardShiftMarkedBound

abbrev HardShiftReverseCoordinates := Space3 × (HardShiftOutgoingFibre × Sample)

theorem measurable_hardShiftToOutput_joint :
    Measurable (fun y : Space3 × HardShiftOutgoingFibre => hardShiftToOutput y.1 y.2) := by
  unfold hardShiftToOutput
  fun_prop

set_option maxHeartbeats 700000 in
attribute [local irreducible] boostedRestPair in
theorem measurable_hardShiftIncomingPair_joint :
    Measurable (fun y : Space3 × Sample => hardShiftIncomingPair y.1 y.2) := by
  unfold hardShiftIncomingPair
  have h : Measurable (fun y : Space3 × Sample => ((y.2.1,y.1),y.2.2)) :=
    (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd
  exact measurable_boostedRestPair.comp h

private theorem measurable_reverseBase (i : Fin 2) :
    Measurable (fun k => hardShiftBaseEnergy k i) := by
  have hnom := measurable_shiftUnit.comp (measurable_shiftNominal i).snd
  have hcoord : Measurable (fun k : Shell 3 => k 2) := measurable_pi_apply _
  have hmark := measurable_shiftUnit.comp hcoord
  have he : Measurable energy := measurable_shiftTotal.fst
  exact he.sub (measurable_shiftRadius.mul (measurable_const.sub (hnom.inner hmark)))

private theorem measurable_reverseSlope (c : Constants) :
    Measurable (hardShiftJitterSlope c) := by
  have he : Measurable energy := measurable_shiftTotal.fst
  exact measurable_shiftRadius.div (measurable_const.add ((he.div_const c.mass).log.abs))

private theorem measurable_reverseJitter (c : Constants) (i : Fin 2) :
    Measurable (fun y : Shell 3 × Sample => hardShiftToJitter c y.1 i y.2) :=
  ((measurable_snd.fst.sub ((measurable_reverseBase i).comp measurable_fst)).div
    ((measurable_reverseSlope c).comp measurable_fst)).prodMk measurable_snd.snd

private theorem measurable_reverseDensity (c : Constants) (i : Fin 2) :
    Measurable (fun y : Shell 3 × Sample => hardShiftIncomingDensity c y.1 i y.2) := by
  have hm : Measurable (fun y : Shell 3 × Sample =>
      (hardShiftBaseEnergy y.1 i,hardShiftJitterSlope c y.1,y.2.1)) :=
    ((measurable_reverseBase i).comp measurable_fst).prodMk
      (((measurable_reverseSlope c).comp measurable_fst).prodMk measurable_snd.fst)
  have ha : Measurable (fun y : Shell 3 × Sample => (Canonical.HardShift.ratio y.1,direction y.1,y.2.2)) :=
    (measurable_shiftRatio.comp measurable_fst).prodMk
      ((measurable_shiftDirection.comp measurable_fst).prodMk measurable_snd.snd)
  exact (measurable_hardShiftEnergyDensity.comp hm).mul
    (measurable_shiftAngular.comp ha).ennreal_ofReal

attribute [local irreducible] hardShiftOutputMap hardShiftMask spinEntry soft
  activeSample Canonical.HardShift.shifted future hardShiftIncomingDensity hardShiftToJitter in
set_option maxHeartbeats 900000 in
theorem measurable_hardShiftReverseCoeff (c : Constants) (B D : ℝ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) :
    Measurable (fun y : HardShiftReverseCoordinates => hardShiftReverseCoeff c B D y.1 i a s y.2.1 y.2.2) := by
  let out (y : HardShiftReverseCoordinates) := hardShiftToOutput y.1 y.2.1
  let k (y : HardShiftReverseCoordinates) := hardShiftOutputMap (out y)
  let z (y : HardShiftReverseCoordinates) : Sample := y.2.2
  let u (y : HardShiftReverseCoordinates) := hardShiftToJitter c (k y) i (z y)
  have ho : Measurable out := measurable_hardShiftToOutput_joint.comp
    (measurable_fst.prodMk measurable_snd.fst)
  have hk : Measurable k := measurable_hardShiftOutputMap.comp ho
  have hz : Measurable z := measurable_snd.snd
  have hu : Measurable u := (measurable_reverseJitter c i).comp (hk.prodMk hz)
  have hguard : MeasurableSet {y | out y ∈ hardShiftOutputDomain ∧ massShell (k y) ∧
      hardShiftMask c B (arguments (k y)) ≠ 0 ∧ energy (k y) ≤ D ∧
      activeSample (k y) (u y) ∧ future (shifted c (k y) i (u y).1)} := by
    have hx := (measurableSet_hardShiftOutputDomain.preimage ho).inter
      (((measurableSet_hardShiftCut c B D).preimage hk).inter
        ((measurable_shiftGuard c i).preimage (hk.prodMk hu)))
    convert hx using 1
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    simp only [and_assoc]
  have hProd : Measurable (fun y => ∏ j : Fin 2, spinEntry c (k y) i j (u y).1 (u y).2
      (s j) (a j.castSucc)) :=
    Finset.measurable_prod _ fun j _ =>
      (measurable_shiftSpinEntry c i j (s j) (a j.castSucc)).comp (hk.prodMk hu)
  have hF : Measurable (fun y => -c.vertex * hardShiftMask c B (arguments (k y)) /
      (2 * radius (k y))) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.measurable.comp ((measurable_hardShiftMarkedFactor c B).comp hk)
  have hS := (measurable_hardShiftSoft i (a 2)).comp hk
  have hρ := ((measurable_reverseDensity c i).comp (hk.prodMk hz)).ennreal_toReal
  unfold hardShiftReverseCoeff
  change Measurable ({y | out y ∈ hardShiftOutputDomain ∧ massShell (k y) ∧
      hardShiftMask c B (arguments (k y)) ≠ 0 ∧ energy (k y) ≤ D ∧
      activeSample (k y) (u y) ∧ future (shifted c (k y) i (u y).1)}.piecewise
    (fun y => (-c.vertex * hardShiftMask c B (arguments (k y)) / (2 * radius (k y))) *
      soft (k y) i (a 2) * (∏ j : Fin 2, spinEntry c (k y) i j (u y).1 (u y).2
        (s j) (a j.castSucc)) * (hardShiftIncomingDensity c (k y) i (z y)).toReal)
    (fun _ => 0))
  exact (((hF.mul hS).mul hProd).mul hρ).piecewise hguard measurable_const

local instance reverseMeasurablePhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseMeasurableLegSFinite : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

local instance reverseMeasurableFibreSFinite : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

set_option maxHeartbeats 700000 in
theorem measurable_hardShiftReverseAmplitude (c : Constants) (B D : ℝ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : Sector 3}
    (hw : Measurable (fun k => w k a)) :
    Measurable (fun y : HardShiftReverseCoordinates =>
      (hardShiftReverseCoeff c B D y.1 i a s y.2.1 y.2.2 : ℂ) *
        w (hardShiftOutputMap (hardShiftToOutput y.1 y.2.1)) a) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_hardShiftReverseCoeff c B D i a s)).mul
    (hw.comp (measurable_hardShiftOutputMap.comp
      (measurable_hardShiftToOutput_joint.comp (measurable_fst.prodMk measurable_snd.fst))))

set_option maxHeartbeats 700000 in
theorem measurable_hardShiftReverseRow (c : Constants) (B D t : ℝ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : Sector 3}
    (hw : Measurable (fun k => w k a)) :
    Measurable (fun y : Space3 × Sample => hardShiftReverseRow c B D t y.1 i a s w y.2) := by
  let g (p : (Space3 × Sample) × HardShiftOutgoingFibre) : HardShiftReverseCoordinates :=
    (p.1.1,p.2,p.1.2)
  have hg : Measurable g := measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  have hp : Measurable (fun p : (Space3 × Sample) × HardShiftOutgoingFibre =>
      conj (cis (t*(p.2.1-p.1.2.1)/c.hbar))) := by
    apply Complex.continuous_conj.measurable.comp
    unfold cis
    fun_prop
  have hm := hp.mul ((measurable_hardShiftReverseAmplitude c B D i a s hw).comp hg)
  simpa only [hardShiftReverseRow, g, Function.comp_def, Pi.mul_apply, mul_assoc] using
    hm.stronglyMeasurable.integral_prod_right'.measurable

end QG.Scalar.Scattering
