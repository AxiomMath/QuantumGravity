import QG.Scalar.Scattering.Shifts.HardShiftNull
import QG.Scalar.Scattering.Trees.Vertices.TreeMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-! Borel representatives for the two physical hard-shift sampling terms
and their marked and symmetrized sections. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private instance shiftPhaseTwoFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

set_option maxHeartbeats 700000 in
private theorem measurable_shiftAngular :
    Measurable (fun z : ℝ × Space3 × Angle => angular z.1 z.2.1 z.2.2) := by
  let f : (ℝ × Space3) × Angle → ℝ := fun z => capBump z.1.1 z.1.2 z.2
  have hf : Measurable f := by
    unfold f capBump
    exact (expNegInvGlue.contDiff (n := 0)).continuous.measurable.comp
      (show Measurable (fun z : (ℝ × Space3) × Angle =>
        1 - (1 - ⟪z.1.2, z.2.val⟫_ℝ) / z.1.1^2) by fun_prop)
  have hd : Measurable (fun z : ℝ × Space3 => ∫ a, f (z, a) ∂phaseTwo) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  let toBase : ℝ × Space3 × Angle → ℝ × Space3 := fun z => (z.1, z.2.1)
  let toProduct : ℝ × Space3 × Angle → (ℝ × Space3) × Angle := fun z => (toBase z, z.2.2)
  have hb : Measurable toBase := measurable_fst.prodMk measurable_snd.fst
  have hp : Measurable toProduct := hb.prodMk measurable_snd.snd
  change Measurable (fun z => f (toProduct z) / ∫ a, f (toBase z, a) ∂phaseTwo)
  exact (hf.comp hp).div (hd.comp hb)

private theorem measurable_shiftDirection : Measurable direction := by
  unfold direction recoil rest boostTo invariantMass minkowski total nullVec unitDirection
  fun_prop

private theorem measurable_shiftRatio : Measurable ratio := by
  unfold ratio radius energy total nullVec
  fun_prop

private theorem measurable_shiftTotal {n : ℕ} : Measurable (total (n := n)) := by
  unfold total nullVec
  fun_prop

private theorem measurable_shiftMass : Measurable invariantMass := by
  unfold invariantMass minkowski
  fun_prop

private theorem measurable_shiftRestLeg (i : Fin 2) :
    Measurable (fun z : Four × Space3 => restLeg z.1 z.2 i) := by
  have hm := measurable_shiftMass.comp (measurable_fst : Measurable (Prod.fst : Four × Space3 → Four))
  fin_cases i
  · change Measurable (fun z : Four × Space3 =>
      (invariantMass z.1 / 2, (invariantMass z.1 / 2) • z.2))
    fun_prop
  · change Measurable (fun z : Four × Space3 =>
      (invariantMass z.1 / 2, (-invariantMass z.1 / 2) • z.2))
    fun_prop

private theorem measurable_shiftBoost : Measurable (fun z : Four × Four => boostTo z.1 z.2) := by
  unfold boostTo invariantMass minkowski
  fun_prop

private theorem measurable_shiftUnit : Measurable unitDirection := by
  unfold unitDirection
  fun_prop

private theorem measurable_shiftRadius : Measurable radius := by
  unfold radius
  fun_prop

private theorem measurable_shiftNominal (i : Fin 2) : Measurable (fun k => nominal k i) := by
  have ht : Measurable (total (n := 3)) := measurable_shiftTotal
  have hl := (measurable_shiftRestLeg i).comp (ht.prodMk measurable_shiftDirection)
  exact measurable_shiftBoost.comp (ht.prodMk hl)

private theorem measurable_shiftFour (c : Constants) (i : Fin 2) :
    Measurable (fun z : Shell 3 × ℝ => Canonical.HardShift.shifted c z.1 i z.2) := by
  have ht : Measurable (total (n := 3)) := measurable_shiftTotal
  have hn := measurable_shiftUnit.comp (measurable_shiftNominal i).snd
  have hk := measurable_shiftUnit.comp (measurable_pi_apply (2 : Fin 3) :
    Measurable (fun k : Shell 3 => k 2))
  have ha : Measurable (fun k => emissionAngle k i) := measurable_const.sub (hn.inner hk)
  have hl : Measurable (logFactor c) := by
    unfold logFactor scale energy
    fun_prop
  have hr := measurable_shiftRadius
  unfold Canonical.HardShift.shifted energy
  fun_prop

set_option maxHeartbeats 700000 in
private theorem measurable_shiftIncoming (c : Constants) (i : Fin 2) :
    Measurable (fun z : Shell 3 × Sample => incoming c z.1 i z.2.1 z.2.2) := by
  let P : Shell 3 × Sample → Four := fun z => Canonical.HardShift.shifted c z.1 i z.2.1
  have hmap : Measurable (fun z : Shell 3 × Sample => (z.1, z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hP := (measurable_shiftFour c i).comp hmap
  change Measurable P at hP
  have hn : Measurable (fun z : Shell 3 × Sample => z.2.2.val) :=
    measurable_subtype_coe.comp measurable_snd.snd
  rw [measurable_pi_iff]
  intro j
  let L : Shell 3 × Sample → Four := fun z => restLeg (P z) z.2.2.val j
  have hL := (measurable_shiftRestLeg j).comp (hP.prodMk hn)
  change Measurable L at hL
  change Measurable (fun z => (boostTo (P z) (L z)).2)
  have h := measurable_shiftBoost.comp (hP.prodMk hL)
  exact h.snd

private theorem measurable_shiftScreen :
    Measurable (fun z : Four × Four × Space3 => screenBoost z.1 z.2.1 z.2.2) := by
  have ha : Measurable (fun z : Four × Four × Space3 => boostTo z.1 (0, z.2.2)) :=
    measurable_shiftBoost.comp (show Measurable (fun z : Four × Four × Space3 => (z.1, ((0 : ℝ), z.2.2))) by fun_prop)
  have hp : Measurable (fun z : Four × Four × Space3 => boostTo z.1 z.2.1) :=
    measurable_shiftBoost.comp (show Measurable (fun z : Four × Four × Space3 => (z.1, z.2.1)) by fun_prop)
  change Measurable (fun z : Four × Four × Space3 =>
    (boostTo z.1 (0, z.2.2)).2 - ((boostTo z.1 (0, z.2.2)).1 /
      (boostTo z.1 z.2.1).1) • (boostTo z.1 z.2.1).2)
  fun_prop

private theorem measurable_shiftTurn :
    Measurable (fun z : Space3 × Space3 × Space3 => turn z.1 z.2.1 z.2.2) := by
  unfold turn
  dsimp only
  fun_prop

set_option maxHeartbeats 700000 in
private theorem measurable_shiftSpinVector (c : Constants) (i j : Fin 2) (a : Axis) :
    Measurable (fun z : Shell 3 × Sample => spinVector c z.1 i j z.2.1 z.2.2 a) := by
  let P : Shell 3 × Sample → Four := fun z => Canonical.HardShift.shifted c z.1 i z.2.1
  have hmap : Measurable (fun z : Shell 3 × Sample => (z.1, z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hP := (measurable_shiftFour c i).comp hmap
  change Measurable P at hP
  have hn : Measurable (fun z : Shell 3 × Sample => z.2.2.val) :=
    measurable_subtype_coe.comp measurable_snd.snd
  let initial := fun z : Shell 3 × Sample => boostTo (P z) (restLeg (P z) z.2.2.val j)
  have hi := measurable_shiftBoost.comp (hP.prodMk ((measurable_shiftRestLeg j).comp (hP.prodMk hn)))
  change Measurable initial at hi
  let atRest := fun z : Shell 3 × Sample => screenBoost ((P z).1, -(P z).2) (initial z) (axis a)
  have ha := measurable_shiftScreen.comp
    ((hP.fst.prodMk hP.snd.neg).prodMk (hi.prodMk (measurable_const (a := axis a))))
  change Measurable atRest at ha
  let rotated := fun z : Shell 3 × Sample => turn z.2.2.val (direction z.1) (atRest z)
  have hd := measurable_shiftDirection.comp (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3))
  have hrot := measurable_shiftTurn.comp (hn.prodMk (hd.prodMk ha))
  change Measurable rotated at hrot
  have hT := measurable_shiftTotal (n := 3)
  have hR : Measurable (fun z : Shell 3 × Sample => recoil z.1) := by
    unfold recoil
    have hpi := (measurable_pi_apply (2 : Fin 3) : Measurable (fun k : Shell 3 => k 2)).comp
      (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3))
    have hN : Measurable (fun z : Shell 3 × Sample => nullVec (z.1 2)) := hpi.norm.prodMk hpi
    have hh := hT.comp (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3))
    have hpair := hh.prodMk (hh.sub hN)
    have hflip : Measurable (fun w : Four × Four => ((w.1.1, -w.1.2), w.2)) :=
      (measurable_fst.fst.prodMk measurable_fst.snd.neg).prodMk measurable_snd
    exact measurable_shiftBoost.comp (hflip.comp hpair)
  let L : Shell 3 × Sample → Four := fun z => restLeg (recoil z.1) (direction z.1) j
  have hL := (measurable_shiftRestLeg j).comp (hR.prodMk hd)
  change Measurable L at hL
  let final : Shell 3 × Sample → Four := fun z => boostTo (recoil z.1) (L z)
  have hfinal := measurable_shiftBoost.comp (hR.prodMk hL)
  change Measurable final at hfinal
  let w : Shell 3 × Sample → Space3 := fun z => screenBoost (recoil z.1) (L z) (rotated z)
  have hw := measurable_shiftScreen.comp (hR.prodMk (hL.prodMk hrot))
  change Measurable w at hw
  have ht := hT.comp (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3))
  have hs := measurable_shiftScreen.comp (ht.prodMk (hfinal.prodMk hw))
  unfold spinVector
  exact hs

private theorem measurable_shiftSpinEntry (c : Constants) (i j : Fin 2) (u v : Component) :
    Measurable (fun z : Shell 3 × Sample => spinEntry c z.1 i j z.2.1 z.2.2 u v) := by
  rcases u with ⟨a, b⟩ | u <;> rcases v with ⟨d, e⟩ | v
  · have hd : Measurable (fun v : Space3 => v d) := (PiLp.continuous_apply 2 _ d).measurable
    have he : Measurable (fun v : Space3 => v e) := (PiLp.continuous_apply 2 _ e).measurable
    exact (hd.comp (measurable_shiftSpinVector c i j a)).mul
      (he.comp (measurable_shiftSpinVector c i j b))
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

private theorem measurable_shiftGuard (c : Constants) (i : Fin 2) :
    MeasurableSet {z : Shell 3 × Sample | activeSample z.1 z.2 ∧
      future (Canonical.HardShift.shifted c z.1 i z.2.1)} := by
  have hD := measurable_shiftDirection.comp (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3))
  have hratio := measurable_shiftRatio.comp (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3))
  have hn : Measurable (fun z : Shell 3 × Sample => z.2.2.val) :=
    measurable_subtype_coe.comp measurable_snd.snd
  have hi : Measurable (fun z : Shell 3 × Sample => 1 - ⟪direction z.1, z.2.2.val⟫_ℝ) :=
    measurable_const.sub (hD.inner hn)
  have harg : Measurable (fun z : Shell 3 × Sample => (z.1, z.2.1)) := by fun_prop
  have hP := (measurable_shiftFour c i).comp harg
  exact ((measurableSet_lt (measurable_fst.comp measurable_snd).abs measurable_const).inter
    (measurableSet_lt hi (hratio.pow_const 2))).inter
    ((measurableSet_lt measurable_const hP.fst).inter
      (measurableSet_lt measurable_const (measurable_shiftMass.comp hP)))

theorem measurable_hardShiftSample (c : Constants) (i : Fin 2) (a : Spins 2) (u : Sector 2)
    (hu : ∀ s, Measurable (fun k => u k s)) :
    Measurable (fun z : Shell 3 × Sample => sample c z.1 i a u z.2) := by
  have hj : Measurable (fun z : Shell 3 × Sample => jitter z.2.1) := by
    unfold jitter jitterBump
    exact ((expNegInvGlue.contDiff (n := 0)).continuous.measurable.comp
      (show Measurable (fun z : Shell 3 × Sample => 1 - 4 * z.2.1^2) by fun_prop)).div measurable_const
  have hD := measurable_shiftDirection.comp (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3))
  have hratio := measurable_shiftRatio.comp (measurable_fst : Measurable (Prod.fst : Shell 3 × Sample → Shell 3))
  have hn : Measurable (fun z : Shell 3 × Sample => z.2.2) := by fun_prop
  have ha := measurable_shiftAngular.comp (hratio.prodMk (hD.prodMk hn))
  have hprod (s : Spins 2) : Measurable (fun z : Shell 3 × Sample =>
      ∏ j : Fin 2, spinEntry c z.1 i j z.2.1 z.2.2 (s j) (a j)) :=
    Finset.measurable_prod _ fun j _ => measurable_shiftSpinEntry c i j (s j) (a j)
  have hsum : Measurable (fun z : Shell 3 × Sample => ∑ s : Spins 2,
      ((∏ j : Fin 2, spinEntry c z.1 i j z.2.1 z.2.2 (s j) (a j) : ℝ) : ℂ) *
        u (incoming c z.1 i z.2.1 z.2.2) s) :=
    Finset.measurable_sum _ fun s _ => ((Complex.continuous_ofReal.measurable.comp (hprod s)).mul
      ((hu s).comp (measurable_shiftIncoming c i)))
  exact ((Complex.continuous_ofReal.measurable.comp (hj.mul ha)).mul hsum).piecewise
    (measurable_shiftGuard c i) measurable_const

end QG.Scalar.Scattering
