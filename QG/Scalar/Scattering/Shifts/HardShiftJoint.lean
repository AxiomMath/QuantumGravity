import QG.Scalar.Scattering.Shifts.HardShiftDomain

/-! Joint measurable representatives for the hard shift with a fixed
Cartesian spectator parameter. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_shiftIncoming from QG.Scalar.Scattering.Shifts.HardShiftMeasurable
open private measurable_hardShiftMarkedFactor measurable_hardShiftSoft
  from QG.Scalar.Scattering.Shifts.HardShiftMarkedLimit
open private measurableSet_hardShiftCut from QG.Scalar.Scattering.Shifts.HardShiftMarkedBound

local instance hardShiftJointPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance hardShiftJointSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

variable {X : Type*} [MeasurableSpace X]

private def hardShiftSpinBasis (s : Spins 2) : Sector 2 := fun _ i => if i = s then 1 else 0

private theorem sample_eq_spinBasis (c : Constants) (k : Shell 3) (i : Fin 2) (a : Spins 2)
    (u : Sector 2) (z : Sample) :
    sample c k i a u z = ∑ s : Spins 2,
      sample c k i a (hardShiftSpinBasis s) z * u (incoming c k i z.1 z.2) s := by
  simp only [sample]
  split_ifs with hz
  · simp only [hardShiftSpinBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_assoc]
  · simp only [zero_mul, Finset.sum_const_zero]

attribute [local irreducible] sample incoming in
set_option maxHeartbeats 320000 in
theorem measurable_hardShiftSample_joint (c : Constants) (i : Fin 2) (a : Spins 2)
    {u : X → Sector 2} (hu : ∀ s, Measurable (fun p : X × Shell 2 => u p.1 p.2 s)) :
    Measurable (fun z : (X × Shell 3) × Sample => sample c z.1.2 i a (u z.1.1) z.2) := by
  let g (z : (X × Shell 3) × Sample) : Shell 3 × Sample := (z.1.2,z.2)
  have hg : Measurable g := measurable_fst.snd.prodMk measurable_snd
  have hi : Measurable (fun z : (X × Shell 3) × Sample =>
      incoming c z.1.2 i z.2.1 z.2.2) :=
    (measurable_shiftIncoming c i).comp hg
  have hterm (s : Spins 2) : Measurable (fun z : (X × Shell 3) × Sample =>
      sample c z.1.2 i a (hardShiftSpinBasis s) z.2 *
        u z.1.1 (incoming c z.1.2 i z.2.1 z.2.2) s) := by
    have hK : Measurable (fun z : Shell 3 × Sample =>
        sample c z.1 i a (hardShiftSpinBasis s) z.2) :=
      measurable_hardShiftSample c i a _ (fun _ => measurable_const)
    exact (hK.comp hg).mul ((hu s).comp (measurable_fst.fst.prodMk hi))
  have eq : (fun z : (X × Shell 3) × Sample => sample c z.1.2 i a (u z.1.1) z.2) =
      fun z => ∑ s : Spins 2, sample c z.1.2 i a (hardShiftSpinBasis s) z.2 *
        u z.1.1 (incoming c z.1.2 i z.2.1 z.2.2) s :=
    funext fun z => sample_eq_spinBasis c z.1.2 i a (u z.1.1) z.2
  exact Eq.mpr (congrArg (fun f => Measurable f) eq)
    (Finset.measurable_sum Finset.univ fun s _ => hterm s)

set_option maxHeartbeats 900000 in
theorem measurable_hardShiftFreeMarked_joint (c : Constants) (B D t : ℝ)
    {u : X → Sector 2} (hu : ∀ s, Measurable (fun p : X × Shell 2 => u p.1 p.2 s))
    (a : Spins 3) :
    Measurable (fun z : X × Shell 3 => hardShiftFreeMarked c B D t (u z.1) z.2 a) := by
  let G (i : Fin 2) : (X × Shell 3) × Sample → ℂ := fun z =>
    hardShiftFreePhase c t z.1.2 i z.2 * sample c z.1.2 i (fun j => a j.castSucc) (u z.1.1) z.2
  have hm : Measurable (fun z : (X × Shell 3) × Sample => (z.1.2,z.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have hG (i : Fin 2) : Measurable (G i) :=
    ((measurable_hardShiftFreePhase c t i).comp hm).mul (measurable_hardShiftSample_joint c i _ hu)
  have hJ (i : Fin 2) : Measurable (fun k : X × Shell 3 => ∫ z, G i (k,z) ∂sampleMeasure) :=
    (hG i).stronglyMeasurable.integral_prod_right'.measurable
  have hS (i : Fin 2) : Measurable (fun k : X × Shell 3 => (soft k.2 i (a 2) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_hardShiftSoft i (a 2)).comp measurable_snd)
  have hF : Measurable (fun k : X × Shell 3 =>
      ((-c.vertex * hardShiftMask c B (arguments k.2) / (2 * radius k.2) : ℝ) : ℂ)) :=
    (measurable_hardShiftMarkedFactor c B).comp measurable_snd
  have hcut : MeasurableSet {k : X × Shell 3 |
      massShell k.2 ∧ hardShiftMask c B (arguments k.2) ≠ 0 ∧ energy k.2 ≤ D} :=
    (measurableSet_hardShiftCut c B D).preimage measurable_snd
  have hsum : Measurable (fun k : X × Shell 3 => ∑ i : Fin 2,
      (soft k.2 i (a 2) : ℂ) * ∫ z, G i (k,z) ∂sampleMeasure) :=
    Finset.measurable_sum Finset.univ fun i _ => (hS i).mul (hJ i)
  exact (hF.mul hsum).piecewise hcut (measurable_const (a := (0 : ℂ)))

end QG.Scalar.Scattering
