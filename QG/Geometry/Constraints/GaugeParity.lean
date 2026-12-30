import QG.Geometry.Constraints.GaugeLift
import QG.Geometry.Constraints.Parity

/-! The gauge equations under momentum reversal and scalar parity. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

namespace Parity

variable {c : Constants} {z : Label} {p : Potentials}

private theorem fields_metric_act (e : Parity) :
    (fields (e.act z)).metric c (e.potentials p) = (fields z).metric c p :=
  e.metric_act c z p

private theorem fields_momentum_reversal :
    (fields (reversal.act z)).momentum c (reversal.potentials p) = -(fields z).momentum c p :=
  piTensor_reversal c z p

private theorem fields_momentum_scalar :
    (fields (scalar.act z)).momentum c (scalar.potentials p) = (fields z).momentum c p :=
  piTensor_scalar c z p

private theorem entryD_neg (P : Metric3) (a i j : Axis) :
    entryD (-P) a i j = -entryD P a i j :=
  partialD_neg (fun x => P x i j) a

private theorem lieMomentum_reversal (P : Metric3) (V : Vector3) (i : Axis) (x : Space3) :
    lieMomentum (-P) (-V) i x = lieMomentum P V i x := by
  simp only [lieMomentum, entryD_neg, Pi.neg_apply, Matrix.neg_apply, partialD_neg, neg_mul_neg]

private theorem lieMetric_reversal (h : Metric3) (V : Vector3) (i j : Axis) (x : Space3) :
    lieMetric h (-V) i j x = -lieMetric h V i j x := by
  simp only [lieMetric, Pi.neg_apply, partialD_neg, neg_mul, mul_neg, ← neg_add,
    Finset.sum_neg_distrib]

private theorem unitStress_reversal (i : Axis) (x : Space3) :
    unitStress c (fields (reversal.act z)) (reversal.potentials p) i x =
      unitStress c (fields z) p i x := by
  have hphi : (fields (reversal.act z)).phi = (fields z).phi := rfl
  have hpi : (fields (reversal.act z)).pi x = -(fields z).pi x := rfl
  simp only [unitStress, fields_metric_act, fields_momentum_reversal, hphi, hpi, Pi.neg_apply,
    Matrix.neg_apply, Matrix.neg_mul, Matrix.mul_neg, dot3_neg_left, dot3_neg_right,
    neg_neg, neg_mul_neg, neg_div, neg_sq]

private theorem unitStress_scalar (i : Axis) (x : Space3) :
    unitStress c (fields (scalar.act z)) (scalar.potentials p) i x =
      unitStress c (fields z) p i x := by
  have hphi : (fields (scalar.act z)).phi = -(fields z).phi := rfl
  have hpi : (fields (scalar.act z)).pi x = -(fields z).pi x := rfl
  simp only [unitStress, fields_metric_act, fields_momentum_scalar, hphi, hpi, partialD_neg,
    Pi.neg_apply, mul_neg, neg_mul, neg_neg, neg_div, neg_sq, Finset.sum_neg_distrib]

private theorem normalSpeed_reversal (i j : Axis) (x : Space3) :
    normalSpeed c (fields (reversal.act z)) (reversal.potentials p) i j x =
      -normalSpeed c (fields z) p i j x := by
  simp only [normalSpeed, fields_metric_act, fields_momentum_reversal, Pi.neg_apply,
    Matrix.neg_mul, Matrix.neg_apply, dot3_neg_right, mul_neg, neg_div, neg_sub_neg]
  ring

private theorem gaugeShift_reversal (n : Function3) (V : Vector3) (i : Axis) (x : Space3) :
    gaugeShift c (fields (reversal.act z)) (reversal.potentials p) n (-V) i x =
      -gaugeShift c (fields z) p n V i x := by
  have hRate (a b : Axis) (y : Space3) :
      metricRate c (fields (reversal.act z)) (reversal.potentials p) n (-V) a b y =
        -metricRate c (fields z) p n V a b y := by
    simp only [metricRate, normalSpeed_reversal, fields_metric_act, lieMetric_reversal,
      mul_neg, ← neg_add]
  have hEntry (j : Axis) :
      (fun y => metricRate c (fields (reversal.act z)) (reversal.potentials p) n (-V) i j y -
        kr i j * (∑ k, metricRate c (fields (reversal.act z)) (reversal.potentials p) n (-V) k k y) / 3) =
      -(fun y => metricRate c (fields z) p n V i j y -
        kr i j * (∑ k, metricRate c (fields z) p n V k k y) / 3) := by
    funext y
    simp only [hRate, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_div, neg_sub_neg, neg_sub]
  simp only [gaugeShift, hEntry, partialD_neg, Pi.neg_apply, Finset.sum_neg_distrib]

private theorem gaugeShift_scalar (n : Function3) (V : Vector3) (i : Axis) (x : Space3) :
    gaugeShift c (fields (scalar.act z)) (scalar.potentials p) n V i x =
      gaugeShift c (fields z) p n V i x := by
  simp only [gaugeShift, metricRate, normalSpeed, fields_metric_act, fields_momentum_scalar]

/-- Both parity actions preserve the vanishing of the lapse and shift gauge equations. -/
theorem preserves (e : Parity) {c : Constants} {z : Label} {p w : Potentials}
    (hw : PreservesGauge c (fields z) p w) :
    PreservesGauge c (fields (e.act z)) (e.potentials p) (e.potentials w) := by
  have hTrace (x : Space3) : gaugeTrace c (fields z) p (1 + w.u) w.Y x = 0 :=
    congrFun hw (none, x)
  have hShift (i : Axis) (x : Space3) : gaugeShift c (fields z) p (1 + w.u) w.Y i x = 0 :=
    congrFun hw (some i, x)
  unfold PreservesGauge
  funext b
  obtain ⟨i, x⟩ := b
  cases e with
  | reversal =>
    cases i with
    | none =>
      change gaugeTrace c (fields (reversal.act z)) (reversal.potentials p) (1 + w.u) (-w.Y) x = 0
      simpa only [gaugeTrace, fields_momentum_reversal, lieMomentum_reversal, unitStress_reversal,
        fields_metric_act] using hTrace x
    | some i =>
      change gaugeShift c (fields (reversal.act z)) (reversal.potentials p) (1 + w.u) (-w.Y) i x = 0
      rw [gaugeShift_reversal, hShift i x, neg_zero]
  | scalar =>
    cases i with
    | none =>
      change gaugeTrace c (fields (scalar.act z)) (scalar.potentials p) (1 + w.u) w.Y x = 0
      simpa only [gaugeTrace, fields_momentum_scalar, unitStress_scalar, fields_metric_act] using hTrace x
    | some i =>
      change gaugeShift c (fields (scalar.act z)) (scalar.potentials p) (1 + w.u) w.Y i x = 0
      rw [gaugeShift_scalar, hShift i x]

end Parity
end QG.Geometry
