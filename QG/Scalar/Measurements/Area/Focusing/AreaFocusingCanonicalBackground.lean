import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCanonicalMetric
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingMatchedBackground

/-! The focusing chart for the original canonical weak bundle. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

/-- The actual canonical weak-bundle rays have a common signed focusing chart,
using the metric and scalar reconstructed from the selected background. -/
theorem weakBundle_physicalFocusing {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hy : SmoothEnergy (toEnergy c f)) {B b : ℝ} (hB : 0 < B) (hBb : B < b) :
    Nonempty (MatchedSkyFocusingChart c
      (fun a => metricPath c e.lift (e.flow (a • toEnergy c f)))
      (fun a => scalarPath (e.flow (a • toEnergy c f))) U B) := by
  let tip : Four := (2 * I.center, 0)
  let M := |tip.1| + b + 1
  have hb : 0 < b := hB.trans hBb
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨A, hA, hZero, hMetric⟩ := canonical_ray_metric_contDiffOn e hy hM
  let V : Set (ℝ × Four) := {p | p.1 ∈ A ∧ p.2.1 ∈ Ioo (-M) M}
  have hV : IsOpen V := (hA.preimage continuous_fst).inter
    (isOpen_Ioo.preimage continuous_snd.fst)
  have hTube (n : Space3) (_hn : n ∈ sphere (0 : Space3) 1) (t : ℝ) (ht : t ∈ Icc 0 b) :
      (0, tip + t • ((-1, n) : Four)) ∈ V := by
    refine ⟨hZero, abs_lt.mp ?_⟩
    change |tip.1 + t * (-1)| < M
    calc
      |tip.1 + t * (-1)| ≤ |tip.1| + |t * (-1)| := abs_add_le _ _
      _ ≤ |tip.1| + b := by
        simpa only [abs_mul, abs_neg, abs_one, mul_one, abs_of_nonneg ht.1] using
          add_le_add_right ht.2 |tip.1|
      _ < M := lt_add_of_pos_right _ zero_lt_one
  exact weakBundle_physicalFocusing_of_signedMetric hBundle hy hB hBb hV hTube
    (fun i j => (hMetric i j).of_le (by simp))

end QG.Scalar.Laboratory
