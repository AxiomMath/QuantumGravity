import QG.Scalar.Fields.Operators.Centres

/-! A threshold chosen on the common weak ball before the high-clock sectors. -/

noncomputable section
namespace QG.Scalar.Barriers
open ScalarModel Boson Fields

def threshold (c : Constants) (r : ℝ) : ℝ := 2 * centreBound c r + 3

theorem threshold_margin (c : Constants) (r : ℝ) :
    2 * centreBound c r + 2 < threshold c r := by
  unfold threshold
  linarith

theorem threshold_pos (c : Constants) (r : ℝ) : 0 < threshold c r := by
  unfold threshold
  linarith [centreBound_nonneg c r]

theorem threshold_centres {c : Constants} {r : ℝ} (x : Realized c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = (lateShear c).boundary S b)
    (hv : x.J S.vac = S.vac) (w : ScalarModel.Field x) (e : QG.Canonical.Background x)
    (he : e.bound * e.small ≤ r) :
    QG.Canonical.BH.protectedCentres w e (threshold c r) :=
  centreBound_spec (threshold_margin c r) x S b hx hv w e he

end QG.Scalar.Barriers
