import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Canonical.Evolution

/-! Joint Fourier reconstruction on the actual signed spacetime data. -/

noncomputable section
open Set QG.ScalarModel QG.Scalar.Geometry
open QG.Canonical.BH.RegularFlow (coordinates)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private fourierEvaluation_contDiffOn positionWeightedMoments
  from QG.Scalar.Geometry.Dirichlet.Fourier

/-- In the original Lebesgue Fourier coordinates, order seven suffices
for joint signed-amplitude, physical-time and spatial C³ of the
actual position field. -/
theorem focusing_signedPosition_contDiffOn {Z : ℝ × ℝ → Amp} {V : Set (ℝ × ℝ)}
    (hZ : ∀ q ∈ V, X 7 (Z q))
    (hC : ContDiffOn ℝ 3 (coordinates 7 ∘ Z) V) (i : Component) :
    ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 => position (Z p.1) i p.2) (V ×ˢ univ) := by
  have h := fourierEvaluation_contDiffOn (n := 3) (fourierSlot 1 i)
    (w := energyFourierWeight 7 positionFourierWeight)
    (fun j hj => positionWeightedMoments (by omega : j + 2 ≤ 7)) hC
  exact h.congr (fun p hp => (positionEvaluation_eq (by decide : 2 ≤ 7) (hZ p.1 hp.1) i p.2).symm)

/-- For the original signed evolution, reconstruction of the metric
requires only the three sampled ADM corrections and the same weighted
coordinate regularity as the scalar. -/
theorem focusing_signedFields_contDiffOn {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) (y : Amp) {V : Set (ℝ × ℝ)}
    (hZ : ∀ q ∈ V, X 7 (e.flow (q.1 • y) q.2))
    (hC : ContDiffOn ℝ 3 (fun q : ℝ × ℝ => coordinates 7 (e.flow (q.1 • y) q.2)) V)
    (hu : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 =>
      (e.lift (e.flow (p.1.1 • y) p.1.2)).1.1 p.2) (V ×ˢ univ))
    (hN : ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 =>
      (e.lift (e.flow (p.1.1 • y) p.1.2)).2.1 p.2) (V ×ˢ univ))
    (hV : ∀ i : Axis, ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 =>
      (e.lift (e.flow (p.1.1 • y) p.1.2)).2.2 i p.2) (V ×ˢ univ)) :
    (∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 =>
      metricPath c e.lift (e.flow (p.1.1 • y)) (p.1.2,p.2) i j) (V ×ˢ univ)) ∧
    ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 =>
      scalarPath (e.flow (p.1.1 • y)) (p.1.2,p.2)) (V ×ˢ univ) := by
  let Z (q : ℝ × ℝ) := e.flow (q.1 • y) q.2
  let G (p : (ℝ × ℝ) × Space3) := spatialMetric c (Z p.1) (e.lift (Z p.1)) p.2
  let N (p : (ℝ × ℝ) × Space3) := 1 + (e.lift (Z p.1)).2.1 p.2
  let W (i : Axis) (p : (ℝ × ℝ) × Space3) := (e.lift (Z p.1)).2.2 i p.2
  let S (i : Axis) (p : (ℝ × ℝ) × Space3) := ∑ j, G p i j * W j p
  have hP (i : Component) := focusing_signedPosition_contDiffOn (Z := Z) hZ hC i
  have hG (i j : Axis) : ContDiffOn ℝ 3 (fun p => G p i j) (V ×ˢ univ) :=
    ((contDiffOn_const.add hu).mul contDiffOn_const).add (contDiffOn_const.mul (hP (tt i j)))
  have hLapse : ContDiffOn ℝ 3 N (V ×ˢ univ) := contDiffOn_const.add hN
  have hShift (i : Axis) : ContDiffOn ℝ 3 (S i) (V ×ˢ univ) :=
    ContDiffOn.sum fun j _ => (hG i j).mul (hV j)
  refine ⟨?_, hP sc⟩
  intro i j
  change ContDiffOn ℝ 3 (fun p => assemble (G p) (N p) (fun k => W k p) i j) (V ×ˢ univ)
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact (hLapse.pow 2).neg.add (ContDiffOn.sum fun k _ => (hShift k).mul (hV k))
    · exact hShift l
  · exact Fin.cases (hShift k) (hG k) j

end QG.Scalar.Laboratory
