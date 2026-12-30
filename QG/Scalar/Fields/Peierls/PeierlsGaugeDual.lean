import QG.Scalar.Fields.Peierls.PeierlsGaugeCutoff
import QG.Scalar.Fields.Peierls.PeierlsGaugeJets
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! The canonical cutoff error as a linear functional of the cutoff jets. -/

noncomputable section

open Matrix MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Scalar.Geometry (sobolevCutoff)

private theorem metricTerm_add (h : Metric3) (Y : Vector3) (x : Space3) (α α' : Axis → ℝ) :
    cutoffMetricTerm h Y (α + α') x =
      cutoffMetricTerm h Y α x + cutoffMetricTerm h Y α' x := by
  ext i j
  simp only [cutoffMetricTerm, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem metricTerm_scale (h : Metric3) (Y : Vector3) (x : Space3) (r : ℝ)
    (α : Axis → ℝ) :
    cutoffMetricTerm h Y (r • α) x = r • cutoffMetricTerm h Y α x := by
  ext i j
  simp only [cutoffMetricTerm, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem momentumTerm_add (P : Metric3) (Y : Vector3) (x : Space3) (α α' : Axis → ℝ) :
    cutoffLieMomentumTerm P Y (α + α') x =
      cutoffLieMomentumTerm P Y α x + cutoffLieMomentumTerm P Y α' x := by
  ext i j
  simp only [cutoffLieMomentumTerm, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

private theorem momentumTerm_scale (P : Metric3) (Y : Vector3) (x : Space3) (r : ℝ)
    (α : Axis → ℝ) :
    cutoffLieMomentumTerm P Y (r • α) x = r • cutoffLieMomentumTerm P Y α x := by
  ext i j
  simp only [cutoffLieMomentumTerm, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem hessianTerm_add (h : Metric3) (m : Function3) (x : Space3)
    (α α' : Axis → ℝ) (β β' : Mat3) :
    cutoffLapseHessian h m (α + α') (β + β') x =
      cutoffLapseHessian h m α β x + cutoffLapseHessian h m α' β' x := by
  ext i j
  simp only [cutoffLapseHessian, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add,
    add_mul, Finset.sum_add_distrib]
  ring

private theorem hessianTerm_scale (h : Metric3) (m : Function3) (x : Space3) (r : ℝ)
    (α : Axis → ℝ) (β : Mat3) :
    cutoffLapseHessian h m (r • α) (r • β) x = r • cutoffLapseHessian h m α β x := by
  ext i j
  simp only [cutoffLapseHessian, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, mul_sub, Finset.mul_sum]
  have hs : (∑ k, gamma3 h x k i j * m x * (r * α k)) =
      ∑ k, r * (gamma3 h x k i j * m x * α k) := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs]
  ring

private theorem curvatureTerm_add (c : Constants) (h : Metric3) (x : Space3) (β β' : Mat3) :
    cutoffCurvatureTerm c h (β + β') x =
      cutoffCurvatureTerm c h β x + cutoffCurvatureTerm c h β' x := by
  ext i j
  simp only [cutoffCurvatureTerm, dot3_add_right, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, raised, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring

private theorem curvatureTerm_scale (c : Constants) (h : Metric3) (x : Space3) (r : ℝ)
    (β : Mat3) :
    cutoffCurvatureTerm c h (r • β) x = r • cutoffCurvatureTerm c h β x := by
  let B := (h x)⁻¹
  have hdot : dot3 B (r • β) = r * dot3 B β := by
    rw [dot3_comm B (r • β), dot3_scale, dot3_comm β B]
  have hraise : raised B (r • β) = r • raised B β := by
    ext i j
    simp only [raised, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  ext i j
  change (((Real.sqrt (h x).det / c.gamma) • (dot3 B (r • β) • B - raised B (r • β))) i j) =
    (r • ((Real.sqrt (h x).det / c.gamma) • (dot3 B β • B - raised B β))) i j
  rw [hdot, hraise]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The pointwise linear functional whose inputs are the first and second
spatial derivatives of the same multiplier cutoff. -/
def gaugeCutoffJetPair (c : Constants) (z : QG.Geometry.Fields) (p : Potentials)
    (m : Function3) (Y : Vector3) (U : Direction) (x : Space3) :
    ((Axis → ℝ) × Mat3) →ₗ[ℝ] ℝ where
  toFun a := dot3 (cutoffMetricTerm (z.metric c p) Y a.1 x) U.momentum -
      dot3 (cutoffLieMomentumTerm (z.momentum c p) Y a.1 x -
        cutoffCurvatureTerm c (z.metric c p) (cutoffLapseHessian (z.metric c p) m a.1 a.2 x) x)
          U.metric - (∑ i, scalarFlow (z.metric c p) z m Y i x * a.1 i) * U.phi
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, metricTerm_add, momentumTerm_add, hessianTerm_add,
      curvatureTerm_add, dot3_add_left, dot3_sub_left, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    have hfst : ((r • a : (Axis → ℝ) × Mat3).1) = r • a.1 := rfl
    have hsnd : ((r • a : (Axis → ℝ) × Mat3).2) = r • a.2 := rfl
    simp only [hfst, hsnd, metricTerm_scale, momentumTerm_scale,
      hessianTerm_scale, curvatureTerm_scale, dot3_scale, dot3_sub_left, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have he : (∑ i, scalarFlow (z.metric c p) z m Y i x * (r * a.1 i)) =
        r * ∑ i, scalarFlow (z.metric c p) z m Y i x * a.1 i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    ring

/-- The cutoff-gradient coefficient of the full ADM canonical gauge pairing. -/
def gaugeCutoffFirstCoeff (c : Constants) (z : QG.Geometry.Fields) (p : Potentials)
    (m : Function3) (Y : Vector3) (U : Space3 → Direction) (i : Axis) (x : Space3) : ℝ :=
  gaugeCutoffJetPair c z p m Y (U x) x (Pi.single i 1, 0)

/-- The cutoff-Hessian coefficient of the full ADM canonical gauge pairing. -/
def gaugeCutoffSecondCoeff (c : Constants) (z : QG.Geometry.Fields) (p : Potentials)
    (m : Function3) (Y : Vector3) (U : Space3 → Direction) (i j : Axis) (x : Space3) : ℝ :=
  gaugeCutoffJetPair c z p m Y (U x) x (0, Matrix.single i j 1)

private theorem gaugeCutoffJetPair_eq_sum (c : Constants) (z : QG.Geometry.Fields) (p : Potentials)
    (m : Function3) (Y : Vector3) (U : Space3 → Direction) (x : Space3)
    (α : Axis → ℝ) (β : Mat3) :
    gaugeCutoffJetPair c z p m Y (U x) x (α, β) =
      (∑ i, α i * gaugeCutoffFirstCoeff c z p m Y U i x) +
        ∑ i, ∑ j, β i j * gaugeCutoffSecondCoeff c z p m Y U i j x := by
  have hα : α = ∑ i : Axis, α i • Pi.single i (1 : ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have hβ : β = ∑ i : Axis, ∑ j : Axis, β i j • Matrix.single i j (1 : ℝ) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single β
  have hα' : (α, (0 : Mat3)) = ∑ i : Axis, α i • (Pi.single i (1 : ℝ), (0 : Mat3)) := by
    simpa only [map_sum, map_smul, LinearMap.inl_apply] using congrArg
      (LinearMap.inl ℝ (Axis → ℝ) Mat3) hα
  have hβ' : ((0 : Axis → ℝ), β) =
      ∑ i : Axis, ∑ j : Axis, β i j • ((0 : Axis → ℝ), Matrix.single i j (1 : ℝ)) := by
    simpa only [map_sum, map_smul, LinearMap.inr_apply] using congrArg
      (LinearMap.inr ℝ (Axis → ℝ) Mat3) hβ
  have hpair : (α, β) = (∑ i : Axis, α i • (Pi.single i (1 : ℝ), (0 : Mat3))) +
      ∑ i : Axis, ∑ j : Axis, β i j • ((0 : Axis → ℝ), Matrix.single i j (1 : ℝ)) := by
    rw [← hα', ← hβ']
    simp
  rw [hpair]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, gaugeCutoffFirstCoeff, gaugeCutoffSecondCoeff]

theorem gauge_pairing_cutoff_coefficients {c : Constants} {z : QG.Geometry.Fields}
    {p : Potentials} {m : Function3} {Y : Vector3} (hR : RegularState c z p)
    (hm : ContDiff ℝ 2 m) (hY : Current Y) (U : Space3 → Direction) (n : ℕ) (x : Space3) :
    pairing (compactGaugeDirection c z p m Y n x) (U x) -
      sobolevCutoff n x * pairing (generator c z p m Y x) (U x) =
      (∑ i, partialD (sobolevCutoff n) i x * gaugeCutoffFirstCoeff c z p m Y U i x) +
      ∑ i, ∑ j, partialD (partialD (sobolevCutoff n) j) i x *
        gaugeCutoffSecondCoeff c z p m Y U i j x := by
  rw [compactGaugeDirection, gauge_pairing_cutoff_eq hR (sobolevCutoff n).contDiff hm hY]
  exact gaugeCutoffJetPair_eq_sum c z p m Y U x _ _

theorem fullCanonicalForm_gauge_of_cutoffCoefficients
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    {m : Function3} {Y : Vector3} {U : Space3 → Direction} (hR : RegularState c z p)
    (hm : ContDiff ℝ 2 m) (hY : Current Y)
    (hI : Integrable (fun x => pairing (generator c z p m Y x) (U x)))
    (hCut : ∀ n, Integrable (fun x => pairing (compactGaugeDirection c z p m Y n x) (U x)) ∧
      fullCanonicalForm (compactGaugeDirection c z p m Y n) U = 0)
    (hA : ∀ i, MemLp (gaugeCutoffFirstCoeff c z p m Y U i) (3/2) volume)
    (hB : ∀ i j, MemLp (gaugeCutoffSecondCoeff c z p m Y U i j) 3 volume) :
    fullCanonicalForm (generator c z p m Y) U = 0 :=
  fullCanonicalForm_gauge_of_dual hI hCut hA hB (gauge_pairing_cutoff_coefficients hR hm hY U)

end QG.Scalar.Fields
