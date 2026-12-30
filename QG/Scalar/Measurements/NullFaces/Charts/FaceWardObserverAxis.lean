import QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet
import QG.Scalar.Measurements.NullFaces.Charts.FaceNormalGaugeExtension
import QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals
import QG.Scalar.Measurements.NullFaces.Charts.FaceVertexIntrinsicGauge

/-! Observer normalization in the original ADM spacetime. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (coordinate_apply matrixOf_id d4_mul d4_sum)

namespace QG.Scalar.Laboratory

open private faceCartesianAssemble faceCartesianAssemble_components
  from QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet

local notation "admCoordinate" => QG.Scalar.Geometry.Gauge.coordinate

set_option autoImplicit false

private def axisColumn (h : Source) (t : ℝ) (i : Axis) (j : Index) : ℝ :=
  -(if j = 0 then 1 else (1 : ℝ)/2) * h.1 (t,0) i.succ j

private def axisCoefficient (g : Metric4) (h : Source) (t : ℝ) (i : Axis) : Form4 :=
  (g (t,0))⁻¹ *ᵥ axisColumn h t i

/-- The axis-fixing displacement with spatial derivative columns selected
by the inverse of the original ADM metric. -/
def faceWardObserverDisplacement (g : Metric4) (h : Source) : Four → Four :=
  faceCartesianAssemble fun a p => ∑ i : Axis, p.2 i * axisCoefficient g h p.1 i a

private theorem axisCoefficient_smooth {g : Metric4} {h : Source} {S : Set Four}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) (i : Axis) (a : Index) :
    ContDiffOn ℝ ∞ (fun p : Four => axisCoefficient g h p.1 i a)
      ((fun p : Four => (p.1, (0 : Space3))) ⁻¹' S) := by
  have hP : ContDiff ℝ ∞ (fun p : Four => (p.1, (0 : Space3))) :=
    contDiff_fst.prodMk contDiff_const
  simp only [axisCoefficient, Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ => ((inv_contDiffOn_entries hg hd a j).comp hP.contDiffOn
    (fun _ hp => hp)).mul (contDiffOn_const.mul ((hh i.succ j).comp hP.contDiffOn
      (fun _ hp => hp)))

/-- The observer displacement is smooth wherever its projected axis date
belongs to the regular ADM domain. -/
theorem faceWardObserverDisplacement_smooth {g : Metric4} {h : Source} {S : Set Four}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) :
    ContDiffOn ℝ ∞ (faceWardObserverDisplacement g h)
      ((fun p : Four => (p.1, (0 : Space3))) ⁻¹' S) := by
  unfold faceWardObserverDisplacement faceCartesianAssemble
  refine ContDiffOn.sum fun a _ => ?_
  have ha : ContDiffOn ℝ ∞ (fun p : Four => ∑ i : Axis, p.2 i * axisCoefficient g h p.1 i a)
      ((fun p : Four => (p.1, (0 : Space3))) ⁻¹' S) :=
    ContDiffOn.sum fun i _ => (admCoordinate i.succ).contDiff.contDiffOn.mul
      (axisCoefficient_smooth hg hh hd i a)
  exact ha.smul contDiffOn_const

private theorem axisDerivative {g : Metric4} {h : Source} {S : Set Four}
    (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) {t : ℝ} (ht : (t,0) ∈ S) (a j : Index) :
    d4 (fun p => at4 (faceWardObserverDisplacement g h p) a) j (t,0) =
      Fin.cases 0 (fun i => axisCoefficient g h t i a) j := by
  have hP : Continuous (fun p : Four => (p.1, (0 : Space3))) :=
    continuous_fst.prodMk continuous_const
  have hO := hS.preimage hP
  have hDiff (i : Axis) : DifferentiableAt ℝ
      (fun p : Four => axisCoefficient g h p.1 i a) (t,0) :=
    ((axisCoefficient_smooth hg hh hd i a).contDiffAt (hO.mem_nhds ht)).differentiableAt (by simp)
  have hCoord (i : Axis) : d4 (admCoordinate i.succ) j (t,0) = if i.succ = j then 1 else 0 := by
    rw [d4, (admCoordinate i.succ).fderiv]
    simpa only [matrixOf_id, Matrix.one_apply, QG.Scalar.Geometry.Gauge.matrixOf_apply,
      ContinuousLinearMap.id_apply, coordinate_apply] using
      congrArg (fun M : Tensor => M i.succ j) matrixOf_id
  unfold faceWardObserverDisplacement
  rw [faceCartesianAssemble_components]
  change d4 (fun p => ∑ i : Axis, admCoordinate i.succ p * axisCoefficient g h p.1 i a) j (t,0) = _
  have hSum := d4_sum (f := fun i p => admCoordinate i.succ p * axisCoefficient g h p.1 i a)
    Finset.univ (fun i _ => (admCoordinate i.succ).differentiableAt.mul (hDiff i)) j
  rw [hSum]
  have hTerm (i : Axis) :
      d4 (fun p => admCoordinate i.succ p * axisCoefficient g h p.1 i a) j (t,0) =
        (if i.succ = j then 1 else 0) * axisCoefficient g h t i a := by
    rw [d4_mul (admCoordinate i.succ).differentiableAt (hDiff i), hCoord]
    simp [coordinate_apply, at4]
  simp_rw [hTerm]
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [ite_mul]

/-- The moved source fixes the observer axis and its scalar value. Only
the time-time metric entry can survive on that axis. -/
theorem faceWardObserverDisplacement_normalizes {g : Metric4} {φ : Function4}
    {h : Source} {S : Set Four}
    (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) {t : ℝ} (ht : (t,0) ∈ S)
    (hgs : (g (t,0)).IsSymm) (hhs : (h.1 (t,0)).IsSymm) :
    let X := faceWardObserverDisplacement g h
    let w := movePoints g φ h X
    X (t,0) = 0 ∧ w.2 (t,0) = h.2 (t,0) ∧
      ∀ i j, w.1 (t,0) i j = if i = 0 ∧ j = 0 then h.1 (t,0) 0 0 else 0 := by
  intro X w
  have hX : X (t,0) = 0 := by
    simp [X, faceWardObserverDisplacement, faceCartesianAssemble]
  have hRight (i : Axis) (j : Index) :
      ∑ k, g (t,0) j k * axisCoefficient g h t i k = axisColumn h t i j := by
    change (g (t,0) *ᵥ ((g (t,0))⁻¹ *ᵥ _)) j = _
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd _ ht)), one_mulVec]
  have hLeft (i : Axis) (j : Index) :
      ∑ k, g (t,0) k j * axisCoefficient g h t i k = axisColumn h t i j := by
    simpa only [← hgs.apply j] using hRight i j
  have hD (j a : Index) :
      d4 (fun p => at4 (X p) a) j (t,0) = Fin.cases 0 (fun i => axisCoefficient g h t i a) j :=
    axisDerivative hS hg hh hd ht a j
  have hZ (k : Index) : at4 (0 : Four) k = 0 := by cases k using Fin.cases <;> rfl
  refine ⟨hX, by simp [w, movePoints, hX], ?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [w, movePoints, lie, Pi.add_apply, Matrix.add_apply, Matrix.of_apply,
      hX, hZ, hD,
      zero_mul, zero_add, mul_zero, add_zero, Finset.sum_add_distrib, Finset.sum_const_zero,
      Fin.cases_zero, Fin.cases_succ, hLeft, hRight, axisColumn, Fin.succ_ne_zero, true_and,
      false_and, and_false, ite_true, ite_false]
  all_goals try rw [hhs.apply]
  all_goals ring

/-- Each moved metric entry is smooth on the intersection of the original
ADM domain and the cylinder of regular axis dates. -/
theorem faceWardObserverDisplacement_metric_smooth {g : Metric4} {φ : Function4}
    {h : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) (i j : Index) :
    ContDiffOn ℝ ∞ (fun p => (movePoints g φ h (faceWardObserverDisplacement g h)).1 p i j)
      (S ∩ (fun p : Four => (p.1, (0 : Space3))) ⁻¹' S) := by
  let T := S ∩ (fun p : Four => (p.1, (0 : Space3))) ⁻¹' S
  have hT : IsOpen T := hS.inter (hS.preimage (continuous_fst.prodMk continuous_const))
  have hG (a b : Index) := (hg a b).mono (inter_subset_left : T ⊆ S)
  have hX (a : Index) : ContDiffOn ℝ ∞
      (fun p => at4 (faceWardObserverDisplacement g h p) a) T := by
    simpa only [Function.comp_def, coordinate_apply] using (admCoordinate a).contDiff.comp_contDiffOn
      ((faceWardObserverDisplacement_smooth hg hh hd).mono (inter_subset_right : T ⊆ _))
  have hD {f : Function4} (hf : ContDiffOn ℝ ∞ f T) (a : Index) :
      ContDiffOn ℝ ∞ (d4 f a) T :=
    (hf.fderiv_of_isOpen hT (by simp)).clm_apply contDiffOn_const
  change ContDiffOn ℝ ∞ (fun p => h.1 p i j + ∑ k, (
    at4 (faceWardObserverDisplacement g h p) k * d4 (fun z => g z i j) k p +
    g p k j * d4 (fun z => at4 (faceWardObserverDisplacement g h z) k) i p +
    g p i k * d4 (fun z => at4 (faceWardObserverDisplacement g h z) k) j p)) T
  exact ((hh i j).mono inter_subset_left).add (ContDiffOn.sum fun k _ =>
    (((hX k).mul (hD (hG i j) k)).add ((hG k j).mul (hD (hX k) i))).add
      ((hG i k).mul (hD (hX k) j)))

end QG.Scalar.Laboratory
