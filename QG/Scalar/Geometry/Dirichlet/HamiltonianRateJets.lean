import QG.Scalar.Geometry.Dirichlet.MetricCoefficientJets
import QG.Geometry.Constraints.LocalGenerator

/-! Ordered spatial L² jets of the local canonical tensor velocities. -/

noncomputable section
open Matrix
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

/-- The spatial input jets used by the tensor evolution formulas. The metric
needs a uniform determinant lower bound on the selected chart. -/
structure HamiltonianRateJetBounds (h P : Metric3) (N : Function3) (V : Vector3)
    (w : Function3) (a : Vector3) : Prop where
  metric (i j : Axis) : SpatialLpJets ∞ 3 (fun x => h x i j)
  metricGradient (k i j : Axis) : SpatialLpJets 2 3 (entryD h k i j)
  determinant : ∃ ε > 0, ∀ x, ε ≤ (h x).det
  lapse : SpatialLpJets ∞ 3 N
  lapseSecond (i j : Axis) : SpatialLpJets 2 2 (partialD (partialD N j) i)
  shift (i : Axis) : SpatialLpJets ∞ 3 (V i)
  shiftGradient (i j : Axis) : SpatialLpJets 2 3 (partialD (V i) j)
  momentum (i j : Axis) : SpatialLpJets 2 3 (fun x => P x i j)
  momentumBound (i j : Axis) : SpatialLpJets ∞ 2 (fun x => P x i j)
  scalarMomentum : SpatialLpJets 2 2 w
  scalarMomentumBound : SpatialLpJets ∞ 2 w
  scalarGradient (i : Axis) : SpatialLpJets 2 2 (a i)
  scalarGradientBound (i : Axis) : SpatialLpJets ∞ 2 (a i)

private theorem matrixProdLeft {p : ℝ≥0∞} {s : ℕ} {A B : Metric3}
    (hA : ∀ i j : Axis, SpatialLpJets ∞ s (fun x => A x i j))
    (hB : ∀ i j : Axis, SpatialLpJets p s (fun x => B x i j)) (i j : Axis) :
    SpatialLpJets p s (fun x => (A x * B x) i j) := by
  simp only [Matrix.mul_apply]
  exact SpatialLpJets.sum _ fun k _ => (hA i k).mulLeft (hB k j)

private theorem matrixProdRight {p : ℝ≥0∞} {s : ℕ} {A B : Metric3}
    (hA : ∀ i j : Axis, SpatialLpJets p s (fun x => A x i j))
    (hB : ∀ i j : Axis, SpatialLpJets ∞ s (fun x => B x i j)) (i j : Axis) :
    SpatialLpJets p s (fun x => (A x * B x) i j) := by
  simp only [Matrix.mul_apply]
  exact SpatialLpJets.sum _ fun k _ => (hA i k).mulRight (hB k j)

private theorem dotJets {p : ℝ≥0∞} {s : ℕ} {A B : Metric3}
    (hA : ∀ i j : Axis, SpatialLpJets ∞ s (fun x => A x i j))
    (hB : ∀ i j : Axis, SpatialLpJets p s (fun x => B x i j)) :
    SpatialLpJets p s (fun x => dot3 (A x) (B x)) := by
  unfold dot3
  exact SpatialLpJets.sum _ fun i _ => SpatialLpJets.sum _ fun j _ => (hA i j).mulLeft (hB i j)

private theorem raisedJets {p : ℝ≥0∞} {s : ℕ} {B S : Metric3}
    (hB : ∀ i j : Axis, SpatialLpJets ∞ s (fun x => B x i j))
    (hS : ∀ i j : Axis, SpatialLpJets p s (fun x => S x i j)) (i j : Axis) :
    SpatialLpJets p s (fun x => raised (B x) (S x) i j) := by
  simp only [raised, Matrix.of_apply]
  exact SpatialLpJets.sum _ fun k _ => SpatialLpJets.sum _ fun l _ =>
    ((hB i k).mulLeft (hB j l)).mulLeft (hS k l)

private theorem connectionJets {p : ℝ≥0∞} {s : ℕ} {h : Metric3}
    (hB : ∀ i j : Axis, SpatialLpJets ∞ s (fun x => (h x)⁻¹ i j))
    (hD : ∀ k i j : Axis, SpatialLpJets p s (entryD h k i j)) (a i j : Axis) :
    SpatialLpJets p s (fun x => gamma3 h x a i j) := by
  unfold gamma3
  apply SpatialLpJets.divConst
  exact SpatialLpJets.sum _ fun b _ => (hB a b).mulLeft
    (((hD i b j).add (hD j b i)).sub (hD b i j))

private theorem ricciJets {h : Metric3}
    (hΓ : ∀ a i j : Axis, SpatialLpJets 2 3 (fun x => gamma3 h x a i j))
    (hΓb : ∀ a i j : Axis, SpatialLpJets ∞ 2 (fun x => gamma3 h x a i j)) (i j : Axis) :
    SpatialLpJets 2 2 (fun x => ricci3 h x i j) := by
  unfold ricci3
  exact SpatialLpJets.sum _ fun k _ => (((hΓ k i j).diff k).sub ((hΓ k i k).diff j)).add
    (SpatialLpJets.sum _ fun l _ =>
      ((hΓb k k l).mulLeft ((hΓ l i j).lower (by decide))).sub
        ((hΓb k j l).mulLeft ((hΓ l i k).lower (by decide))))

private theorem curvatureJets {h : Metric3} {N : Function3}
    (hB : ∀ i j : Axis, SpatialLpJets ∞ 2 (fun x => (h x)⁻¹ i j))
    (hΓ : ∀ a i j : Axis, SpatialLpJets 2 3 (fun x => gamma3 h x a i j))
    (hΓb : ∀ a i j : Axis, SpatialLpJets ∞ 2 (fun x => gamma3 h x a i j))
    (hN : SpatialLpJets ∞ 3 N)
    (hN₂ : ∀ i j : Axis, SpatialLpJets 2 2 (partialD (partialD N j) i)) (i j : Axis) :
    SpatialLpJets 2 2 (fun x => CurvatureChange.load h N x i j) := by
  let B : Metric3 := fun x => (h x)⁻¹
  let R : Metric3 := fun x => Matrix.of (ricci3 h x)
  let H : Metric3 := CurvatureChange.hessian h N
  have hR (a b : Axis) : SpatialLpJets 2 2 (fun x => R x a b) := ricciJets hΓ hΓb a b
  have hScalar : SpatialLpJets 2 2 (fun x => scalar3 h x) := dotJets hB hR
  have hH (a b : Axis) : SpatialLpJets 2 2 (fun x => H x a b) := by
    exact (hN₂ a b).sub (SpatialLpJets.sum _ fun k _ =>
      ((hΓ k a b).lower (by decide)).mulRight (hN.diff k))
  simp only [CurvatureChange.load, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((hN.lower (by decide)).mulLeft ((raisedJets hB hR i j).sub
    ((hScalar.divConst 2).mulRight (hB i j)))).add
      (((dotJets hB hH).mulRight (hB i j)).sub (raisedJets hB hH i j))

private theorem pressureJets {h P : Metric3} {w : Function3} {a : Vector3}
    (γ : ℝ) {N : Function3} {V : Vector3} (H : HamiltonianRateJetBounds h P N V w a)
    (hB : ∀ i j : Axis, SpatialLpJets ∞ 2 (fun x => (h x)⁻¹ i j))
    (hv : SpatialLpJets ∞ 2 (fun x => Real.sqrt (h x).det))
    (hvInv : SpatialLpJets ∞ 2 (fun x => (Real.sqrt (h x).det)⁻¹)) (i j : Axis) :
    SpatialLpJets 2 2 (fun x => pressure γ (h x) (P x) (w x) (fun k => a k x) i j) := by
  have hH (a b : Axis) := (H.metric a b).lower (t := 2) (by decide)
  have hP (a b : Axis) := (H.momentum a b).lower (t := 2) (by decide)
  have hT₂ := dotJets hH hP
  have hTBound := dotJets hH H.momentumBound
  have hSq : SpatialLpJets 2 2 (fun x => square (h x) (P x)) := by
    simp only [square, pow_two]
    exact (dotJets H.momentumBound (matrixProdRight (matrixProdLeft hH hP) hH)).sub
      ((hTBound.mulLeft hT₂).divConst 2)
  have hK := ((matrixProdLeft (matrixProdLeft H.momentumBound hH) hP i j).scale 2).sub
    (hTBound.mulLeft (hP i j))
  have hGr : SpatialLpJets 2 2 (fun x => gradPair (h x)⁻¹ (fun k => a k x)) := by
    unfold gradPair
    exact SpatialLpJets.sum _ fun k _ => SpatialLpJets.sum _ fun l _ =>
      ((hB k l).mulLeft (H.scalarGradientBound k)).mulLeft (H.scalarGradient l)
  have hW : SpatialLpJets 2 2 (fun x => (w x / Real.sqrt (h x).det)^2) := by
    simp only [div_eq_mul_inv, pow_two]
    exact ((H.scalarMomentumBound.mulRight hvInv).mulLeft (H.scalarMomentum.mulRight hvInv))
  have hDy (i j : Axis) : SpatialLpJets 2 2 (fun x => dyad (fun k => a k x) (fun k => a k x) i j) :=
    (H.scalarGradientBound i).mulLeft (H.scalarGradient j)
  simp only [pressure, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv γ]
  exact ((hvInv.scale γ).mulLeft (hK.sub ((hSq.divConst 2).mulRight (hB i j)))).add
    (hv.mulLeft ((((hGr.sub hW).divConst 4).mulRight (hB i j)).sub
      ((raisedJets hB hDy i j).scale (1 / 2))))

/-- On Euclidean volume, the full local metric velocity has ordered L²
jets through degree three and the momentum velocity through degree two. -/
theorem hamiltonianRateJets (c : Constants) (z : Fields) (p : Potentials) (N : Function3) (V : Vector3)
    (H : HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) N V z.pi (partialD z.phi)) :
    (∀ i j : Axis, SpatialLpJets 2 3 (fun x => (generator c z p N V x).metric i j)) ∧
    (∀ i j : Axis, SpatialLpJets 2 2 (fun x => (generator c z p N V x).momentum i j)) := by
  let h := z.metric c p
  let P := z.momentum c p
  obtain ⟨ε, hε, hlo⟩ := H.determinant
  obtain ⟨hB, hv, hvInv⟩ := metricCoefficientJets H.metric hε hlo
  constructor
  · intro i j
    have hT := dotJets H.metric H.momentum
    have hNormal := ((matrixProdRight (matrixProdLeft H.metric H.momentum) H.metric i j).sub
      ((hT.divConst 2).mulRight (H.metric i j)))
    have hLie : SpatialLpJets 2 3 (lieMetric h V i j) := by
      unfold lieMetric
      exact SpatialLpJets.sum _ fun k _ => (((H.shift k).mulLeft (H.metricGradient k i j)).add
        ((H.metric k j).mulLeft (H.shiftGradient k i))).add
          ((H.metric i k).mulLeft (H.shiftGradient k j))
    simp only [generator, speed, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, metricLie, Matrix.of_apply, div_eq_mul_inv (2 * c.gamma)]
    exact (H.lapse.mulLeft ((hvInv.scale (2 * c.gamma)).mulLeft hNormal)).add hLie
  · intro i j
    have hB₂ (a b : Axis) := (hB a b).lower (t := 2) (by decide)
    have hΓ := connectionJets hB H.metricGradient
    have hΓb := connectionJets hB₂ (fun k i j => (H.metric i j).diff k)
    have hLoad := curvatureJets hB₂ hΓ hΓb H.lapse H.lapseSecond i j
    have hPr := pressureJets c.gamma H hB₂ (hv.lower (by decide)) (hvInv.lower (by decide)) i j
    have hLie : SpatialLpJets 2 2 (fun x => momentumLie P V x i j) := by
      simp only [momentumLie, Matrix.of_apply]
      exact SpatialLpJets.sum _ fun k _ => ((((H.shift k).lower (by decide)).mulLeft
        ((H.momentum i j).diff k)).add (((H.shift k).diff k).mulLeft
        ((H.momentum i j).lower (by decide)))).sub
          (((H.momentum k j).lower (by decide)).mulRight ((H.shift i).diff k)) |>.sub
          (((H.momentum i k).lower (by decide)).mulRight ((H.shift j).diff k))
    simp only [generator, Hamiltonian.stress, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact hLie.sub (((hv.lower (by decide)).divConst c.gamma |>.mulLeft hLoad).add
      ((H.lapse.lower (by decide)).mulLeft hPr))

end QG.Scalar.Geometry
