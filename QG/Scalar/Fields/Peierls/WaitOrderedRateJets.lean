import QG.Scalar.Geometry.Dirichlet.HamiltonianRateJets

/-! Ordered Sobolev jets of each local canonical rate. -/

noncomputable section

open Matrix
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open private matrixProdLeft matrixProdRight dotJets raisedJets connectionJets
  from QG.Scalar.Geometry.Dirichlet.HamiltonianRateJets

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

/-- Coefficient bounds at the neighboring orders used by the ADM rate formulas. -/
structure OrderedRateJetBounds (n : ℕ) (h P : Metric3) (N : Function3) (V : Vector3)
    (w : Function3) (a : Vector3) : Prop where
  metric (i j : Axis) : SpatialLpJets ∞ (n + 1) (fun x => h x i j)
  metricGradient (k i j : Axis) : SpatialLpJets 2 (n + 1) (entryD h k i j)
  determinant : ∃ ε > 0, ∀ x, ε ≤ (h x).det
  lapse : SpatialLpJets ∞ (n + 1) N
  lapseSecond (i j : Axis) : SpatialLpJets 2 n (partialD (partialD N j) i)
  shift (i : Axis) : SpatialLpJets ∞ (n + 1) (V i)
  shiftGradient (i j : Axis) : SpatialLpJets 2 (n + 1) (partialD (V i) j)
  momentum (i j : Axis) : SpatialLpJets 2 (n + 1) (fun x => P x i j)
  momentumBound (i j : Axis) : SpatialLpJets ∞ n (fun x => P x i j)
  scalarMomentum : SpatialLpJets 2 (n + 1) w
  scalarMomentumBound : SpatialLpJets ∞ n w
  scalarGradient (i : Axis) : SpatialLpJets 2 (n + 1) (a i)
  scalarGradientBound (i : Axis) : SpatialLpJets ∞ n (a i)

private theorem orderedRicciJets {h : Metric3} {n : ℕ}
    (hΓ : ∀ a i j : Axis, SpatialLpJets 2 (n + 1) (fun x => gamma3 h x a i j))
    (hΓb : ∀ a i j : Axis, SpatialLpJets ∞ n (fun x => gamma3 h x a i j)) (i j : Axis) :
    SpatialLpJets 2 n (fun x => ricci3 h x i j) := by
  unfold ricci3
  exact SpatialLpJets.sum _ fun k _ => (((hΓ k i j).diff k).sub ((hΓ k i k).diff j)).add
    (SpatialLpJets.sum _ fun l _ =>
      ((hΓb k k l).mulLeft ((hΓ l i j).lower (Nat.le_succ n))).sub
        ((hΓb k j l).mulLeft ((hΓ l i k).lower (Nat.le_succ n))))

private theorem orderedCurvatureJets {h : Metric3} {N : Function3} {n : ℕ}
    (hB : ∀ i j : Axis, SpatialLpJets ∞ n (fun x => (h x)⁻¹ i j))
    (hΓ : ∀ a i j : Axis, SpatialLpJets 2 (n + 1) (fun x => gamma3 h x a i j))
    (hΓb : ∀ a i j : Axis, SpatialLpJets ∞ n (fun x => gamma3 h x a i j))
    (hN : SpatialLpJets ∞ (n + 1) N)
    (hN₂ : ∀ i j : Axis, SpatialLpJets 2 n (partialD (partialD N j) i)) (i j : Axis) :
    SpatialLpJets 2 n (fun x => CurvatureChange.load h N x i j) := by
  let B : Metric3 := fun x => (h x)⁻¹
  let R : Metric3 := fun x => Matrix.of (ricci3 h x)
  let H : Metric3 := CurvatureChange.hessian h N
  have hR (a b : Axis) : SpatialLpJets 2 n (fun x => R x a b) := orderedRicciJets hΓ hΓb a b
  have hScalar : SpatialLpJets 2 n (fun x => scalar3 h x) := dotJets hB hR
  have hH (a b : Axis) : SpatialLpJets 2 n (fun x => H x a b) := by
    exact (hN₂ a b).sub (SpatialLpJets.sum _ fun k _ =>
      ((hΓ k a b).lower (Nat.le_succ n)).mulRight (hN.diff k))
  simp only [CurvatureChange.load, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((hN.lower (Nat.le_succ n)).mulLeft ((raisedJets hB hR i j).sub
    ((hScalar.divConst 2).mulRight (hB i j)))).add
      (((dotJets hB hH).mulRight (hB i j)).sub (raisedJets hB hH i j))

private theorem orderedPressureJets {h P : Metric3} {w : Function3} {a : Vector3} {n : ℕ}
    (γ : ℝ) {N : Function3} {V : Vector3} (H : OrderedRateJetBounds n h P N V w a)
    (hB : ∀ i j : Axis, SpatialLpJets ∞ n (fun x => (h x)⁻¹ i j))
    (hv : SpatialLpJets ∞ n (fun x => Real.sqrt (h x).det))
    (hvInv : SpatialLpJets ∞ n (fun x => (Real.sqrt (h x).det)⁻¹)) (i j : Axis) :
    SpatialLpJets 2 n (fun x => pressure γ (h x) (P x) (w x) (fun k => a k x) i j) := by
  have hH (a b : Axis) := (H.metric a b).lower (t := n) (Nat.le_succ n)
  have hP (a b : Axis) := (H.momentum a b).lower (t := n) (Nat.le_succ n)
  have hT₂ := dotJets hH hP
  have hTBound := dotJets hH H.momentumBound
  have hSq : SpatialLpJets 2 n (fun x => square (h x) (P x)) := by
    simp only [square, pow_two]
    exact (dotJets H.momentumBound (matrixProdRight (matrixProdLeft hH hP) hH)).sub
      ((hTBound.mulLeft hT₂).divConst 2)
  have hK := ((matrixProdLeft (matrixProdLeft H.momentumBound hH) hP i j).scale 2).sub
    (hTBound.mulLeft (hP i j))
  have hGr : SpatialLpJets 2 n (fun x => gradPair (h x)⁻¹ (fun k => a k x)) := by
    unfold gradPair
    exact SpatialLpJets.sum _ fun k _ => SpatialLpJets.sum _ fun l _ =>
      ((hB k l).mulLeft (H.scalarGradientBound k)).mulLeft ((H.scalarGradient l).lower (Nat.le_succ n))
  have hW : SpatialLpJets 2 n (fun x => (w x / Real.sqrt (h x).det)^2) := by
    simp only [div_eq_mul_inv, pow_two]
    exact ((H.scalarMomentumBound.mulRight hvInv).mulLeft ((H.scalarMomentum.lower (Nat.le_succ n)).mulRight hvInv))
  have hDy (i j : Axis) : SpatialLpJets 2 n (fun x => dyad (fun k => a k x) (fun k => a k x) i j) :=
    (H.scalarGradientBound i).mulLeft ((H.scalarGradient j).lower (Nat.le_succ n))
  simp only [pressure, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv γ]
  exact ((hvInv.scale γ).mulLeft (hK.sub ((hSq.divConst 2).mulRight (hB i j)))).add
    (hv.mulLeft ((((hGr.sub hW).divConst 4).mulRight (hB i j)).sub
      ((raisedJets hB hDy i j).scale (1 / 2))))

/-- Ordered Euclidean L² jets of the full gauge generator, at arbitrary order. -/
theorem orderedHamiltonianRateJets {n : ℕ} (c : Constants) (z : Fields) (p : Potentials) (N : Function3) (V : Vector3)
    (H : OrderedRateJetBounds n (z.metric c p) (z.momentum c p) N V z.pi (partialD z.phi)) :
    (∀ i j : Axis, SpatialLpJets 2 (n + 1) (fun x => (generator c z p N V x).metric i j)) ∧
    (∀ i j : Axis, SpatialLpJets 2 n (fun x => (generator c z p N V x).momentum i j)) ∧
    SpatialLpJets 2 (n + 1) (fun x => (generator c z p N V x).phi) ∧
    SpatialLpJets 2 n (fun x => (generator c z p N V x).pi) := by
  let h := z.metric c p
  let P := z.momentum c p
  obtain ⟨ε, hε, hlo⟩ := H.determinant
  obtain ⟨hB, hv, hvInv⟩ := metricCoefficientJets H.metric hε hlo
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    have hT := dotJets H.metric H.momentum
    have hNormal := ((matrixProdRight (matrixProdLeft H.metric H.momentum) H.metric i j).sub
      ((hT.divConst 2).mulRight (H.metric i j)))
    have hLie : SpatialLpJets 2 (n + 1) (lieMetric h V i j) := by
      unfold lieMetric
      exact SpatialLpJets.sum _ fun k _ => (((H.shift k).mulLeft (H.metricGradient k i j)).add
        ((H.metric k j).mulLeft (H.shiftGradient k i))).add
          ((H.metric i k).mulLeft (H.shiftGradient k j))
    simp only [generator, speed, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, metricLie, Matrix.of_apply, div_eq_mul_inv (2 * c.gamma)]
    exact (H.lapse.mulLeft ((hvInv.scale (2 * c.gamma)).mulLeft hNormal)).add hLie
  · intro i j
    have hB₂ (a b : Axis) := (hB a b).lower (t := n) (Nat.le_succ n)
    have hΓ := connectionJets hB H.metricGradient
    have hΓb := connectionJets hB₂ (fun k i j => (H.metric i j).diff k)
    have hLoad := orderedCurvatureJets hB₂ hΓ hΓb H.lapse H.lapseSecond i j
    have hPr := orderedPressureJets c.gamma H hB₂ (hv.lower (Nat.le_succ n)) (hvInv.lower (Nat.le_succ n)) i j
    have hLie : SpatialLpJets 2 n (fun x => momentumLie P V x i j) := by
      simp only [momentumLie, Matrix.of_apply]
      exact SpatialLpJets.sum _ fun k _ => ((((H.shift k).lower (Nat.le_succ n)).mulLeft
        ((H.momentum i j).diff k)).add (((H.shift k).diff k).mulLeft
        ((H.momentum i j).lower (Nat.le_succ n)))).sub
          (((H.momentum k j).lower (Nat.le_succ n)).mulRight ((H.shift i).diff k)) |>.sub
          (((H.momentum i k).lower (Nat.le_succ n)).mulRight ((H.shift j).diff k))
    simp only [generator, Hamiltonian.stress, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact hLie.sub (((hv.lower (Nat.le_succ n)).divConst c.gamma |>.mulLeft hLoad).add
      ((H.lapse.lower (Nat.le_succ n)).mulLeft hPr))
  · simp only [generator, div_eq_mul_inv]
    exact (H.lapse.mulLeft (H.scalarMomentum.mulRight hvInv)).add
      (SpatialLpJets.sum _ fun j _ => (H.shift j).mulLeft (H.scalarGradient j))
  · have hFlow (i : Axis) : SpatialLpJets 2 (n + 1) (scalarFlow h z N V i) := by
      change SpatialLpJets 2 (n + 1) (fun x => N x *
        (∑ j, (Real.sqrt (h x).det * (h x)⁻¹ i j) * partialD z.phi j x) + V i x * z.pi x)
      exact (H.lapse.mulLeft (SpatialLpJets.sum _ fun j _ =>
        (hv.mulLeft (hB i j)).mulLeft (H.scalarGradient j))).add
        ((H.shift i).mulLeft H.scalarMomentum)
    simp only [generator, divergence]
    exact SpatialLpJets.sum _ fun j _ => (hFlow j).diff j

end QG.Scalar.Fields
