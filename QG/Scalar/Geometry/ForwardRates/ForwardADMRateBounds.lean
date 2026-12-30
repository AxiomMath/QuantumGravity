import QG.Scalar.Geometry.ForwardRates.ForwardRateCoefficients
import QG.Geometry.Constraints.LocalGenerator

/-! Uniform spatial estimates for the literal Hamiltonian generator. -/

noncomputable section
open Matrix MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- Uniform spatial input jets for the metric and momentum rows of the ADM
equations. The determinant floor is passed separately. -/
structure ForwardADMJetBounds (K : Set ℝ) (h P : ℝ → Metric3) (N : ℝ → Function3) (V : ℝ → Vector3)
    (w : ℝ → Function3) (a : ℝ → Vector3) : Prop where
  metric (i j : Axis) : UniformSpatialJets K .sup 1 (fun s x => h s x i j)
  metricGradient (k i j : Axis) : UniformSpatialJets K .l2 1 (fun s => entryD (h s) k i j)
  lapse : UniformSpatialJets K .sup 1 N
  lapseSecond (i j : Axis) : UniformSpatialJets K .l2 0 (fun s => partialD (partialD (N s) j) i)
  shift (i : Axis) : UniformSpatialJets K .sup 1 (fun s => V s i)
  shiftGradient (i j : Axis) : UniformSpatialJets K .l2 1 (fun s => partialD (V s i) j)
  momentum (i j : Axis) : UniformSpatialJets K .l2 1 (fun s x => P s x i j)
  momentumBound (i j : Axis) : UniformSpatialJets K .sup 0 (fun s x => P s x i j)
  scalarMomentum : UniformSpatialJets K .l2 0 w
  scalarMomentumBound : UniformSpatialJets K .sup 0 w
  scalarGradient (i : Axis) : UniformSpatialJets K .l2 0 (fun s => a s i)
  scalarGradientBound (i : Axis) : UniformSpatialJets K .sup 0 (fun s => a s i)

private theorem matrixProdLeft {K : Set ℝ} {p : JetNorm} {n : ℕ} {A B : ℝ → Metric3}
    (hA : ∀ i j : Axis, UniformSpatialJets K .sup n (fun s x => A s x i j))
    (hB : ∀ i j : Axis, UniformSpatialJets K p n (fun s x => B s x i j)) (i j : Axis) :
    UniformSpatialJets K p n (fun s x => (A s x * B s x) i j) := by
  simp only [Matrix.mul_apply]
  exact UniformSpatialJets.sum _ fun k _ => (hA i k).mulLeft (hB k j)

private theorem matrixProdRight {K : Set ℝ} {p : JetNorm} {n : ℕ} {A B : ℝ → Metric3}
    (hA : ∀ i j : Axis, UniformSpatialJets K p n (fun s x => A s x i j))
    (hB : ∀ i j : Axis, UniformSpatialJets K .sup n (fun s x => B s x i j)) (i j : Axis) :
    UniformSpatialJets K p n (fun s x => (A s x * B s x) i j) := by
  simp only [Matrix.mul_apply]
  exact UniformSpatialJets.sum _ fun k _ => (hA i k).mulRight (hB k j)

private theorem dotJets {K : Set ℝ} {p : JetNorm} {n : ℕ} {A B : ℝ → Metric3}
    (hA : ∀ i j : Axis, UniformSpatialJets K .sup n (fun s x => A s x i j))
    (hB : ∀ i j : Axis, UniformSpatialJets K p n (fun s x => B s x i j)) :
    UniformSpatialJets K p n (fun s x => dot3 (A s x) (B s x)) := by
  unfold dot3
  exact UniformSpatialJets.sum _ fun i _ => UniformSpatialJets.sum _ fun j _ => (hA i j).mulLeft (hB i j)

private theorem raisedJets {K : Set ℝ} {p : JetNorm} {n : ℕ} {B S : ℝ → Metric3}
    (hB : ∀ i j : Axis, UniformSpatialJets K .sup n (fun s x => B s x i j))
    (hS : ∀ i j : Axis, UniformSpatialJets K p n (fun s x => S s x i j)) (i j : Axis) :
    UniformSpatialJets K p n (fun s x => raised (B s x) (S s x) i j) := by
  simp only [raised, Matrix.of_apply]
  exact UniformSpatialJets.sum _ fun k _ => UniformSpatialJets.sum _ fun l _ =>
    ((hB i k).mulLeft (hB j l)).mulLeft (hS k l)

private theorem connectionJets {K : Set ℝ} {p : JetNorm} {n : ℕ} {h : ℝ → Metric3}
    (hB : ∀ i j : Axis, UniformSpatialJets K .sup n (fun s x => (h s x)⁻¹ i j))
    (hD : ∀ k i j : Axis, UniformSpatialJets K p n (fun s => entryD (h s) k i j)) (a i j : Axis) :
    UniformSpatialJets K p n (fun s x => gamma3 (h s) x a i j) := by
  unfold gamma3
  apply UniformSpatialJets.divConst
  exact UniformSpatialJets.sum _ fun b _ => (hB a b).mulLeft
    (((hD i b j).add (hD j b i)).sub (hD b i j))

private theorem ricciJets {K : Set ℝ} {h : ℝ → Metric3}
    (hΓ : ∀ a i j : Axis, UniformSpatialJets K .l2 1 (fun s x => gamma3 (h s) x a i j))
    (hΓb : ∀ a i j : Axis, UniformSpatialJets K .sup 0 (fun s x => gamma3 (h s) x a i j)) (i j : Axis) :
    UniformSpatialJets K .l2 0 (fun s x => ricci3 (h s) x i j) := by
  unfold ricci3
  exact UniformSpatialJets.sum _ fun k _ => (((hΓ k i j).diff k).sub ((hΓ k i k).diff j)).add
    (UniformSpatialJets.sum _ fun l _ =>
      ((hΓb k k l).mulLeft ((hΓ l i j).lower (by decide))).sub
        ((hΓb k j l).mulLeft ((hΓ l i k).lower (by decide))))

private theorem curvatureJets {K : Set ℝ} {h : ℝ → Metric3} {N : ℝ → Function3}
    (hB : ∀ i j : Axis, UniformSpatialJets K .sup 0 (fun s x => (h s x)⁻¹ i j))
    (hΓ : ∀ a i j : Axis, UniformSpatialJets K .l2 1 (fun s x => gamma3 (h s) x a i j))
    (hΓb : ∀ a i j : Axis, UniformSpatialJets K .sup 0 (fun s x => gamma3 (h s) x a i j))
    (hN : UniformSpatialJets K .sup 1 N)
    (hN₂ : ∀ i j : Axis, UniformSpatialJets K .l2 0 (fun s => partialD (partialD (N s) j) i)) (i j : Axis) :
    UniformSpatialJets K .l2 0 (fun s x => CurvatureChange.load (h s) (N s) x i j) := by
  let R : ℝ → Metric3 := fun s x => Matrix.of (ricci3 (h s) x)
  let H (s : ℝ) : Metric3 := CurvatureChange.hessian (h s) (N s)
  have hR (a b : Axis) : UniformSpatialJets K .l2 0 (fun s x => R s x a b) := ricciJets hΓ hΓb a b
  have hScalar : UniformSpatialJets K .l2 0 (fun s x => scalar3 (h s) x) := dotJets hB hR
  have hH (a b : Axis) : UniformSpatialJets K .l2 0 (fun s x => H s x a b) := by
    exact (hN₂ a b).sub (UniformSpatialJets.sum _ fun k _ =>
      ((hΓ k a b).lower (by decide)).mulRight (hN.diff k))
  simp only [CurvatureChange.load, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((hN.lower (by decide)).mulLeft ((raisedJets hB hR i j).sub
    ((hScalar.divConst 2).mulRight (hB i j)))).add
      (((dotJets hB hH).mulRight (hB i j)).sub (raisedJets hB hH i j))

private theorem pressureJets {K : Set ℝ} {h P : ℝ → Metric3} {w : ℝ → Function3} {a : ℝ → Vector3}
    (γ : ℝ) {N : ℝ → Function3} {V : ℝ → Vector3} (H : ForwardADMJetBounds K h P N V w a)
    (hB : ∀ i j : Axis, UniformSpatialJets K .sup 0 (fun s x => (h s x)⁻¹ i j))
    (hv : UniformSpatialJets K .sup 0 (fun s x => Real.sqrt (h s x).det))
    (hvInv : UniformSpatialJets K .sup 0 (fun s x => (Real.sqrt (h s x).det)⁻¹)) (i j : Axis) :
    UniformSpatialJets K .l2 0 (fun s x => pressure γ (h s x) (P s x) (w s x) (fun k => a s k x) i j) := by
  have hH (a b : Axis) := (H.metric a b).lower (m := 0) (by decide)
  have hP (a b : Axis) := (H.momentum a b).lower (m := 0) (by decide)
  have hT₂ := dotJets hH hP
  have hTBound := dotJets hH H.momentumBound
  have hSq : UniformSpatialJets K .l2 0 (fun s x => square (h s x) (P s x)) := by
    simp only [square, pow_two]
    exact (dotJets H.momentumBound (matrixProdRight (matrixProdLeft hH hP) hH)).sub
      ((hTBound.mulLeft hT₂).divConst 2)
  have hK := ((matrixProdLeft (matrixProdLeft H.momentumBound hH) hP i j).scale 2).sub
    (hTBound.mulLeft (hP i j))
  have hGr : UniformSpatialJets K .l2 0 (fun s x => gradPair (h s x)⁻¹ (fun k => a s k x)) := by
    unfold gradPair
    exact UniformSpatialJets.sum _ fun k _ => UniformSpatialJets.sum _ fun l _ =>
      ((hB k l).mulLeft (H.scalarGradientBound k)).mulLeft (H.scalarGradient l)
  have hW : UniformSpatialJets K .l2 0 (fun s x => (w s x / Real.sqrt (h s x).det)^2) := by
    simp only [div_eq_mul_inv, pow_two]
    exact ((H.scalarMomentumBound.mulRight hvInv).mulLeft (H.scalarMomentum.mulRight hvInv))
  have hDy (i j : Axis) : UniformSpatialJets K .l2 0 (fun s x => dyad (fun k => a s k x) (fun k => a s k x) i j) :=
    (H.scalarGradientBound i).mulLeft (H.scalarGradient j)
  simp only [pressure, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv γ]
  exact ((hvInv.scale γ).mulLeft (hK.sub ((hSq.divConst 2).mulRight (hB i j)))).add
    (hv.mulLeft ((((hGr.sub hW).divConst 4).mulRight (hB i j)).sub
      ((raisedJets hB hDy i j).scale (1 / 2))))

/-- On spatial Lebesgue measure, the ADM metric rate has uniform L²
jets through degree one and the momentum rate has a uniform L² bound. -/
theorem forwardADMRateJets {K : Set ℝ} (c : Constants) (z : ℝ → Fields) (p : ℝ → Potentials)
    (N : ℝ → Function3) (V : ℝ → Vector3)
    (H : ForwardADMJetBounds K (fun s => (z s).metric c (p s)) (fun s => (z s).momentum c (p s))
      N V (fun s => (z s).pi) (fun s => partialD (z s).phi))
    {e : ℝ} (he : 0 < e) (hlo : ∀ s ∈ K, ∀ x, e ≤ ((z s).metric c (p s) x).det) :
    (∀ i j : Axis, UniformSpatialJets K .l2 1 (fun s x => (generator c (z s) (p s) (N s) (V s) x).metric i j)) ∧
    (∀ i j : Axis, UniformSpatialJets K .l2 0 (fun s x => (generator c (z s) (p s) (N s) (V s) x).momentum i j)) := by
  let h (s : ℝ) := (z s).metric c (p s)
  let P (s : ℝ) := (z s).momentum c (p s)
  obtain ⟨hB, hv, hvInv⟩ := uniform_metric_coefficients H.metric he hlo
  constructor
  · intro i j
    have hT := dotJets H.metric H.momentum
    have hNormal := ((matrixProdRight (matrixProdLeft H.metric H.momentum) H.metric i j).sub
      ((hT.divConst 2).mulRight (H.metric i j)))
    have hLie : UniformSpatialJets K .l2 1 (fun s => lieMetric (h s) (V s) i j) := by
      unfold lieMetric
      exact UniformSpatialJets.sum _ fun k _ => (((H.shift k).mulLeft (H.metricGradient k i j)).add
        ((H.metric k j).mulLeft (H.shiftGradient k i))).add
          ((H.metric i k).mulLeft (H.shiftGradient k j))
    simp only [generator, speed, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, metricLie, Matrix.of_apply, div_eq_mul_inv (2 * c.gamma)]
    exact (H.lapse.mulLeft ((hvInv.scale (2 * c.gamma)).mulLeft hNormal)).add hLie
  · intro i j
    have hB₂ (a b : Axis) := (hB a b).lower (m := 0) (by decide)
    have hΓ := connectionJets hB H.metricGradient
    have hΓb := connectionJets hB₂ (fun k i j => (H.metric i j).diff k)
    have hLoad := curvatureJets hB₂ hΓ hΓb H.lapse H.lapseSecond i j
    have hPr := pressureJets c.gamma H hB₂ (hv.lower (by decide)) (hvInv.lower (by decide)) i j
    have hLie : UniformSpatialJets K .l2 0 (fun s x => momentumLie (P s) (V s) x i j) := by
      simp only [momentumLie, Matrix.of_apply]
      exact UniformSpatialJets.sum _ fun k _ => ((((H.shift k).lower (by decide)).mulLeft
        ((H.momentum i j).diff k)).add (((H.shift k).diff k).mulLeft
        ((H.momentum i j).lower (by decide)))).sub
          (((H.momentum k j).lower (by decide)).mulRight ((H.shift i).diff k)) |>.sub
          (((H.momentum i k).lower (by decide)).mulRight ((H.shift j).diff k))
    simp only [generator, Hamiltonian.stress, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact hLie.sub (((hv.lower (by decide)).divConst c.gamma |>.mulLeft hLoad).add
      ((H.lapse.lower (by decide)).mulLeft hPr))

/-- Bounds for the scalar configuration and density rates from the same
generator. The undifferentiated scalar configuration never enters a norm. -/
theorem forwardADMScalarRateJets {K : Set ℝ} (c : Constants) (z : ℝ → Fields) (p : ℝ → Potentials)
    (N : ℝ → Function3) (V : ℝ → Vector3)
    (hH : ∀ i j : Axis, UniformSpatialJets K .sup 1 (fun s x => (z s).metric c (p s) x i j))
    (hN : UniformSpatialJets K .sup 1 N)
    (hV : ∀ i, UniformSpatialJets K .sup 1 (fun s => V s i))
    (hP : UniformSpatialJets K .l2 1 (fun s => (z s).pi))
    (hQ : ∀ i, UniformSpatialJets K .l2 1 (fun s => partialD (z s).phi i))
    {e : ℝ} (he : 0 < e) (hlo : ∀ s ∈ K, ∀ x, e ≤ ((z s).metric c (p s) x).det) :
    UniformSpatialJets K .l2 1 (fun s x => (generator c (z s) (p s) (N s) (V s) x).phi) ∧
    UniformSpatialJets K .l2 0 (fun s x => (generator c (z s) (p s) (N s) (V s) x).pi) := by
  obtain ⟨hB,hVol,hInv⟩ := uniform_metric_coefficients hH he hlo
  constructor
  · simp only [generator, div_eq_mul_inv]
    exact (hN.mulLeft (hP.mulRight hInv)).add (UniformSpatialJets.sum _ fun i _ => (hV i).mulLeft (hQ i))
  · have hFlux (i : Axis) : UniformSpatialJets K .l2 1
        (fun s => scalarFlow ((z s).metric c (p s)) (z s) (N s) (V s) i) := by
      change UniformSpatialJets K .l2 1 (fun s x => scalarFlow
        ((z s).metric c (p s)) (z s) (N s) (V s) i x)
      simp only [scalarFlow, densInv, Matrix.smul_apply, smul_eq_mul]
      exact (hN.mulLeft (UniformSpatialJets.sum _ fun j _ =>
        (hVol.mulLeft (hB i j)).mulLeft (hQ j))).add ((hV i).mulLeft hP)
    exact UniformSpatialJets.sum Finset.univ (fun i _ => (hFlux i).diff i)

end QG.Scalar.Geometry.Dirichlet
