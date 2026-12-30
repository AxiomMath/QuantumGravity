import QG.Scalar.Geometry.Dirichlet.ScalarPosition
import QG.Scalar.Geometry.Dirichlet.ScalarCurrent
import QG.Canonical.EnergyDifferences

/-! Variation of the actual zero-source action in a compact scalar
configuration direction at fixed auxiliary fields. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2600000

private def scalarForm (A : Mat3) (g b : Axis → ℝ) : ℝ :=
  ∑ i, b i * ∑ j, A i j * g j

private theorem scalarForm_ray (A : Mat3) (hA : A.IsSymm) (g b : Axis → ℝ) (t : ℝ) :
    scalarForm A (fun i => g i + t * b i) (fun i => g i + t * b i) / 2 =
      scalarForm A g g / 2 + t * scalarForm A g b + t ^ 2 * (scalarForm A b b / 2) := by
  have he (i j : Axis) :
      (g i + t * b i) * (A i j * (g j + t * b j)) =
        g i * (A i j * g j) + t * (b i * (A i j * g j)) +
          t * (g i * (A i j * b j)) + t ^ 2 * (b i * (A i j * b j)) := by ring
  have hswap : (∑ i, ∑ j, g i * (A i j * b j)) = ∑ i, ∑ j, b i * (A i j * g j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply i j]
    ring
  simp only [scalarForm]
  simp_rw [Finset.mul_sum, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmixed : (∑ i, g i * ∑ j, A i j * b j) = ∑ i, b i * ∑ j, A i j * g j := by
    simpa only [Finset.mul_sum] using hswap
  rw [hmixed]
  ring

private theorem scalarGradientEnergy_eq (h : Metric3) (x : Space3) (g : Axis → ℝ) :
    Real.sqrt (h x).det / 2 * (∑ i, ∑ j, (h x)⁻¹ i j * g i * g j) =
      scalarForm (densInv h x) g g / 2 := by
  rw [div_mul_eq_mul_div]
  congr 1
  simp only [scalarForm, densInv, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem scalarConfigurationRay_partialD (z : Fields) {q : Function3}
    (hz : ContDiff ℝ 1 z.phi) (hq : ContDiff ℝ 1 q) (t : ℝ) (i : Axis) (x : Space3) :
    partialD (scalarConfigurationRay z q t).phi i x =
      partialD z.phi i x + t * partialD q i x := by
  simp only [scalarConfigurationRay, partialD]
  rw [fderiv_fun_add (hz.differentiable one_ne_zero x) ((hq.differentiable one_ne_zero x).const_mul t),
    _root_.add_apply, fderiv_const_mul (hq.differentiable one_ne_zero x), smul_apply, smul_eq_mul]

/-- The compact scalar configuration derivative of the actual canonical
action pairs with minus the scalar momentum component of the Hamiltonian
generator. -/
theorem scalar_configuration_deriv {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) (q : Test)
    (hq : HasCompactSupport ⇑q) :
    HasDerivAt (fun t : ℝ => Energy.action c (y + t • energyData c ((0, q), (0, 0))) 0 a)
      (-(∫ x, (QG.Geometry.Hamiltonian.generator c (Energy.data y) (Energy.potentials a)
        (1 + a.2.1) a.2.2 x).pi * q x)) 0 := by
  let z := Energy.data y
  let p := Energy.potentials a
  let u (t : ℝ) := y + t • energyData c ((0, q), (0, 0))
  let h := z.metric c p
  let g (i : Axis) := partialD z.phi i
  let b (i : Axis) := partialD q i
  let bulkLinear (x : Space3) := scalarForm (densInv h x) (fun i => g i x) (fun i => b i x)
  let bulkQuadratic (x : Space3) := scalarForm (densInv h x) (fun i => b i x) (fun i => b i x) / 2
  let shiftLinear (i : Axis) (x : Space3) := a.2.2 i x * z.pi x * b i x
  let linear (x : Space3) := bulkLinear x + a.2.1 x * bulkLinear x + ∑ i, shiftLinear i x
  let quadratic (x : Space3) := bulkQuadratic x + a.2.1 x * bulkQuadratic x
  have hdata (t : ℝ) : Energy.data (u t) = scalarConfigurationRay z q t :=
    scalarConfigurationRay_data (hs 2) q t
  have hr := Energy.regularPoint_of_stationary ha hs
  have hA := densInv_smooth hr.metric fun x => (hr.positive x).det_pos
  have hAsym (x : Space3) : (densInv h x).IsSymm :=
    ((Matrix.isHermitian_iff_isSymm.mp (hr.positive x).1).inv).smul _
  have hφ : ContDiff ℝ 2 z.phi := Energy.position_smooth hs sc
  have hπ : Continuous z.pi := (Energy.velocity_smooth hs sc).continuous
  have hq₁ : ContDiff ℝ 1 (q : Function3) := q.smooth 1
  have hgc (i : Axis) : Continuous (g i) := partialD_continuous (hφ.of_le (by norm_num)) i
  have hbc (i : Axis) : Continuous (b i) := partialD_continuous hq₁ i
  have hInt (i : Axis) {f : Function3} (hf : Continuous f) :
      Integrable (fun x => b i x * f x) :=
    ((hbc i).mul hf).integrable_of_hasCompactSupport (hq.fderiv_apply ℝ (axis i)).mul_right
  have hFormInt {f : Axis → Function3} (hf : ∀ i, Continuous (f i))
      {w : Function3} (hw : Continuous w) :
      Integrable (fun x => w x * scalarForm (densInv h x) (fun i => f i x) (fun i => b i x)) := by
    simp only [scalarForm, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => ?_
    have hcont : Continuous (fun x => ∑ j, densInv h x i j * f j x) :=
      continuous_finsetSum _ fun j _ => (hA i j).continuous.mul (hf j)
    exact (hInt i (hw.mul hcont)).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.mul_apply, ← Finset.mul_sum]
      exact mul_left_comm _ _ _)
  have hB : Integrable bulkLinear := by
    simpa only [bulkLinear, Pi.one_apply, one_mul] using hFormInt hgc
      (w := (1 : Function3)) continuous_const
  have hQ : Integrable bulkQuadratic := by
    have hi := (hFormInt hbc (w := (1 : Function3)) continuous_const).div_const 2
    simpa only [bulkQuadratic, Pi.one_apply, one_mul] using hi
  have hLB : Integrable (fun x => a.2.1 x * bulkLinear x) := hFormInt hgc hr.n.continuous
  have hLQ : Integrable (fun x => a.2.1 x * bulkQuadratic x) := by
    simpa only [bulkQuadratic, mul_div_assoc] using (hFormInt hbc hr.n.continuous).div_const 2
  have hS (i : Axis) : Integrable (shiftLinear i) :=
    (hInt i ((hr.v i).continuous.mul hπ)).congr (Filter.Eventually.of_forall fun x => by
      simp only [shiftLinear, Pi.mul_apply, mul_comm (b i x)])
  have hlin : Integrable linear := (hB.add hLB).add (integrable_finsetSum _ fun i _ => hS i)
  have hquad : Integrable quadratic := hQ.add hLQ

  have hmetric (t : ℝ) : (scalarConfigurationRay z q t).metric c p = z.metric c p := rfl
  have hmom (t : ℝ) : (scalarConfigurationRay z q t).momentum c p = z.momentum c p := rfl
  have hpi (t : ℝ) : (scalarConfigurationRay z q t).pi = z.pi := rfl
  have hgrad (t : ℝ) (i : Axis) (x : Space3) :
      partialD (scalarConfigurationRay z q t).phi i x = g i x + t * b i x :=
    scalarConfigurationRay_partialD z (hφ.of_le (by norm_num)) hq₁ t i x
  have hbulk (t : ℝ) (x : Space3) :
      Energy.bulk c (scalarConfigurationRay z q t) p x =
        Energy.bulk c z p x + t * bulkLinear x + t ^ 2 * bulkQuadratic x := by
    simp only [Energy.bulk, Fields.kinetic, hmetric, hmom, hpi, hgrad]
    simp only [scalarGradientEnergy_eq]
    rw [scalarForm_ray _ (hAsym x)]
    dsimp only [bulkLinear, bulkQuadratic, g, h]
    ring
  have hlapse (t : ℝ) (x : Space3) :
      Energy.lapse c (scalarConfigurationRay z q t) p a.2.1 x =
        Energy.lapse c z p a.2.1 x + t * (a.2.1 x * bulkLinear x) +
          t ^ 2 * (a.2.1 x * bulkQuadratic x) := by
    simp only [Energy.lapse, hbulk, hmetric]
    ring
  have hshift (t : ℝ) (i : Axis) (x : Space3) :
      Energy.shift c (scalarConfigurationRay z q t) p i (a.2.2 i) x =
        Energy.shift c z p i (a.2.2 i) x + t * shiftLinear i x := by
    simp only [Energy.shift, hmetric, hmom, hpi, hgrad, shiftLinear, g]
    ring
  have hsource (v : Amp) : Energy.source c v 0 a = 0 :=
    funext fun x => Energy.source_off c v 0 a x rfl
  have hfinite (t : ℝ) : Energy.finite c (u t) 0 a := by
    simp only [Energy.finite, hdata, hsource, Energy.multipliers]
    change Integrable (Energy.bulk c (scalarConfigurationRay z q t) p) ∧
      Integrable (Energy.lapse c (scalarConfigurationRay z q t) p a.2.1) ∧
      (∀ i, Integrable (Energy.shift c (scalarConfigurationRay z q t) p i (a.2.2 i))) ∧
      Integrable (0 : Function3)
    refine ⟨?_, ?_, fun i => ?_, integrable_zero _ _ _⟩
    · rw [funext (hbulk t)]
      exact (ha.defined.1.add (hB.const_mul t)).add (hQ.const_mul (t ^ 2))
    · rw [funext (hlapse t)]
      exact (ha.defined.2.1.add (hLB.const_mul t)).add (hLQ.const_mul (t ^ 2))
    · rw [funext (hshift t i)]
      exact (ha.defined.2.2.1 i).add ((hS i).const_mul t)
  have hdensity (t : ℝ) : Energy.density c (u t) 0 a =
      fun x => Energy.density c y 0 a x + t * linear x + t ^ 2 * quadratic x := by
    funext x
    simp only [Energy.density, hdata, hsource, Pi.zero_apply, add_zero]
    let zt := scalarConfigurationRay z q t
    change (Energy.bulk c zt p x + Energy.lapse c zt p a.2.1 x +
      ∑ i, Energy.shift c zt p i (a.2.2 i) x) =
        (Energy.bulk c z p x + Energy.lapse c z p a.2.1 x +
          ∑ i, Energy.shift c z p i (a.2.2 i) x) + t * linear x + t ^ 2 * quadratic x
    dsimp only [zt]
    simp only [hbulk, hlapse, hshift, Finset.sum_add_distrib, ← Finset.mul_sum, linear, quadratic]
    ring
  have hbase := Energy.integral_density ha.defined
  have haction (t : ℝ) : Energy.action c (u t) 0 a =
      Energy.action c y 0 a + t * (∫ x, linear x) + t ^ 2 * (∫ x, quadratic x) := by
    have hlinT : Integrable (fun x => t * linear x) := hlin.const_mul t
    have hquadT : Integrable (fun x => t ^ 2 * quadratic x) := hquad.const_mul (t ^ 2)
    have hfirst : Integrable (fun x => Energy.density c y 0 a x + t * linear x) :=
      hbase.1.add hlinT
    rw [← (Energy.integral_density (hfinite t)).2, hdensity]
    change (∫ x, Energy.density c y 0 a x + t * linear x + t ^ 2 * quadratic x) = _
    rw [integral_add hfirst hquadT, integral_add hbase.1 hlinT,
      integral_const_mul, integral_const_mul, hbase.2]

  let V := scalarFlow h z (1 + a.2.1) a.2.2
  have hcurrent : Current V := scalar_flow_current hs ha
  have hlinear (x : Space3) : linear x = ∑ i, b i x * V i x := by
    calc
      _ = ∑ i, (b i x * (∑ j, densInv h x i j * g j x) +
          a.2.1 x * (b i x * ∑ j, densInv h x i j * g j x) + shiftLinear i x) := by
        simp only [linear, bulkLinear, scalarForm, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun i _ => by
        simp only [V, scalarFlow, Pi.add_apply, Pi.one_apply, shiftLinear, g]
        ring
  have hpair : (∫ x, linear x) =
      -(∫ x, (Hamiltonian.generator c z p (1 + a.2.1) a.2.2 x).pi * q x) := by
    have hibp := (divergence_ibp hcurrent hq₁ hq).2
    have heq : (∫ x, (Hamiltonian.generator c z p (1 + a.2.1) a.2.2 x).pi * q x) =
        ∫ x, q x * divergence V x := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact mul_comm _ _
    rw [heq, hibp, neg_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hlinear)
  have h₁ := (hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, linear x)
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (∫ x, quadratic x)
  have hpoly := (h₁.const_add (Energy.action c y 0 a)).add h₂
  change HasDerivAt (fun t => Energy.action c y 0 a + t * (∫ x, linear x) +
    t ^ 2 * (∫ x, quadratic x)) _ _ at hpoly
  change HasDerivAt (fun t : ℝ => Energy.action c (u t) 0 a)
    (-(∫ x, (Hamiltonian.generator c z p (1 + a.2.1) a.2.2 x).pi * q x)) 0
  rw [funext haction, ← hpair]
  simpa only [one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero]
    using hpoly

end QG.Scalar.Geometry.Dirichlet
