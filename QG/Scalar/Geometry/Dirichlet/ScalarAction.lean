import QG.Scalar.Geometry.Dirichlet.ScalarRay
import QG.Canonical.EnergyDifferences
import QG.Geometry.Constraints.LocalGenerator

/-! First variation of the actual zero-source first-order action at fixed
auxiliary fields under a compact scalar momentum perturbation. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Geometry

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2400000

/-- The compact scalar momentum derivative of the canonical action is
the pairing with the scalar configuration component of the actual
Hamiltonian generator, with lapse and shift held fixed. -/
theorem scalar_momentum_deriv {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) (q : Test)
    (hq : HasCompactSupport ⇑q) :
    HasDerivAt (fun t : ℝ => Energy.action c (y + t • energyData c ((0, 0), (0, q))) 0 a)
      (∫ x, (QG.Geometry.Hamiltonian.generator c (Energy.data y) (Energy.potentials a)
        (1 + a.2.1) a.2.2 x).phi * q x) 0 := by
  let z := Energy.data y
  let p := Energy.potentials a
  let u (t : ℝ) := y + t • energyData c ((0, 0), (0, q))
  let d (x : Space3) := Real.sqrt (z.metric c p x).det
  let bulkLinear (x : Space3) := (z.pi x / d x) * q x
  let bulkQuadratic (x : Space3) := (2 * d x)⁻¹ * q x ^ 2
  let shiftLinear (i : Axis) (x : Space3) := (a.2.2 i x * partialD z.phi i x) * q x
  let linear (x : Space3) := bulkLinear x + a.2.1 x * bulkLinear x + ∑ i, shiftLinear i x
  let quadratic (x : Space3) := bulkQuadratic x + a.2.1 x * bulkQuadratic x
  have hdata (t : ℝ) : Energy.data (u t) = scalarMomentumRay z q t :=
    scalarMomentumRay_data (hs 2) q t
  have hr := Energy.regularPoint_of_stationary ha hs
  have hD (x : Space3) : 0 < d x := Real.sqrt_pos.mpr (hr.positive x).det_pos
  have hmat : Continuous (z.metric c p) :=
    continuous_pi fun i => continuous_pi fun j => (hr.metric i j).continuous
  have hdc : Continuous d := Real.continuous_sqrt.comp hmat.matrix_det
  have hbc : Continuous (fun x => z.pi x / d x) :=
    (Energy.velocity_smooth hs sc).continuous.div hdc (fun x => (hD x).ne')
  have hqc : Continuous (fun x => (2 * d x)⁻¹) :=
    (hdc.const_mul 2).inv₀ fun x => (mul_pos zero_lt_two (hD x)).ne'
  have hφ : ContDiff ℝ 1 z.phi := (Energy.position_smooth hs sc).of_le (by norm_num)
  have hsc (i : Axis) : Continuous (fun x => a.2.2 i x * partialD z.phi i x) :=
    (hr.v i).continuous.mul (partialD_continuous hφ i)
  have htest {g : Function3} (hg : Continuous g) : Integrable (fun x => g x * q x) :=
    (hg.mul q.continuous).integrable_of_hasCompactSupport hq.mul_left
  have htest₂ {g : Function3} (hg : Continuous g) : Integrable (fun x => g x * q x ^ 2) := by
    simpa only [Pi.mul_apply, pow_two, mul_assoc] using htest (hg.mul q.continuous)
  have hB : Integrable bulkLinear := htest hbc
  have hQ : Integrable bulkQuadratic := htest₂ hqc
  have hLB : Integrable (fun x => a.2.1 x * bulkLinear x) := by
    simpa only [Pi.mul_apply, bulkLinear, mul_assoc] using htest (hr.n.continuous.mul hbc)
  have hLQ : Integrable (fun x => a.2.1 x * bulkQuadratic x) := by
    simpa only [Pi.mul_apply, bulkQuadratic, mul_assoc] using htest₂ (hr.n.continuous.mul hqc)
  have hS (i : Axis) : Integrable (shiftLinear i) := htest (hsc i)
  have hlin : Integrable linear := (hB.add hLB).add (integrable_finsetSum _ fun i _ => hS i)
  have hquad : Integrable quadratic := hQ.add hLQ

  have hmetric (t : ℝ) : (scalarMomentumRay z q t).metric c p = z.metric c p := rfl
  have hmom (t : ℝ) : (scalarMomentumRay z q t).momentum c p = z.momentum c p := rfl
  have hphi (t : ℝ) : (scalarMomentumRay z q t).phi = z.phi := rfl
  have hbulk (t : ℝ) (x : Space3) :
      Energy.bulk c (scalarMomentumRay z q t) p x =
        Energy.bulk c z p x + t * bulkLinear x + t ^ 2 * bulkQuadratic x := by
    simp only [Energy.bulk, Fields.kinetic, hmetric, hmom, hphi]
    dsimp only [scalarMomentumRay, bulkLinear, bulkQuadratic, d]
    field_simp [(hD x).ne']
    ring
  have hlapse (t : ℝ) (x : Space3) :
      Energy.lapse c (scalarMomentumRay z q t) p a.2.1 x =
        Energy.lapse c z p a.2.1 x + t * (a.2.1 x * bulkLinear x) +
          t ^ 2 * (a.2.1 x * bulkQuadratic x) := by
    simp only [Energy.lapse, hbulk, hmetric]
    ring
  have hshift (t : ℝ) (i : Axis) (x : Space3) :
      Energy.shift c (scalarMomentumRay z q t) p i (a.2.2 i) x =
        Energy.shift c z p i (a.2.2 i) x + t * shiftLinear i x := by
    simp only [Energy.shift, hmetric, hmom, hphi, shiftLinear]
    dsimp only [scalarMomentumRay]
    ring
  have hsource (v : Amp) : Energy.source c v 0 a = 0 :=
    funext fun x => Energy.source_off c v 0 a x rfl
  have hfinite (t : ℝ) : Energy.finite c (u t) 0 a := by
    simp only [Energy.finite, hdata, hsource, Energy.multipliers]
    change Integrable (Energy.bulk c (scalarMomentumRay z q t) p) ∧
      Integrable (Energy.lapse c (scalarMomentumRay z q t) p a.2.1) ∧
      (∀ i, Integrable (Energy.shift c (scalarMomentumRay z q t) p i (a.2.2 i))) ∧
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
    let zt := scalarMomentumRay z q t
    change (Energy.bulk c zt p x + Energy.lapse c zt p a.2.1 x +
      ∑ i, Energy.shift c zt p i (a.2.2 i) x) =
        (Energy.bulk c z p x + Energy.lapse c z p a.2.1 x +
          ∑ i, Energy.shift c z p i (a.2.2 i) x) + t * linear x + t ^ 2 * quadratic x
    dsimp only [zt]
    simp only [hbulk, hlapse, hshift, Finset.sum_add_distrib, ← Finset.mul_sum, linear, quadratic]
    ring
  have hgenerator : (fun x => (Hamiltonian.generator c z p (1 + a.2.1) a.2.2 x).phi * q x) =
      linear := by
    funext x
    simp only [Hamiltonian.generator, Pi.add_apply, Pi.one_apply, linear,
      bulkLinear, shiftLinear, d, ← Finset.sum_mul]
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
    rw [integral_add hfirst hquadT, integral_add hbase.1 hlinT, integral_const_mul,
      integral_const_mul, hbase.2]
  have h₁ := (hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, linear x)
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (∫ x, quadratic x)
  have hpoly := (h₁.const_add (Energy.action c y 0 a)).add h₂
  change HasDerivAt (fun t => Energy.action c y 0 a + t * (∫ x, linear x) +
    t ^ 2 * (∫ x, quadratic x)) _ _ at hpoly
  change HasDerivAt (fun t : ℝ => Energy.action c (u t) 0 a)
    (∫ x, (Hamiltonian.generator c z p (1 + a.2.1) a.2.2 x).phi * q x) 0
  rw [funext haction, hgenerator]
  simpa only [one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero]
    using hpoly

end QG.Scalar.Geometry.Dirichlet
