import QG.Scalar.Fields.Slices.WaitSourceReciprocity
import QG.Scalar.Integration.Charts.ScalarCurrentADM

/-! Covariant contractions and the scalar canonical component of the
Einstein–scalar boundary current. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (scalarCurrent)
open private covariantMetricVariation_symm from QG.Scalar.Fields.Peierls.ScalarWaveVariation
open private scalarCurrent_eq densityInv from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private parameter_slice_derivative from QG.Scalar.Fields.Peierls.WaitParameterDerivative

private theorem trace_connectionVariation {g m : Metric4} {p : Four}
    (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hm : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (a : Index) :
    (∑ j, connectionVariation g m p j j a) =
      (∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p a i j) / 2 := by
  let D := covariantMetricVariation g m p
  have ht := connection_torsion_of_eventually_symm hg
  simp only [connectionVariation_eq_covariant hm.self_of_nhds ht, ← Finset.sum_div]
  change _ = (∑ i, ∑ j, (g p)⁻¹ i j * D a i j) / 2
  have he :
      (∑ i, ∑ j, (g p)⁻¹ i j * D i j a) = ∑ i, ∑ j, (g p)⁻¹ i j * D j i a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hg.self_of_nhds.inv.apply i j]
  have hs (i j k : Index) : D i j k = D i k j :=
    (covariantMetricVariation_symm hm g i).apply k j
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change ((∑ i, ∑ j, (g p)⁻¹ i j * D i j a) + (∑ i, ∑ j, (g p)⁻¹ i j * D a j i) -
    (∑ i, ∑ j, (g p)⁻¹ i j * D j i a)) / 2 = _
  rw [he, add_sub_cancel_left, show (∑ i, ∑ j, (g p)⁻¹ i j * D a j i) =
    ∑ i, ∑ j, (g p)⁻¹ i j * D a i j from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs a j i]]

/-- The metric part of the first boundary potential is the trace of the
covariant derivative of the variation with its two contractions subtracted. -/
theorem einsteinBoundaryFlux_eq_covariant {c : Constants} {g m : Metric4} {p : Four}
    (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hm : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hd : IsUnit (g p).det) (a : Index) :
    einsteinScalarBoundaryFlux c g 0 (m,0) a p =
      (massElement (g p) / c.gamma) *
        ∑ b, (g p)⁻¹ a b *
          ((∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p i j b) -
            ∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p b i j) := by
  let D := covariantMetricVariation g m p
  let C := contractedConnectionVariation g m p
  let G := (g p)⁻¹
  let B (b : Index) := ∑ i, ∑ j, G i j * D i j b
  let T (b : Index) := ∑ i, ∑ j, G i j * D b i j
  have hC : C a = ∑ b, G a b * (B b - T b / 2) := by
    have he : C = G *ᵥ (g p *ᵥ C) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec]
    calc
      C a = (G *ᵥ (g p *ᵥ C)) a := congrFun he a
      _ = _ := by
        change (∑ b, G a b * (g p *ᵥ contractedConnectionVariation g m p) b) = _
        simp only [lowered_contractedConnectionVariation hg hm hd, B, T, D, G]
  have hT : (∑ i, ∑ j, G i a * connectionVariation g m p j j i) =
      ∑ i, G a i * (T i / 2) := by
    simp only [← Finset.mul_sum, trace_connectionVariation hg hm, T, G]
    exact Finset.sum_congr rfl fun i _ => by rw [hg.self_of_nhds.inv.apply i a]
  have he : einsteinScalarBoundaryFlux c g 0 (m,0) a p =
      (massElement (g p) / c.gamma) *
        (C a - ∑ i, ∑ j, G i a * connectionVariation g m p j j i) := by
    simp only [einsteinScalarBoundaryFlux, C, G, contractedConnectionVariation,
      Pi.zero_apply, zero_mul, sub_zero, div_eq_mul_inv, mul_assoc]
    congr 3
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hg.self_of_nhds.inv.apply j i]
  rw [he, hC, hT, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by
    change G a b * (B b - T b / 2) - G a b * (T b / 2) = G a b * (B b - T b)
    ring

/-- The scalar part of the time boundary potential is the actual
geometric scalar momentum times the scalar slot of the variation. -/
theorem einsteinScalarBoundaryFlux_time_split (c : Constants) {g : Metric4}
    (φ : Function4) (u : Source) {p : Four}
    (hs : (g p).IsSymm) (hp : (spatialBlock (g p)).PosDef) (hd : (g p).det < 0) :
    einsteinScalarBoundaryFlux c g φ u 0 p =
      einsteinScalarBoundaryFlux c g 0 (u.1,0) 0 p + u.2 p * scalarPi (g,φ) p := by
  have he := congrFun (scalarCurrent_eq g φ 0) p
  have hPi := (QG.Scalar.Integration.scalarCurrent_split_at (g,φ) p hs hp hd).1
  change scalarCurrent g φ 0 p = -scalarPi (g,φ) p at hPi
  rw [hPi] at he
  simp only [densityInv, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at he
  simp only [einsteinScalarBoundaryFlux, Pi.zero_apply, zero_mul, sub_zero, mul_sub]
  rw [show massElement (g p) * (u.2 p * ∑ j, (g p)⁻¹ 0 j * d4 φ j p) =
    u.2 p * (-scalarPi (g,φ) p) by rw [he]; ring]
  ring

/-- The antisymmetrized time current contributes the negative scalar
canonical skew density, in addition to the metric current. The two scalar
momentum derivatives use the same affine spacetime variations. -/
theorem einsteinScalarLagrangeCurrent_time_split {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hd : ∀ q ∈ S, (g q).det < 0)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) {p : Four} (hp : p ∈ S)
    (hregular : ∀ w ∈ ({u,v} : Set Source), ∀ᶠ t : ℝ in 𝓝 0,
      (affineMetric g w.1 t p).IsSymm ∧ (spatialBlock (affineMetric g w.1 t p)).PosDef ∧
      (affineMetric g w.1 t p).det < 0) {Pu Pv : ℝ}
    (hPu : HasDerivAt (fun t : ℝ => scalarPi (affineMetric g u.1 t, affineScalar φ u.2 t) p) Pu 0)
    (hPv : HasDerivAt (fun t : ℝ => scalarPi (affineMetric g v.1 t, affineScalar φ v.2 t) p) Pv 0) :
    einsteinScalarLagrangeCurrent c g φ u v 0 p =
      einsteinScalarLagrangeCurrent c g 0 (u.1,0) (v.1,0) 0 p - (u.2 p * Pv - Pu * v.2 p) := by
  have hz (t : ℝ) : affineScalar (0 : Function4) (0 : Function4) t = 0 := by
    funext q
    simp [affineScalar]
  have hsplit (w z : Source) (hW : ∀ i j, ContDiffOn ℝ ∞ (fun q => w.1 q i j) S)
      (hZ : ∀ i j, ContDiffOn ℝ ∞ (fun q => z.1 q i j) S)
      (hw : w ∈ ({u,v} : Set Source)) {P : ℝ}
      (hP : HasDerivAt (fun t : ℝ => scalarPi (affineMetric g w.1 t, affineScalar φ w.2 t) p) P 0) :
      deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g w.1 t)
        (affineScalar φ w.2 t) z 0 p) 0 =
      deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g w.1 t) 0 (z.1,0) 0 p) 0 +
        z.2 p * P := by
    have hzero : ContDiffOn ℝ ∞ (0 : Function4) S := contDiffOn_const
    obtain ⟨O, hO, hzeroO, hB⟩ := einsteinScalarBoundaryFlux_parameter_smooth
      (c := c) (φ := 0) (u := (w.1,0)) (v := (z.1,0)) hS hg hd hzero hW hzero hZ hzero 0
    have hdiff := (parameter_slice_derivative
      ((hB.contDiffAt (hO.mem_nhds (hzeroO p hp))).differentiableAt (by simp))).differentiableAt
    have htensor : DifferentiableAt ℝ
        (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g w.1 t) 0 (z.1,0) 0 p) 0 := by
      simpa only [hz] using hdiff
    exact ((htensor.hasDerivAt.add (hP.const_mul (z.2 p))).congr_of_eventuallyEq
      ((hregular w hw).mono fun t ht =>
        einsteinScalarBoundaryFlux_time_split c _ z ht.1 ht.2.1 ht.2.2)).deriv
  unfold einsteinScalarLagrangeCurrent
  rw [hsplit u v hu hv (by simp) hPu, hsplit v u hv hu (by simp) hPv]
  simp only [hz]
  ring

end QG.Scalar.Fields
