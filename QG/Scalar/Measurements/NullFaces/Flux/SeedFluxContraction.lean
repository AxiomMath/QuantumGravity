import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet
import QG.Scalar.Fields.Peierls.MetricWaveVariation

/-! First-jet form of the Einstein–scalar symplectic current.
Mixed variations of the connection cancel before any chart is chosen. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open scoped Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private densityInv from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private massElement_ray from QG.Scalar.Fields.Reconstruction.StressVariation
open private tensorDeriv_mul hasDerivAt_connectionNumerator_affine
  from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 1300000

private def seedFluxInverseMixed (g m n : Tensor) : Tensor :=
  raise g m * n * g⁻¹ + raise g n * m * g⁻¹

private theorem seedFluxInverseMixed_hasDerivAt (g m n : Tensor) (hd : IsUnit g.det) (i j : Index) :
    HasDerivAt (fun t : ℝ => (-raise (g + t • m) n) i j)
      (seedFluxInverseMixed g m n i j) 0 := by
  have hG := hasDerivAt_inverseMetric_entry g m hd
  have hn (a b : Index) : HasDerivAt (fun _ : ℝ => n a b) ((0 : Tensor) a b) 0 :=
    hasDerivAt_const _ _
  have h := (tensorDeriv_mul (tensorDeriv_mul hG hn) hG i j).neg
  convert h using 1
  · rfl
  · simp only [zero_smul,add_zero,Matrix.neg_apply,Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_neg,
      Matrix.add_apply,seedFluxInverseMixed,raise,Matrix.mul_assoc]
    ring

private def seedFluxConnectionMixed (g m n : Metric4) (p : Four) (a i j : Index) : ℝ :=
  (∑ b, (seedFluxInverseMixed (g p) (m p) (n p) a b * connectionNumerator g p b i j +
    (-raise (g p) (n p)) a b * connectionNumerator m p b i j +
    (-raise (g p) (m p)) a b * connectionNumerator n p b i j)) / 2

private theorem seedFluxConnectionMixed_comm (g m n : Metric4) (p : Four) :
    seedFluxConnectionMixed g m n p = seedFluxConnectionMixed g n m p := by
  have h : seedFluxInverseMixed (g p) (m p) (n p) = seedFluxInverseMixed (g p) (n p) (m p) :=
    add_comm _ _
  funext a i j
  unfold seedFluxConnectionMixed
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun b _ => add_right_comm _ _ _

variable {g m n : Metric4} {φ : Function4} {p : Four} {c : Constants} {u v : Source}

private theorem seedFluxConnectionMixed_hasDerivAt
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => m q i j) p)
    (hd : IsUnit (g p).det) (n : Metric4) (a i j : Index) :
    HasDerivAt (fun t => connectionVariation (affineMetric g m t) n p a i j)
      (seedFluxConnectionMixed g m n p a i j) 0 := by
  have hI (b : Index) : HasDerivAt (fun t => (affineMetric g m t p)⁻¹ a b)
      ((-raise (g p) (m p)) a b) 0 := hasDerivAt_inverseMetric_entry (g p) (m p) hd a b
  have hV (b : Index) : HasDerivAt (fun t => (-raise (affineMetric g m t p) (n p)) a b)
      (seedFluxInverseMixed (g p) (m p) (n p) a b) 0 :=
    seedFluxInverseMixed_hasDerivAt (g p) (m p) (n p) hd a b
  have h := (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    ((hV b).fun_mul (hasDerivAt_connectionNumerator_affine hg hm b i j)).fun_add
      ((hI b).mul_const (connectionNumerator n p b i j))).div_const 2
  simpa only [connectionVariation,seedFluxConnectionMixed,affineMetric_zero] using h

private theorem seedFluxDensity_hasDerivAt (hms : (m p).IsSymm)
    (hd : (g p).det < 0) (i j : Index) :
    HasDerivAt (fun t => densityInv (affineMetric g m t) p i j) (faceKomarDensityInvRate g m p i j) 0 := by
  have h := (massElement_ray (g p) (m p) hms hd).mul
    (hasDerivAt_inverseMetric_entry (g p) (m p) (isUnit_iff_ne_zero.mpr hd.ne) i j)
  simp only [Matrix.neg_apply, zero_smul, add_zero] at h
  convert h using 1
  · rfl
  · unfold faceKomarDensityInvRate
    ring

/-- The first variation left after removing the symmetric second variation. -/
def seedFluxContraction (c : Constants) (g : Metric4) (φ : Function4) (u v : Source)
    (a : Index) (p : Four) : ℝ :=
  let W := faceKomarDensityInvRate g u.1 p
  c.gamma⁻¹ *
    ((∑ i, ∑ j, W i j * connectionVariation g v.1 p a j i) -
      ∑ i, ∑ j, W i a * connectionVariation g v.1 p j j i) -
    v.2 p * ∑ j, (W a j * d4 φ j p + densityInv g p a j * d4 u.2 j p)

private def seedFluxSecond (c : Constants) (g : Metric4) (p : Four)
    (A : Index → Index → Index → ℝ) (a : Index) : ℝ :=
  c.gamma⁻¹ *
    ((∑ i, ∑ j, densityInv g p i j * A a j i) -
      ∑ i, ∑ j, densityInv g p i a * A j j i)

private theorem seedFlux_boundary (c : Constants) (g : Metric4) (φ : Function4)
    (v : Source) (a : Index) (p : Four) :
    einsteinScalarBoundaryFlux c g φ v a p =
      seedFluxSecond c g p (connectionVariation g v.1 p) a -
        v.2 p * ∑ j, densityInv g p a j * d4 φ j p := by
  simp only [einsteinScalarBoundaryFlux,seedFluxSecond,densityInv,Matrix.smul_apply,smul_eq_mul,
    mul_assoc,← Finset.mul_sum]
  ring

private theorem seedFlux_boundary_rate
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hφ : DifferentiableAt ℝ φ p) (hd : (g p).det < 0)
    (hu : ∀ i j, ContDiffAt ℝ 2 (fun q => u.1 q i j) p)
    (hs : (u.1 p).IsSymm) (hf : DifferentiableAt ℝ u.2 p) (v : Source) (a : Index) :
    deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
      (affineScalar φ u.2 t) v a p) 0 =
      seedFluxContraction c g φ u v a p +
        seedFluxSecond c g p (seedFluxConnectionMixed g u.1 v.1 p) a := by
  have hW := seedFluxDensity_hasDerivAt hs hd
  have hΓ := seedFluxConnectionMixed_hasDerivAt hg hu (isUnit_iff_ne_zero.mpr hd.ne) v.1
  have hD (j : Index) : HasDerivAt (fun t => d4 (affineScalar φ u.2 t) j p) (d4 u.2 j p) 0 := by
    simp only [d4_affine hφ hf]
    exact hasDerivAt_affine_value ..
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hW i j).fun_mul (hΓ a j i)).fun_sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hW i a).fun_mul (hΓ j j i))).const_mul
        c.gamma⁻¹).fun_sub ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (hW a j).fun_mul (hD j)).const_mul (v.2 p))
  simp only [seedFlux_boundary,seedFluxSecond]
  rw [h.deriv]
  simp only [seedFluxContraction,affineMetric_zero,affineScalar_zero,Finset.sum_add_distrib]
  ring

theorem seedFluxContraction_current (c : Constants)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hφ : DifferentiableAt ℝ φ p) (hd : (g p).det < 0)
    (hu : ∀ i j, ContDiffAt ℝ 2 (fun q => u.1 q i j) p)
    (hs : (u.1 p).IsSymm) (hf : DifferentiableAt ℝ u.2 p)
    (hv : ∀ i j, ContDiffAt ℝ 2 (fun q => v.1 q i j) p)
    (ht : (v.1 p).IsSymm) (he : DifferentiableAt ℝ v.2 p) (a : Index) :
    einsteinScalarLagrangeCurrent c g φ u v a p =
      seedFluxContraction c g φ u v a p - seedFluxContraction c g φ v u a p := by
  rw [einsteinScalarLagrangeCurrent,seedFlux_boundary_rate hg hφ hd hu hs hf,
    seedFlux_boundary_rate hg hφ hd hv ht he,seedFluxConnectionMixed_comm g u.1 v.1,
    add_sub_add_right_eq_sub]

end QG.Scalar.Laboratory
