import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical
import QG.Geometry.Constraints.LocalGenerator

/-! At a conformal metric the projected shift-gradient term is the
commutator of the Cartesian screen with the conformal coefficient. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Boson.TensorTests
open QG.Geometry.Hamiltonian (metricLie)

open private screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private radial_screen_coordinate_norm_le_one from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorSymbol
open private cartesian_mul_integrable_ae from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The native metric Lie derivative of a conformal metric splits into
the coefficient times the longitudinal strain and a pure trace. -/
theorem radial_metricLie_conformal (H : Function3) (V : Vector3) (x : Space3)
    (i j : Axis) :
    metricLie (fun y => H y • (1 : Mat3)) V x i j =
      H x * longitudinal V i j x +
        kr i j * ((∑ k, V k x * partialD H k x) + (2 / 3 : ℝ) * H x * divergence V x) := by
  let G : Metric3 := fun y => H y • (1 : Mat3)
  have hG (a b : Axis) : (fun y => G y a b) = fun y => kr a b * H y := by
    funext y
    simp [G, kr, Matrix.one_apply, mul_comm]
  have hD (k : Axis) : entryD G k i j x = kr i j * partialD H k x := by
    unfold entryD
    rw [hG, partialD_scale]
  change metricLie G V x i j = _
  simp only [metricLie, Matrix.of_apply, lieMetric, hD, G, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, longitudinal, Finset.sum_add_distrib, mul_left_comm (V _ _),
    ← Finset.mul_sum]
  have h (a : Axis) : (∑ k, (if k = a then (1 : ℝ) else 0) * partialD (V k) i x) =
      partialD (V a) i x := by simp [ite_mul]
  have h' : (∑ k, (if i = k then (1 : ℝ) else 0) * partialD (V k) j x) =
      partialD (V i) j x := by simp [ite_mul]
  simp only [mul_assoc, ← Finset.mul_sum, h j, h']
  ring

/-- The flat screen kills the angular longitudinal symbol at every
frequency, with the installed zero-frequency convention. -/
theorem radial_screen_longitudinal (k : Space3) (Y : Axis → ℂ) (b : Component) :
    (∑ i : Axis, ∑ j : Axis, screenCoordinate (tt i j) k b *
      (Complex.I * ((k i : ℂ) * Y j + (k j : ℂ) * Y i -
        (2 / 3 : ℂ) * kr i j * ∑ l : Axis, (k l : ℂ) * Y l))) = 0 := by
  let p := screenCoordinate b k
  have hp : Screen k p := screenCoordinate_screen b k
  have hcol (j : Axis) : ∑ i : Axis, (k i : ℂ) * p (tt i j) = 0 := hp.2.2 j
  have hrow (i : Axis) : ∑ j : Axis, (k j : ℂ) * p (tt i j) = 0 := by
    simpa only [hp.1 i] using hcol i
  have hEntry (i j : Axis) :
      screenCoordinate (tt i j) k b *
        (Complex.I * ((k i : ℂ) * Y j + (k j : ℂ) * Y i -
          (2 / 3 : ℂ) * kr i j * ∑ l : Axis, (k l : ℂ) * Y l)) =
      (Complex.I * Y j) * ((k i : ℂ) * p (tt i j)) +
      (Complex.I * Y i) * ((k j : ℂ) * p (tt i j)) -
      (Complex.I * (2 / 3 : ℂ) * ∑ l : Axis, (k l : ℂ) * Y l) *
        (if i = j then p (tt i j) else 0) := by
    rw [screenCoordinate_symmetric (tt i j) b k]
    by_cases hij : i = j <;> simp only [kr, hij, ite_true, ite_false, Complex.ofReal_one,
      Complex.ofReal_zero, mul_one, mul_zero, sub_zero, p] <;> ring
  simp_rw [hEntry, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (Complex.I * Y j) * ((k i : ℂ) * p (tt i j)))]
  simp only [← Finset.mul_sum, hcol, hrow, mul_zero, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hp.2.1, zero_add, sub_zero]

theorem radialMeshFibreProjection_longitudinal (k : Space3) (Y : Axis → ℂ) (b : Component) :
    radialMeshFibreProjection k
      (fun a => a.elim (fun ij => Complex.I * ((k ij.1 : ℂ) * Y ij.2 +
        (k ij.2 : ℂ) * Y ij.1 - (2 / 3 : ℂ) * kr ij.1 ij.2 *
        ∑ l : Axis, (k l : ℂ) * Y l)) (fun _ => 0)) b = 0 := by
  simpa only [radialMeshFibreProjection, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, tt, mul_comm] using
    radial_screen_longitudinal k Y b

/-- Putting the derivative outside the screen commutator estimates the
differentiated screened product when the input is in the screen kernel. -/
theorem radial_screen_commutator_outputDerivative_ae
    {d : Space3 → ℂ} {u : Amp} (hd : Measurable d) (hd₁ : Integrable d)
    (hu : ∀ a, Measurable (fun k => u k a)) (hu₂ : ∀ a, MemLp (fun k => u k a) 2 volume)
    (b : Component) (i : Axis) (hZero : ∀ k, radialMeshFibreProjection k (u k) b = 0) :
    (fun k => ∑ a, ∫ q,
      radialScreenCommutatorKernel true d (fun l => u l a) a b i k q) =ᵐ[volume]
      fun k => (Complex.I * (k i : ℂ)) *
        ∑ a, screenCoordinate a k b * ∫ q, d q * u (k - q) a := by
  have hAll : ∀ᵐ k ∂volume, ∀ a, Integrable (fun q => d q * u (k - q) a) :=
    ae_all_iff.mpr fun a => cartesian_mul_integrable_ae hd (hu a) hd₁ (hu₂ a)
  filter_upwards [hAll] with k hk
  let T (a : Component) (q : Space3) := screenCoordinate a (k - q) b * (d q * u (k - q) a)
  have hTi (a : Component) : Integrable (T a) :=
    (hk a).bdd_mul ((measurable_screenCoordinate a b).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
      (.of_forall fun q => radial_screen_coordinate_norm_le_one (k - q) a b)
  have hTz : ∑ a, ∫ q, T a q = 0 := by
    rw [← integral_finsetSum _ (fun a _ => hTi a)]
    have he (q : Space3) : (∑ a, T a q) = 0 := by
      calc
        _ = d q * radialMeshFibreProjection (k - q) (u (k - q)) b := by
          simp only [T, radialMeshFibreProjection, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [hZero, mul_zero]
    simp_rw [he, integral_zero]
  have hEq (a : Component) : (∫ q,
      radialScreenCommutatorKernel true d (fun l => u l a) a b i k q) =
      (Complex.I * (k i : ℂ)) *
        (screenCoordinate a k b * (∫ q, d q * u (k - q) a) - ∫ q, T a q) := by
    have h (q : Space3) : radialScreenCommutatorKernel true d (fun l => u l a) a b i k q =
        (Complex.I * (k i : ℂ)) * (screenCoordinate a k b * (d q * u (k - q) a) - T a q) := by
      simp only [radialScreenCommutatorKernel, ite_true, T]
      ring
    simp_rw [h]
    rw [integral_const_mul, integral_sub ((hk a).const_mul _) (hTi a), integral_const_mul]
  simp only [hEq, ← Finset.mul_sum, Finset.sum_sub_distrib, hTz, sub_zero]

end QG.Scalar.Geometry
