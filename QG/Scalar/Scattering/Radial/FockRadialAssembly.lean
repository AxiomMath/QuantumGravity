import QG.Boson.Coordinates
import QG.Scalar.Scattering.Collision.Generators.Core
import Mathlib.Analysis.Normed.Group.Tannery

/-! Bounded operators assembled from compatible Fock sector columns. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {H : Hilbert} {hbar : ℝ}

private def fockSectorCoordinates (F : Fock H hbar) : Boson.Sectors H where
  wave := F.wave
  valid := F.valid
  inner := F.inner
  full := F.full

theorem sectorInner_diag_re {n : ℕ} (u : Sector n) :
    (sectorInner u u).re = ∫ k, ∑ i, ‖u k i‖ ^ 2 := by
  simp only [sectorInner, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal, Complex.ofReal_re]

theorem sectorInner_diag_nonneg {n : ℕ} (u : Sector n) : 0 ≤ (sectorInner u u).re := by
  rw [sectorInner_diag_re]
  exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fock_sector_diagonal_hasSum (F : Fock H hbar) (v : H.E) :
    HasSum (fun n => (sectorInner (F.wave n v) (F.wave n v)).re) (‖v‖ ^ 2) := by
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] using Complex.hasSum_re (F.inner v v)

theorem sectorInner_diag_eq_sum_sqRep {n : ℕ} {u : Sector n} (hu : SymmetricSector u) :
    (sectorInner u u).re =
      ∑ i, ‖Recognition.sqRep (volume : Measure (Shell n)) (fun k => u k i)‖ ^ 2 := by
  simp_rw [Recognition.sqNorm (hu.1 _)]
  rw [sectorInner_diag_re, integral_finsetSum]
  exact fun i _ => (hu.1 i).integrable_norm_pow (by decide)

section Assembly
variable (F : Fock H hbar) (g : ∀ n, H.E → Sector n) {C : ℝ}
variable (hvalid : ∀ n v, SymmetricSector (g n v))
variable (hbound : ∀ n v, (sectorInner (g n v) (g n v)).re ≤
  C ^ 2 * (sectorInner (F.wave n v) (F.wave n v)).re)

include F hbound in
private theorem fockColumns_summable (v : H.E) :
    Summable (fun n => (sectorInner (g n v) (g n v)).re) :=
  Summable.of_nonneg_of_le (fun n => sectorInner_diag_nonneg (g n v)) (fun n => hbound n v)
    ((fock_sector_diagonal_hasSum F v).summable.mul_left (C ^ 2))

private def fockColumnVector (v : H.E) : H.E :=
  (F.full (fun n => g n v) (fun n => hvalid n v) (fockColumns_summable F g hbound v)).choose

private theorem fockColumnVector_wave (n : ℕ) (v : H.E) :
    F.wave n (fockColumnVector F g hvalid hbound v) =ᵐ[volume] g n v :=
  (F.full (fun n => g n v) (fun n => hvalid n v) (fockColumns_summable F g hbound v)).choose_spec n

private theorem norm_fockColumnVector_le (hC : 0 ≤ C) (v : H.E) :
    ‖fockColumnVector F g hvalid hbound v‖ ≤ C * ‖v‖ := by
  let u := fockColumnVector F g hvalid hbound v
  have hu : HasSum (fun n => (sectorInner (g n v) (g n v)).re) (‖u‖ ^ 2) :=
    (fock_sector_diagonal_hasSum F u).congr_fun fun n => congrArg Complex.re
      (Boson.sectorInner_congr (fockColumnVector_wave F g hvalid hbound n v)
        (fockColumnVector_wave F g hvalid hbound n v)).symm
  have hv := (fock_sector_diagonal_hasSum F v).mul_left (C ^ 2)
  have h := hu.summable.tsum_le_tsum (fun n => hbound n v) hv.summable
  rw [hu.tsum_eq, hv.tsum_eq, ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp h

variable (hadd : ∀ n (v w : H.E), g n (v + w) =ᵐ[volume] g n v + g n w)
variable (hsmul : ∀ n (a : ℂ) (v : H.E), g n (a • v) =ᵐ[volume] a • g n v)

private def fockColumnLinear : H.E →ₗ[ℂ] H.E where
  toFun := fockColumnVector F g hvalid hbound
  map_add' v w := by
    let u := fockColumnVector F g hvalid hbound v
    let u' := fockColumnVector F g hvalid hbound w
    apply wave_extensionality F
    intro n
    exact (fockColumnVector_wave F g hvalid hbound n (v + w)).trans
      ((hadd n v w).trans
        (((fockSectorCoordinates F).wave_add n u u').trans
          ((fockColumnVector_wave F g hvalid hbound n v).add
            (fockColumnVector_wave F g hvalid hbound n w))).symm)
  map_smul' a v := by
    let u := fockColumnVector F g hvalid hbound v
    apply wave_extensionality F
    intro n
    exact (fockColumnVector_wave F g hvalid hbound n (a • v)).trans
      ((hsmul n a v).trans
        (((fockSectorCoordinates F).wave_smul n a u).trans
          ((fockColumnVector_wave F g hvalid hbound n v).const_smul a)).symm)

/-- Assemble sector columns into a bounded complex-linear Fock operator. -/
def assembleFockOperator (hC : 0 ≤ C) : Op H :=
  (fockColumnLinear F g hvalid hbound hadd hsmul).mkContinuous C
    (norm_fockColumnVector_le F g hvalid hbound hC)

theorem assembleFockOperator_wave (hC : 0 ≤ C) (n : ℕ) (v : H.E) :
    F.wave n (assembleFockOperator F g hvalid hbound hadd hsmul hC v) =ᵐ[volume] g n v :=
  fockColumnVector_wave F g hvalid hbound n v

theorem norm_assembleFockOperator_le (hC : 0 ≤ C) :
    ‖assembleFockOperator F g hvalid hbound hadd hsmul hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem assembleFockOperator_sector_bound (hC : 0 ≤ C) (n : ℕ) (v : H.E) :
    (sectorInner (F.wave n (assembleFockOperator F g hvalid hbound hadd hsmul hC v))
      (F.wave n (assembleFockOperator F g hvalid hbound hadd hsmul hC v))).re ≤
      C ^ 2 * (sectorInner (F.wave n v) (F.wave n v)).re := by
  rw [Boson.sectorInner_congr (assembleFockOperator_wave F g hvalid hbound hadd hsmul hC n v)
    (assembleFockOperator_wave F g hvalid hbound hadd hsmul hC n v)]
  exact hbound n v

end Assembly

end QG.Scalar.Scattering
