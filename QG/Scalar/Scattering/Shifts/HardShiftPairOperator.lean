import QG.Scalar.Scattering.Shifts.HardShiftMarkedDomain
import QG.Scalar.Scattering.PairComparison.PairLossSupport

/-! The canonical hard-shift block from two to three particles, with
the actual Cartesian Fock injections and no spectator factors. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly
open private hardShift_cartesian_congr hardShift_invariant_congr hardShift_symmetricSector_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport

variable {c : Constants} {x : Realized c} {B : ℝ}
variable (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass / 2)

private theorem hardShiftInvariant_valid (u : x.H.E) :
    SymmetricSector (cartesian c (invariant c (x.F.wave 2 u))) :=
  hardShift_symmetricSector_congr (ae_cartesian_invariant c (x.F.wave 2 u)).symm (x.F.valid 2 u)

private def hardShiftPairSection (u : x.H.E) : Sector 3 :=
  marked (hardShiftData c hB hsmall) (invariant c (x.F.wave 2 u))

private theorem hardShiftPairSection_ordered (u : x.H.E) :
    Ordered (cartesian c (hardShiftPairSection (x := x) hB hsmall u)) :=
  hardShiftMarked_cartesian_ordered c hB hsmall (hardShiftInvariant_valid u)

private def hardShiftPairVector (u : x.H.E) : x.H.E :=
  (Real.sqrt 3 : ℂ) • p.inject 3 (hardShiftPairSection hB hsmall u)

private theorem hardShiftPairVector_wave (u : x.H.E) :
    x.F.wave 3 (hardShiftPairVector p hB hsmall u) =ᵐ[volume]
      (Real.sqrt 3 : ℂ) • symmetrize (cartesian c (hardShiftPairSection hB hsmall u)) :=
  ((fockSectorCoordinates x.F).wave_smul 3 _ _).trans
    ((p.same 3 _ (hardShiftPairSection_ordered hB hsmall u)).const_smul _)

private theorem hardShiftPairVector_other (u : x.H.E) {n : ℕ} (hn : 3 ≠ n) :
    x.F.wave n (hardShiftPairVector p hB hsmall u) =ᵐ[volume] 0 :=
  ((fockSectorCoordinates x.F).wave_smul n _ _).trans
    (((p.others 3 _ (hardShiftPairSection_ordered hB hsmall u) n hn).const_smul _).trans
      (by rw [smul_zero]))

private theorem invariant_ae_sector {n : ℕ} {f g : Sector n}
    (he : f =ᵐ[volume] g) : invariant c f =ᵐ[sectorMeasure n] invariant c g :=
  (withDensity_absolutelyContinuous _ _).ae_le (hardShift_invariant_congr c he)

private theorem hardShiftPairSection_add (u v : x.H.E) :
    hardShiftPairSection (x := x) hB hsmall (u + v) =ᵐ[volume]
      hardShiftPairSection hB hsmall u + hardShiftPairSection hB hsmall v := by
  have h : invariant c (x.F.wave 2 (u + v)) =ᵐ[sectorMeasure 2]
      invariant c (x.F.wave 2 u + x.F.wave 2 v) :=
    invariant_ae_sector (c := c) ((fockSectorCoordinates x.F).wave_add 2 u v)
  have he : invariant c (x.F.wave 2 u + x.F.wave 2 v) =
      invariant c (x.F.wave 2 u) + invariant c (x.F.wave 2 v) := by
    ext k i
    simp [invariant, mul_add]
  rw [he] at h
  exact (marked_congr _ h).trans (hardShiftMarked_add_ae c hB hsmall
    (hardShiftData_domain c hB hsmall (hardShiftInvariant_valid u))
    (hardShiftData_domain c hB hsmall (hardShiftInvariant_valid v)))

private theorem hardShiftPairSection_smul (a : ℂ) (u : x.H.E) :
    hardShiftPairSection (x := x) hB hsmall (a • u) =ᵐ[volume] a • hardShiftPairSection hB hsmall u := by
  have h : invariant c (x.F.wave 2 (a • u)) =ᵐ[sectorMeasure 2]
      invariant c (a • x.F.wave 2 u) :=
    invariant_ae_sector (c := c) ((fockSectorCoordinates x.F).wave_smul 2 a u)
  have he : invariant c (a • x.F.wave 2 u) = a • invariant c (x.F.wave 2 u) := by
    ext k i
    simp [invariant, mul_left_comm]
  rw [he] at h
  exact (marked_congr _ h).trans (EventuallyEq.of_eq (hardShiftMarked_smul c _ _ a))

private theorem symmetrize_cartesian_add {n : ℕ} (f g : Sector n) :
    symmetrize (cartesian c (f + g)) = symmetrize (cartesian c f) + symmetrize (cartesian c g) := by
  ext k i
  simp [symmetrize, cartesian, add_div, Finset.sum_add_distrib]

private theorem symmetrize_cartesian_smul {n : ℕ} (a : ℂ) (f : Sector n) :
    symmetrize (cartesian c (a • f)) = a • symmetrize (cartesian c f) := by
  ext k i
  simp only [symmetrize, cartesian, Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]

private def hardShiftPairLinear : x.H.E →ₗ[ℂ] x.H.E where
  toFun := hardShiftPairVector p hB hsmall
  map_add' u v := by
    apply wave_extensionality x.F
    intro n
    by_cases hn : 3 = n
    · subst n
      have h := (symmetrize_ae_congr (hardShift_cartesian_congr c
        (hardShiftPairSection_add hB hsmall u v))).const_smul (Real.sqrt 3 : ℂ)
      rw [symmetrize_cartesian_add] at h
      exact (hardShiftPairVector_wave p hB hsmall (u + v)).trans
        (h.trans ((EventuallyEq.of_eq (smul_add _ _ _)).trans
          ((((fockSectorCoordinates x.F).wave_add 3 _ _).trans
            ((hardShiftPairVector_wave p hB hsmall u).add (hardShiftPairVector_wave p hB hsmall v)))).symm))
    · exact (hardShiftPairVector_other p hB hsmall (u+v) hn).trans
        (((fockSectorCoordinates x.F).wave_add n _ _).trans
          (((hardShiftPairVector_other p hB hsmall u hn).add
            (hardShiftPairVector_other p hB hsmall v hn)).trans (by rw [add_zero]))).symm
  map_smul' a u := by
    apply wave_extensionality x.F
    intro n
    by_cases hn : 3 = n
    · subst n
      have h := (symmetrize_ae_congr (hardShift_cartesian_congr c
        (hardShiftPairSection_smul hB hsmall a u))).const_smul (Real.sqrt 3 : ℂ)
      rw [symmetrize_cartesian_smul, smul_comm] at h
      exact (hardShiftPairVector_wave p hB hsmall (a • u)).trans
        (h.trans (((fockSectorCoordinates x.F).wave_smul 3 _ _).trans
          ((hardShiftPairVector_wave p hB hsmall u).const_smul a)).symm)
    · exact (hardShiftPairVector_other p hB hsmall (a • u) hn).trans
        (((fockSectorCoordinates x.F).wave_smul n _ _).trans
          (((hardShiftPairVector_other p hB hsmall u hn).const_smul a).trans (by rw [smul_zero]))).symm

private theorem hardShiftPairVector_norm_le (u : x.H.E) :
    ‖hardShiftPairVector p hB hsmall u‖ ≤
      Real.sqrt 3 * Real.sqrt (hardShiftCartesianPrice c c.mass) * ‖u‖ := by
  let w := x.F.wave 2 u
  have hD := hardShiftMarked_cartesian_diag_le c hB hsmall (hardShiftInvariant_valid u)
  have h := (fock_sector_diagonal_hasSum x.F u)
  have hW : (sectorInner w w).re ≤ ‖u‖^2 :=
    (h.summable.le_tsum 2 (fun i _ => sectorInner_diag_nonneg _)).trans_eq h.tsum_eq
  dsimp only at hD
  rw [Boson.sectorInner_congr (ae_cartesian_invariant c w) (ae_cartesian_invariant c w)] at hD
  unfold hardShiftPairVector
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((inject_norm_le_normSector p (hardShiftPairSection_ordered hB hsmall u)).trans ?_)
    (Real.sqrt_nonneg _)
  unfold normSector
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (hardShiftCartesianPrice_nonneg c c.mass)]
  exact Real.sqrt_le_sqrt (hD.trans (mul_le_mul_of_nonneg_left hW (hardShiftCartesianPrice_nonneg c c.mass)))

/-- The bounded block with the normalized symmetric insertion of the marked
three-particle section. -/
def hardShiftPairOperator : Op x.H :=
  (hardShiftPairLinear p hB hsmall).mkContinuous _
    (hardShiftPairVector_norm_le p hB hsmall)

theorem hardShiftPairOperator_wave (u : x.H.E) :
    x.F.wave 3 (hardShiftPairOperator p hB hsmall u) =ᵐ[volume]
      cartesian c (raise (hardShiftData c hB hsmall) (invariant c (x.F.wave 2 u))) := by
  rw [hardShift_cartesian_raise]
  exact hardShiftPairVector_wave p hB hsmall u

theorem hardShiftPairOperator_other {n : ℕ} (hn : 3 ≠ n) (u : x.H.E) :
    x.F.wave n (hardShiftPairOperator p hB hsmall u) =ᵐ[volume] 0 :=
  hardShiftPairVector_other p hB hsmall u hn

theorem hardShiftPairOperator_norm :
    ‖hardShiftPairOperator p hB hsmall‖ ≤ Real.sqrt 3 * Real.sqrt (hardShiftCartesianPrice c c.mass) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) (hardShiftPairVector_norm_le p hB hsmall)

end QG.Scalar.Scattering
