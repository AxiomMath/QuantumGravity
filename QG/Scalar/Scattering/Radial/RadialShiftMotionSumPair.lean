import QG.Scalar.Scattering.Radial.RadialShiftMotion
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

/-! Covariance of the Cartesian sector pairing and the hard-shift entry. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel QG.Scalar.Binding Canonical.HardShift
open BindingSourceRotation (spinMix spinWeight)
open private spin_inner from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private weight_conj from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

private theorem weight_sq {n : ℕ} (i : Spins n) : RowSign.weight i * RowSign.weight i = 1 := by
  rw [RowSign.weight, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by by_cases h : i j = sc <;> simp [h]

private theorem cartesian_mate (c : Constants) {n : ℕ} (f : Sector n) :
    cartesian c (onSector .mate c f) = Boson.mateSector (cartesian c f) := by
  funext k i
  have hneg : c.hbar • (-k) = -(c.hbar • k) := smul_neg _ _
  simp only [cartesian, onSector, Boson.mateSector, hneg, map_div₀, Complex.conj_ofReal]
  have hj : jac c (-(c.hbar • k)) = jac c (c.hbar • k) := by simp [jac]
  rw [hj]

private theorem cartesian_rotate (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (f : Sector n) :
    cartesian c (rotateSector R f) = rotateSector R (cartesian c f) := by
  let J := vacancyShellIsometry R.symm n
  funext k i
  have hj : jac c (c.hbar • J k) = jac c (c.hbar • k) := by
    unfold jac
    apply Finset.prod_congr rfl
    intro j _
    change Real.sqrt (_ * ‖c.hbar • R.symm (k j)‖ / _) = Real.sqrt (_ * ‖c.hbar • k j‖ / _)
    rw [← map_smul R.symm, R.symm.norm_map]
  change spinMix R (f (J (c.hbar • k))) i / (jac c (c.hbar • k) : ℂ) =
    spinMix R (fun j => f (c.hbar • J k) j / (jac c (c.hbar • J k) : ℂ)) i
  rw [map_smul J, hj]
  simp only [spinMix, Finset.sum_div, mul_div_assoc]

private theorem rotate_pair (A : Lorentz) (hA : A.L (1,0) = (1,0))
    {n : ℕ} (f g : Sector n) :
    let R := (vacancyLorentzRotation A hA).val
    sectorInner (rotateSector R f) (rotateSector R g) = sectorInner f g := by
  let R := (vacancyLorentzRotation A hA)
  let G := vacancySpatialRotationMatrix R
  let J := vacancyShellIsometry R.val.symm n
  have hspin (x y : Spins n → ℂ) :
      (∑ i, conj (spinMix R.val x i) * spinMix R.val y i) = ∑ i, conj (x i) * y i := by
    have h := spin_inner G x y
    rw [BindingInternalRotation.spatial_rotationMatrix R] at h
    simpa only [RCLike.inner_apply', smul_eq_mul, spinMix, mul_comm] using h
  change (∫ k, ∑ i, conj (spinMix R.val (f (J k)) i) * spinMix R.val (g (J k)) i) =
    sectorInner f g
  simp_rw [hspin]
  exact (vacancyShellIsometry_measurePreserving R.val.symm n).integral_comp
    J.toHomeomorph.measurableEmbedding (fun k => ∑ i, conj (f k i) * g k i)

theorem sectorInner_motion_cartesian (S : RadialMotion) (c : Constants)
    {n : ℕ} (f g : Sector n) :
    sectorInner (cartesian c (S.onSector c f)) (cartesian c (S.onSector c g)) =
      S.scalar (sectorInner (cartesian c f) (cartesian c g)) := by
  cases S with
  | sign =>
    unfold sectorInner
    apply integral_congr_ae
    exact Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => by
      simp only [onSector, cartesian, mul_div_assoc, map_mul, weight_conj]
      rw [mul_mul_mul_comm, weight_sq, one_mul]
  | mate =>
    rw [cartesian_mate, cartesian_mate]
    exact Boson.mateSector_pair _ _
  | spatial y =>
    unfold sectorInner
    apply integral_congr_ae
    exact Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => by
      simp only [onSector, cartesian, mul_div_assoc, map_mul]
      rw [mul_mul_mul_comm, Complex.conj_mul', character, Complex.norm_exp_I_mul_ofReal]
      simp
  | rotate A hA =>
    let R := (vacancyLorentzRotation A hA).val
    change sectorInner (cartesian c (rotateSector R f)) (cartesian c (rotateSector R g)) =
      sectorInner (cartesian c f) (cartesian c g)
    rw [cartesian_rotate, cartesian_rotate]
    exact rotate_pair A hA _ _

theorem shiftPair_motion (S : RadialMotion) {c : Constants} {B : ℝ}
    (d : Data c B) {u : Sector 2} (hu : Domain d u) (v : Sector 3) :
    Canonical.LowerClock.shiftPair d (S.onSector c u) (S.onSector c v) =
      S.scalar (Canonical.LowerClock.shiftPair d u v) := by
  unfold Canonical.LowerClock.shiftPair
  rw [Boson.sectorInner_congr EventuallyEq.rfl (hardShift_cartesian_congr c (raise_commute S d hu))]
  exact sectorInner_motion_cartesian S c v (Canonical.HardShift.raise d u)

end QG.Scalar.Scattering.RadialMotion
