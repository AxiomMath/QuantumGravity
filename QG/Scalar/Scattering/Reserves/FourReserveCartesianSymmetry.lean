import QG.Scalar.Scattering.Reserves.FourReserveCartesianColumns
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation
import QG.Scalar.Scattering.Reserves.ReserveHalfSign

/-! Scalar sign and physical spin rotation of the four-leg Cartesian columns. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles
open Canonical.CellFrame (atSpatial)
open QG.Scalar.Binding
open BindingSourceRotation (spinMix)
open RowSign (weight)
open private restShape_perm transport_perm from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private profileAmplitude profileAmplitude_return from QG.Scalar.Scattering.Reserves.ReserveSpatialEmbedding
open private cartesian_transportedProfile_mul from QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReturn
open private reserveRotateShape reserve_cartesian_rotate_forward reserve_total_rotate
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private reserve_sign_wave from QG.Scalar.Scattering.Reserves.ReserveHalfSign

theorem fourReserveCartesianColumn_screen (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (q : Shell 4) :
    SpinScreened q (cartesian c (transportedProfile (fourProfile c M ϑ j)
      (fourReserveShapeColumn right s odd k)) q) := by
  let p := fourProfile c M ϑ j
  let u := fourReserveShapeColumn right s odd k
  change SpinScreened q (cartesian c (transportedProfile p u) q)
  unfold cartesian
  by_cases h : massShell (c.hbar • q)
  · let z : Shell 4 := c.hbar • q
    let a := profileAmplitude (n := 2) p u (occupationLogMassCoordinates ϑ z)
    have ha : SpinScreened (restShape z) a :=
      spinScreened_const_mul (p.value (total z).2 (logCoordinate ϑ (total z)) : ℂ)
        (fourReserveRestColumn_screen right s odd k (total z).2 (restShape z))
    have he := profileAmplitude_return (n := 2) p u h
    rw [← he]
    apply (spinScreened_smul_momenta_iff c.quantum.ne').mp
    simp only [occupationRadialReturn, div_eq_inv_mul]
    exact spinScreened_const_mul ((jac c z : ℂ)⁻¹) (radialReconstruct_screen h ha)
  · simp only [transportedProfile, ite_eq_right h, zero_div]
    exact fun l _ => Boson.screen_zero (q l)

/-- Simultaneous wave-vector and spin permutations preserve the reconstructed
four-leg wave on the full Cartesian shell. -/
theorem fourReserveCartesianColumn_perm (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (q : Shell 4) (i : Spins 4) (σ : Equiv.Perm (Fin 4)) :
    cartesian c (transportedProfile (fourProfile c M ϑ j) (fourReserveShapeColumn right s odd k))
      (q ∘ σ) (i ∘ σ) =
    cartesian c (transportedProfile (fourProfile c M ϑ j) (fourReserveShapeColumn right s odd k)) q i := by
  let p := fourProfile c M ϑ j
  let u := fourReserveShapeColumn right s odd k
  let z : Shell 4 := c.hbar • q
  have hj : jac c (z ∘ σ) = jac c z := by
    unfold jac
    exact Equiv.prod_comp σ (fun l => Real.sqrt ((2 * Real.pi)^3 * 2 * ‖z l‖ / c.hbar^3))
  change transportedProfile p u (z ∘ σ) (i ∘ σ) / jac c (z ∘ σ) =
    transportedProfile p u z i / jac c z
  rw [hj]
  have hu (Q : Space3) (r : Shell 4) :
      (fun a => u Q (r ∘ σ) (a ∘ σ)) = u Q r :=
    funext fun a => fourReserveRestColumn_perm right s odd k Q r a σ
  simp only [transportedProfile, massShell_perm, total_perm, restShape_perm, transport_perm, hu]

private theorem spinMix_const_mul (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (z : ℂ) (v : Spins n → ℂ) :
    spinMix R (fun i => z * v i) = fun i => z * spinMix R v i := by
  funext i
  unfold spinMix
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem atSpatial_rotate (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (P : Space3) {n : ℕ} (q : Shell n) :
    atSpatial c (R P) (R ∘ q) = R ∘ atSpatial c P q := by
  funext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp [atSpatial, map_sub, map_sum]
  · simp [atSpatial]

/-- The physical scalar reflection acts with the prescribed sign on each
Cartesian four-leg column, including its returning phase. -/
theorem fourReserveCartesianRealColumn_parity (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) (q : Shell 3) (i : Spins 4) :
    weight i * fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q i =
      (if odd then -1 else 1) * fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q i := by
  let p := fourProfile c M ϑ j
  let u := fourReserveShapeColumn right s odd k
  let z := atSpatial c P q
  have hu : (fun Q r a => weight a * u Q r a) =
      fun Q r a => (if odd then -1 else 1) * u Q r a := by
    funext Q r a
    exact fourReserveRestColumn_parity right s odd k Q r a
  have hw := reserve_sign_wave p u z i
  rw [hu, cartesian_transportedProfile_mul] at hw
  change weight i * (Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
    cartesian c (transportedProfile p u) z i)) = (if odd then -1 else 1) *
      (Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
        cartesian c (transportedProfile p u) z i))
  rw [show ∀ a b d e : ℂ, a * (b * (d * e)) = b * (d * (a * e)) from fun a b d e => by ring, hw]
  ring

/-- At fixed physical total, the joint rotation of the free legs and both
spin indices has the declared axial character. -/
theorem fourReserveCartesianRealColumn_rotate (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {P : Space3}
    (hP : (vacancyLorentzRotation A hA).val P = P) (a b : ℝ) (hab : a^2 + b^2 = 1)
    (he : (vacancyLorentzRotation A hA).val (reservePlaneE P) =
      a • reservePlaneE P + b • reservePlaneF P)
    (hf : (vacancyLorentzRotation A hA).val (reservePlaneF P) =
      -b • reservePlaneE P + a • reservePlaneF P) (q : Shell 3) :
    let R := (vacancyLorentzRotation A hA).val
    fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 (R ∘ q) =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) •
        spinMix R (fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q) := by
  let R := (vacancyLorentzRotation A hA).val
  let p := fourProfile c M ϑ j
  let u := fourReserveShapeColumn right s odd k
  let z := atSpatial c P q
  let ζ := ((a : ℂ) + (b : ℂ) * Complex.I) ^ s
  have hz : atSpatial c P (R ∘ q) = R ∘ z := by rw [← hP, atSpatial_rotate]
  have htotal : (total (c.hbar • (R ∘ z))).2 = P := by
    have hsc : c.hbar • (R ∘ z) = R ∘ (c.hbar • z) := by
      funext i
      simp [Pi.smul_apply]
    rw [hsc, reserve_total_rotate]
    change R (total (c.hbar • z)).2 = P
    rw [total_atSpatial, hP]
  have hR (X : Four) : A.L X = (X.1, R X.2) := vacancyLorentzRotation_apply A hA X
  have hu (w : Shell 4) : u P w = fun i => ζ * reserveRotateShape A hA u P w i := by
    have h := fourReserveRestColumn_rotate right s odd k R A hR hP a b hab he hf (R.symm ∘ w)
    have hz' : R ∘ (R.symm ∘ w) = w := funext fun i => R.apply_symm_apply (w i)
    have hp' : R.symm P = P := (congrArg R.symm hP).symm.trans (R.symm_apply_apply P)
    rw [hz'] at h
    funext i
    change u P w i = ζ * transport A.L (R.symm ∘ w) (u (R.symm P) (R.symm ∘ w)) i
    rw [hp']
    exact congrFun h i
  have hrot := reserve_cartesian_rotate_forward A hA p u z
    (fun Q => fourProfile_radial c M ϑ j (R Q) Q (R.norm_map Q))
    (fourReserveCartesianColumn_screen c M ϑ j right s odd k z)
  change spinMix R (cartesian c (transportedProfile p u) z) =
    cartesian c (transportedProfile p (reserveRotateShape A hA u)) (R ∘ z) at hrot
  have hcomp : cartesian c (transportedProfile p u) (R ∘ z) =
      fun i => ζ * cartesian c (transportedProfile p (reserveRotateShape A hA u)) (R ∘ z) i := by
    rw [← funext (cartesian_transportedProfile_mul p (reserveRotateShape A hA u) ζ (R ∘ z))]
    unfold cartesian
    funext i
    simp only [transportedProfile, htotal]
    split_ifs
    · rw [hu]
    · rfl
  funext i
  change Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
      cartesian c (transportedProfile p u) (atSpatial c P (R ∘ q)) i) =
    ζ * spinMix R (fun a => Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
      cartesian c (transportedProfile p u) z a)) i
  rw [hz, hcomp]
  simp only [spinMix_const_mul, hrot]
  ring

end QG.Scalar.Scattering
