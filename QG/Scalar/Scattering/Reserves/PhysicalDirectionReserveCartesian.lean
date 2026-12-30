import QG.Scalar.Scattering.Reserves.PhysicalDirectionReserveRest
import QG.Scalar.Scattering.Reserves.LargeReserveCartesianSymmetry

/-! Rotate the actual phased Cartesian columns between physical momentum
fibres using the rest-column covariance and the radial profiles. -/

noncomputable section
open QG.ScalarModel QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open QG.Canonical.LogMass QG.Canonical.CellReserve QG.Canonical.RadialDelay CellProfiles
open QG.Canonical.CellFrame (atSpatial)
open BindingSourceRotation (spinMix)
open private reserveRotateShape reserve_cartesian_rotate_forward reserve_total_rotate
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private spinMix_const_mul atSpatial_rotate from QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry
open private reserveOccupationShell reserveOccupationSpin from QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns
open private reserveRotate_relabel reserveTransport_relabel reserveHalfCartesianColumn_screen
  reserveHalfCartesianRealColumn_at from QG.Scalar.Scattering.Reserves.LargeReserveCartesianSymmetry

local notation "legs[" m "]" => 2 + (m + 1)

private theorem reserveCartesian_direction_rotate {c : Constants} {M : UpperMesh} {ϑ : Cutoff}
    {n j : ℕ} (p : Profile c M ϑ j) (u : ShapeField (n+1))
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (P : Space3) (q : Shell n)
    (hProfile : ∀ Q, p.value ((vacancyLorentzRotation A hA).val Q) = p.value Q)
    (hScreen : SpinScreened (atSpatial c P q) (cartesian c (transportedProfile p u) (atSpatial c P q)))
    (hRest : ∀ w : Shell (n+1),
      let R := (vacancyLorentzRotation A hA).val
      u (R P) (R ∘ w) = transport A.L w (u P w)) :
    let R := (vacancyLorentzRotation A hA).val
    cartesian c (transportedProfile p u) (atSpatial c (R P) (R ∘ q)) =
      spinMix R (cartesian c (transportedProfile p u) (atSpatial c P q)) := by
  let R := (vacancyLorentzRotation A hA).val
  let z := atSpatial c P q
  have hz : atSpatial c (R P) (R ∘ q) = R ∘ z := atSpatial_rotate c R P q
  have hTotal : (total (c.hbar • (R ∘ z))).2 = R P := by
    have hScale : c.hbar • (R ∘ z) = R ∘ (c.hbar • z) := by
      funext i
      simp [Pi.smul_apply]
    rw [hScale, reserve_total_rotate]
    change R (total (c.hbar • z)).2 = R P
    rw [total_atSpatial]
  have hShape (w : Shell (n+1)) : u (R P) w = reserveRotateShape A hA u (R P) w := by
    have hw := hRest (R.symm ∘ w)
    change u (R P) (R ∘ (R.symm ∘ w)) = _ at hw
    rw [show R ∘ (R.symm ∘ w) = w from funext fun i => R.apply_symm_apply (w i)] at hw
    change u (R P) w = transport A.L (R.symm ∘ w) (u (R.symm (R P)) (R.symm ∘ w))
    rw [R.symm_apply_apply]
    exact hw
  have hRot := reserve_cartesian_rotate_forward A hA p u z hProfile hScreen
  change spinMix R (cartesian c (transportedProfile p u) z) =
    cartesian c (transportedProfile p (reserveRotateShape A hA u)) (R ∘ z) at hRot
  change cartesian c (transportedProfile p u) (atSpatial c (R P) (R ∘ q)) =
    spinMix R (cartesian c (transportedProfile p u) z)
  rw [hz, hRot]
  unfold cartesian
  funext i
  simp only [transportedProfile, hTotal]
  split_ifs
  · rw [hShape]
  · rfl

private theorem reserveHalfOccupationColumn_direction_rotate {c : Constants} {M : UpperMesh} (C : Blocks M)
    (ϑ : Cutoff) (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz) (hA : ∀ x : Four, A.L x = (x.1, R x.2))
    (P : Space3) (he : R (reservePlaneE P) = reservePlaneE (R P))
    (hf : R (reservePlaneF P) = reservePlaneF (R P)) (q : Shell (2+(m+2))) :
    reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k (R P) (R ∘ q) =
      transport A.L q (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P q) := by
  funext i
  have h := congrFun (reserveHalfAxialColumn_direction_rotate (c := c) C ϑ j m right s odd k R A hA P he hf
    (reserveOccupationShell m q)) (reserveOccupationSpin m i)
  unfold reserveHalfOccupationColumn
  simpa only [reserveOccupationShell, reserveOccupationSpin, reserveRotate_relabel, reserveTransport_relabel] using h

/-- The actual four-particle Cartesian column, with its returning phase,
rotates exactly when the two transverse axes are carried with it. -/
theorem fourReserveCartesianRealColumn_direction_rotate (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (P : Space3)
    (he : let R := (vacancyLorentzRotation A hA).val; R (reservePlaneE P) = reservePlaneE (R P))
    (hf : let R := (vacancyLorentzRotation A hA).val; R (reservePlaneF P) = reservePlaneF (R P))
    (q : Shell 3) :
    let R := (vacancyLorentzRotation A hA).val
    fourReserveCartesianRealColumn c M ϑ j right s odd k (R P) 3 (R ∘ q) =
      spinMix R (fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q) := by
  let R := (vacancyLorentzRotation A hA).val
  let p := fourProfile c M ϑ j
  let u := fourReserveShapeColumn right s odd k
  have hA' (w : Four) : A.L w = (w.1, R w.2) := vacancyLorentzRotation_apply A hA w
  have hRest (w : Shell 4) : u (R P) (R ∘ w) = transport A.L w (u P w) :=
    fourReserveRestColumn_direction_rotate right s odd k R A hA' P he hf w
  have h := reserveCartesian_direction_rotate p u A hA P q
    (fun Q => fourProfile_radial c M ϑ j (R Q) Q (R.norm_map Q))
    (fourReserveCartesianColumn_screen c M ϑ j right s odd k (atSpatial c P q)) hRest
  change cartesian c (transportedProfile p u) (atSpatial c (R P) (R ∘ q)) =
    spinMix R (cartesian c (transportedProfile p u) (atSpatial c P q)) at h
  let γ := (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ)
  change (fun i => Complex.I ^ s * (γ * cartesian c (transportedProfile p u) (atSpatial c (R P) (R ∘ q)) i)) =
    spinMix R (fun i => Complex.I ^ s * (γ * cartesian c (transportedProfile p u) (atSpatial c P q) i))
  rw [h, spinMix_const_mul, spinMix_const_mul]

/-- The same exact Cartesian transport at each large count, on both
reserve halves and with the same returning phase. -/
theorem reserveHalfCartesianRealColumn_direction_rotate {c : Constants} {M : UpperMesh} (C : Blocks M)
    (ϑ : Cutoff) (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (P : Space3)
    (he : let R := (vacancyLorentzRotation A hA).val; R (reservePlaneE P) = reservePlaneE (R P))
    (hf : let R := (vacancyLorentzRotation A hA).val; R (reservePlaneF P) = reservePlaneF (R P))
    (q : Shell legs[m]) :
    let R := (vacancyLorentzRotation A hA).val
    reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k (R P) legs[m] (R ∘ q) =
      spinMix R (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q) := by
  let R := (vacancyLorentzRotation A hA).val
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k
  have hA' (w : Four) : A.L w = (w.1, R w.2) := vacancyLorentzRotation_apply A hA w
  have hRest (w : Shell (legs[m]+1)) : u (R P) (R ∘ w) = transport A.L w (u P w) :=
    reserveHalfOccupationColumn_direction_rotate (c := c) C ϑ j m right s odd k R A hA' P he hf w
  have h := reserveCartesian_direction_rotate p u A hA P q
    (fun Q => largeProfile_radial c M ϑ j m (R Q) Q (R.norm_map Q))
    (reserveHalfCartesianColumn_screen (c := c) C ϑ j m right s odd k (atSpatial c P q)) hRest
  change cartesian c (transportedProfile p u) (atSpatial c (R P) (R ∘ q)) =
    spinMix R (cartesian c (transportedProfile p u) (atSpatial c P q)) at h
  let γ := (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ)
  change reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k (R P) legs[m] (R ∘ q) =
    spinMix R (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q)
  rw [funext (reserveHalfCartesianRealColumn_at (c := c) C ϑ j m right s odd k (R P) (R ∘ q)),
    funext (reserveHalfCartesianRealColumn_at (c := c) C ϑ j m right s odd k P q)]
  change (fun i => Complex.I ^ s * (γ * cartesian c (transportedProfile p u) (atSpatial c (R P) (R ∘ q)) i)) =
    spinMix R (fun i => Complex.I ^ s * (γ * cartesian c (transportedProfile p u) (atSpatial c P q) i))
  rw [h, spinMix_const_mul, spinMix_const_mul]

end QG.Scalar.Scattering
