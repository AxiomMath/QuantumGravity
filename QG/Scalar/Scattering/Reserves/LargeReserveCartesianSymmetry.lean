import QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry
import QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReal

/-! Physical spin rotation and scalar sign of the large-count Cartesian reserve columns. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles
open Canonical.CellFrame (atSpatial)
open QG.Scalar.Binding
open BindingSourceRotation (spinMix)
open RowSign (weight)
open private profileAmplitude profileAmplitude_return from QG.Scalar.Scattering.Reserves.ReserveSpatialEmbedding
open private cartesian_transportedProfile_mul from QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReturn
open private reserveRotateShape reserve_cartesian_rotate_forward reserve_total_rotate
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private reserve_sign_wave from QG.Scalar.Scattering.Reserves.ReserveHalfSign
open private spinMix_const_mul atSpatial_rotate from QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry
open private reserveOccupationShell reserveOccupationSpin reserveHalfOccupationColumn_screen
  from QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns
open private reserveShellCongr from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity

local notation "legs[" m "]" => 2 + (m + 1)

variable {c : Constants} {M : UpperMesh}

private theorem reserveTransport_relabel {a b : ℕ} (h : a = b) (A : Lorentz) (q : Shell a)
    (u : Spins b → ℂ) (i : Spins a) :
    transport A.L (reserveShellCongr h q) u (Equiv.cast (congrArg Spins h) i) =
      transport A.L q (fun σ => u (Equiv.cast (congrArg Spins h) σ)) i := by
  subst b
  rfl

private theorem reserveRotate_relabel {a b : ℕ} (h : a = b) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (q : Shell a) : reserveShellCongr h (R ∘ q) = R ∘ reserveShellCongr h q := by
  subst b
  rfl

private theorem reserveWeight_relabel {a b : ℕ} (h : a = b) (i : Spins a) :
    reserveScalarSign (Equiv.cast (congrArg Spins h) i) = weight i := by
  subst b
  rfl

private theorem reserveHalfOccupationColumn_parity (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    {P : Space3} (hE : eligible c M j P) (q : Shell (2+(m+2))) (i : Spins (2+(m+2))) :
    weight i * reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P q i =
      (if odd then -1 else 1) * reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P q i := by
  have h := (reserveHalfAxialColumn_properties (c := c) C ϑ j m hfloor right s odd k P hE).2.2.2.1
    (reserveOccupationShell m q) (reserveOccupationSpin m i)
  rw [show reserveScalarSign (reserveOccupationSpin m i) = weight i from reserveWeight_relabel (by omega : 2+(m+2) = m+4) i] at h
  exact h

private theorem reserveHalfOccupationColumn_rotate (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    {P : Space3} (hE : eligible c M j P) (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ x : Four, A.L x = (x.1, R x.2)) (hR : R P = P) (a b : ℝ) (hab : a^2 + b^2 = 1)
    (he : R (reservePlaneE P) = a • reservePlaneE P + b • reservePlaneF P)
    (hf : R (reservePlaneF P) = -b • reservePlaneE P + a • reservePlaneF P)
    (q : Shell (2+(m+2))) :
    reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P (R ∘ q) =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) • transport A.L q
        (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P q) := by
  have h := (reserveHalfAxialColumn_properties (c := c) C ϑ j m hfloor right s odd k P hE).2.2.2.2
    R A hA hR a b hab he hf (reserveOccupationShell m q)
  funext i
  have hi := congrFun h (reserveOccupationSpin m i)
  unfold reserveHalfOccupationColumn
  simpa only [reserveOccupationShell, reserveOccupationSpin, reserveRotate_relabel,
    reserveTransport_relabel, Pi.smul_apply, smul_eq_mul] using hi

private theorem reserveHalfCartesianColumn_screen (C : Blocks M) (ϑ : Cutoff)
    (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (q : Shell (2+(m+2))) :
    SpinScreened q (cartesian c (transportedProfile (largeProfile c M ϑ j m)
      (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k)) q) := by
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k
  change SpinScreened q (cartesian c (transportedProfile p u) q)
  unfold cartesian
  by_cases h : massShell (c.hbar • q)
  · let z : Shell (2+(m+2)) := c.hbar • q
    let a := profileAmplitude (n := m+2) p u (occupationLogMassCoordinates ϑ z)
    have ha : SpinScreened (restShape z) a :=
      spinScreened_const_mul (p.value (total z).2 (logCoordinate ϑ (total z)) : ℂ)
        (reserveHalfOccupationColumn_screen C ϑ j m right s odd k (total z).2 (restShape z))
    have he := profileAmplitude_return (n := m+2) p u h
    rw [← he]
    apply (spinScreened_smul_momenta_iff c.quantum.ne').mp
    simp only [occupationRadialReturn, div_eq_inv_mul]
    exact spinScreened_const_mul ((jac c z : ℂ)⁻¹) (radialReconstruct_screen h ha)
  · simp only [transportedProfile, ite_eq_right h, zero_div]
    exact fun l _ => Boson.screen_zero (q l)

private theorem reserveHalfCartesianRealColumn_at (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) (q : Shell legs[m])
    (i : Spins (legs[m]+1)) :
    reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q i =
      Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
        cartesian c (transportedProfile (largeProfile c M ϑ j m)
          (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k)) (atSpatial c P q) i) := by
  simp only [reserveHalfCartesianRealColumn, reserveHalfCartesianColumn, reserveSpatialFibreColumn,
    dite_eq_left (show legs[m]+1 = 2+(m+2) from rfl), reserveSpatialEmbedding, spatialShell]

set_option maxHeartbeats 400000 in
/-- The physical scalar reflection acts with the prescribed sign on each
Cartesian large-count reserve column, including its returning phase. -/
theorem reserveHalfCartesianRealColumn_parity (C : Blocks M) (ϑ : Cutoff)
    (j m : ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) (hE : eligible c M j P)
    (q : Shell legs[m]) (i : Spins (2+(m+2))) :
    weight i * reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q i =
      (if odd then -1 else 1) * reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q i := by
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k
  let z := atSpatial c P q
  have htotal : (total (c.hbar • z)).2 = P := total_atSpatial c P q
  have hw := reserve_sign_wave p u z i
  have hloc : cartesian c (transportedProfile p (fun Q r a => weight a * u Q r a)) z i =
      (if odd then -1 else 1) * cartesian c (transportedProfile p u) z i := by
    rw [← cartesian_transportedProfile_mul p u _ z i]
    unfold cartesian
    by_cases hp : massShell (c.hbar • z)
    · simp only [transportedProfile, ite_eq_left hp, htotal]
      rw [show (fun a => weight a * u P (restShape (c.hbar • z)) a) =
        fun a => (if odd then -1 else 1) * u P (restShape (c.hbar • z)) a from
          funext (reserveHalfOccupationColumn_parity C ϑ j m hfloor right s odd k hE _)]
    · simp only [transportedProfile, ite_eq_right hp]
  rw [hloc] at hw
  rw [reserveHalfCartesianRealColumn_at]
  change weight i * (Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
    cartesian c (transportedProfile p u) z i)) = (if odd then -1 else 1) *
      (Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
        cartesian c (transportedProfile p u) z i))
  rw [show ∀ a b d e : ℂ, a * (b * (d * e)) = b * (d * (a * e)) from fun a b d e => by ring, hw]
  ring

private theorem rotateColumn_coefficients (p a d v : ℂ) :
    p * (d * (a * v)) = a * (p * (d * v)) := by ring

private theorem rotateProfileCartesian {n j : ℕ} {ϑ : Cutoff}
    (p : Profile c M ϑ j) (u : ShapeField (n+1))
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {P : Space3}
    (hP : (vacancyLorentzRotation A hA).val P = P)
    (hp : ∀ Q, p.value ((vacancyLorentzRotation A hA).val Q) = p.value Q)
    (ζ : ℂ) (q : Shell n)
    (hs : SpinScreened (atSpatial c P q) (cartesian c (transportedProfile p u) (atSpatial c P q)))
    (hphase : ∀ w : Shell (n+1), u P w = ζ • reserveRotateShape A hA u P w) :
    let R := (vacancyLorentzRotation A hA).val
    cartesian c (transportedProfile p u) (atSpatial c P (R ∘ q)) =
      ζ • spinMix R (cartesian c (transportedProfile p u) (atSpatial c P q)) := by
  let R := (vacancyLorentzRotation A hA).val
  let z := atSpatial c P q
  have hz : atSpatial c P (R ∘ q) = R ∘ z := by rw [← hP, atSpatial_rotate]
  have htotal : (total (c.hbar • (R ∘ z))).2 = P := by
    have hsc : c.hbar • (R ∘ z) = R ∘ (c.hbar • z) := by
      funext i
      simp [Pi.smul_apply]
    rw [hsc, reserve_total_rotate]
    change R (total (c.hbar • z)).2 = P
    rw [total_atSpatial, hP]
  have hrot := reserve_cartesian_rotate_forward A hA p u z hp hs
  change spinMix R (cartesian c (transportedProfile p u) z) =
    cartesian c (transportedProfile p (reserveRotateShape A hA u)) (R ∘ z) at hrot
  change cartesian c (transportedProfile p u) (atSpatial c P (R ∘ q)) =
    ζ • spinMix R (cartesian c (transportedProfile p u) z)
  rw [hz, hrot]
  funext i
  change cartesian c (transportedProfile p u) (R ∘ z) i =
    ζ * cartesian c (transportedProfile p (reserveRotateShape A hA u)) (R ∘ z) i
  rw [← cartesian_transportedProfile_mul p (reserveRotateShape A hA u) ζ (R ∘ z) i]
  unfold cartesian
  simp only [transportedProfile, htotal]
  split_ifs
  · rw [hphase]
    rfl
  · rfl

set_option maxHeartbeats 500000 in
/-- At fixed physical total, the joint rotation of the free legs and both
spin indices has the declared axial character. -/
theorem reserveHalfCartesianRealColumn_rotate (C : Blocks M) (ϑ : Cutoff)
    (j m : ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {P : Space3}
    (hP : (vacancyLorentzRotation A hA).val P = P) (hE : eligible c M j P) (a b : ℝ) (hab : a^2 + b^2 = 1)
    (he : (vacancyLorentzRotation A hA).val (reservePlaneE P) =
      a • reservePlaneE P + b • reservePlaneF P)
    (hf : (vacancyLorentzRotation A hA).val (reservePlaneF P) =
      -b • reservePlaneE P + a • reservePlaneF P) (q : Shell legs[m]) :
    let R := (vacancyLorentzRotation A hA).val
    reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] (R ∘ q) =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) •
        spinMix R (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q) := by
  let R := (vacancyLorentzRotation A hA).val
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k
  let z := atSpatial c P q
  let ζ := ((a : ℂ) + (b : ℂ) * Complex.I) ^ s
  have hR (X : Four) : A.L X = (X.1, R X.2) := vacancyLorentzRotation_apply A hA X
  have hu (w : Shell (2+(m+2))) : u P w = fun i => ζ * reserveRotateShape A hA u P w i := by
    have h := reserveHalfOccupationColumn_rotate C ϑ j m hfloor right s odd k hE R A hR hP a b hab he hf (R.symm ∘ w)
    have hz' : R ∘ (R.symm ∘ w) = w := funext fun i => R.apply_symm_apply (w i)
    have hp' : R.symm P = P := (congrArg R.symm hP).symm.trans (R.symm_apply_apply P)
    rw [hz'] at h
    funext i
    change u P w i = ζ * transport A.L (R.symm ∘ w) (u (R.symm P) (R.symm ∘ w)) i
    rw [hp']
    exact congrFun h i
  have hphase (w : Shell (2+(m+2))) : u P w = ζ • reserveRotateShape A hA u P w := hu w
  have hrot := rotateProfileCartesian p u A hA hP
    (fun Q => largeProfile_radial c M ϑ j m (R Q) Q (R.norm_map Q)) ζ q
    (reserveHalfCartesianColumn_screen C ϑ j m right s odd k z) hphase
  change cartesian c (transportedProfile p u) (atSpatial c P (R ∘ q)) =
    ζ • spinMix R (cartesian c (transportedProfile p u) z) at hrot
  let γ := (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ)
  change reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] (R ∘ q) =
    ζ • spinMix R (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q)
  have hcol : reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q =
      fun i => Complex.I ^ s * (γ * cartesian c (transportedProfile p u) z i) :=
    funext (reserveHalfCartesianRealColumn_at C ϑ j m right s odd k P q)
  rw [hcol]
  funext i
  simp only [reserveHalfCartesianRealColumn_at, Pi.smul_apply, smul_eq_mul]
  change Complex.I ^ s * (γ * cartesian c (transportedProfile p u) (atSpatial c P (R ∘ q)) i) =
    ζ * spinMix R (fun a => Complex.I ^ s * (γ * cartesian c (transportedProfile p u) z a)) i
  rw [hrot, spinMix_const_mul, spinMix_const_mul]
  exact rotateColumn_coefficients _ _ _ _


end QG.Scalar.Scattering
