import QG.Scalar.Scattering.Reserves.ReserveHalfReturningColumn
import QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns
import QG.Scalar.Scattering.Reserves.ReserveMate

/-! Returning conjugation on the normalized Cartesian reserve fibres. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles
open Canonical.CellFrame (atSpatial)
open private reserveOccupationShell reserveOccupationSpin from QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns
open private reserveShellCongr from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity
open private reserve_mate_cartesian from QG.Scalar.Scattering.Reserves.ReserveMate
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

private theorem reserveHalfOccupationColumn_conj_neg {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool)
    (l : ℕ) (P : Space3) (q : Shell (2+(m+2))) (i : Spins (2+(m+2))) :
    conj (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l (-P) (-q) i) =
      (-1 : ℂ) ^ s * reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l P q i := by
  have congr_neg {a b : ℕ} (h : a = b) (q : Shell a) :
      reserveShellCongr h (-q) = -reserveShellCongr h q := by
    subst b
    rfl
  unfold reserveHalfOccupationColumn reserveOccupationShell
  rw [congr_neg, reserveHalfAxialColumn_return]
  simp only [map_mul, map_zpow₀, map_neg, map_one, Complex.conj_conj]

private theorem spatialShell_neg (c : Constants) (P : Space3) {n k : ℕ}
    (h : k+1 = 2+n) (q : Shell k) : spatialShell c (-P) h (-q) = -spatialShell c P h q := by
  unfold spatialShell
  generalize 2+n = b at h ⊢
  subst b
  funext i
  refine Fin.lastCases ?_ (fun r => ?_) i
  · simp [atSpatial, smul_neg, sub_eq_add_neg, add_comm]
  · simp [atSpatial]

private theorem cartesian_transportedProfile_mul {c : Constants} {M : UpperMesh}
    {ϑ : Cutoff} {j n : ℕ} (p : Profile c M ϑ j) (u : ShapeField n) (d : ℂ)
    (k : Shell n) (i : Spins n) :
    cartesian c (transportedProfile p (fun P q a => d * u P q a)) k i =
      d * cartesian c (transportedProfile p u) k i := by
  by_cases h : massShell (c.hbar • k)
  · simp only [cartesian, transportedProfile, ite_eq_left h, transport_const_mul, mul_div_assoc]
    ring
  · simp [cartesian, transportedProfile, h]

/-- Returning conjugation multiplies each normalized Cartesian column by
the real sign `(-1)^s` of its axial character. The identity is pointwise
in the free wave vectors and every spin, including all unoccupied shells. -/
theorem reserveHalfCartesianColumn_return {c : Constants} {M : UpperMesh}
    (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool)
    (l : ℕ) (P : Space3) (k : ℕ) (q : Shell k) (i : Spins (k+1)) :
    conj (reserveHalfCartesianColumn (c := c) C ϑ j m right s odd l (-P) k (-q) i) =
      (-1 : ℂ) ^ s * reserveHalfCartesianColumn (c := c) C ϑ j m right s odd l P k q i := by
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l
  have hradial (Q : Space3) : p.value (-Q) = p.value Q :=
    largeProfile_radial c M ϑ j m (-Q) Q (norm_neg Q)
  have hu : (fun Q r a => conj (u (-Q) (-r) a)) = fun Q r a => (-1 : ℂ) ^ s * u Q r a :=
    funext fun Q => funext fun r => funext fun a =>
      reserveHalfOccupationColumn_conj_neg C ϑ j m right s odd l Q r a
  by_cases hk : k+1 = 2+(m+2)
  · let z := spatialShell c P hk q
    let a : Spins (2+(m+2)) := hk ▸ i
    have he := congrFun (congrFun (reserve_mate_cartesian p hradial u) z) a
    change conj (cartesian c (transportedProfile p u) (-z) a) =
      cartesian c (transportedProfile p (fun Q r b => conj (u (-Q) (-r) b))) z a at he
    rw [hu, cartesian_transportedProfile_mul] at he
    simp only [reserveHalfCartesianColumn, reserveSpatialFibreColumn, dite_eq_left hk,
      reserveSpatialEmbedding, spatialShell_neg, map_mul, Complex.conj_ofReal]
    change _ * conj (cartesian c (transportedProfile p u) (-z) a) =
      (-1 : ℂ) ^ s * (_ * cartesian c (transportedProfile p u) z a)
    rw [he, ← mul_assoc, mul_comm _ ((-1 : ℂ) ^ s), mul_assoc]
  · simp [reserveHalfCartesianColumn, reserveSpatialFibreColumn, hk]

end QG.Scalar.Scattering
