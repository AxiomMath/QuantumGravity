import QG.Scalar.Scattering.Reserves.FourReserveRestSymmetry
import QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReal
import QG.Scalar.Scattering.Reserves.ReserveFour

/-! The ordinary four-leg bands in the installed Cartesian reserve profile. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles
open Canonical.CellFrame (fibreInner fibrePair atSpatial)
open private measurable_reserveSpatialEmbedding_component fibreInner_mul
  from QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReal
open private spatialShell_neg cartesian_transportedProfile_mul
  from QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReturn
open private reserve_mate_cartesian from QG.Scalar.Scattering.Reserves.ReserveMate

variable {c : Constants} {M : UpperMesh}

/-- The ordinary four-leg rest field already has the arity of the canonical occupation. -/
def fourReserveShapeColumn (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) : ShapeField 4 :=
  fun P q => (fourReserveRestColumn right s odd k P q).ofLp

theorem fourReserveShapeColumn_support (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) (q : Shell 4) (hq : q ∉ unitShapes 4) :
    fourReserveShapeColumn right s odd k P q = 0 := by
  unfold fourReserveShapeColumn
  rw [fourReserveRestColumn_zero right s odd k P q (fun h => hq h.1)]
  rfl

private theorem measurable_fourReserveShapeColumn (right : Bool) (s : ℤ) (odd : Bool)
    (k : ℕ) (i : Spins 4) :
    Measurable (fun z : Space3 × Shell 4 => fourReserveShapeColumn right s odd k z.1 z.2 i) :=
  (PiLp.continuous_apply 2 (fun _ : Spins 4 => ℂ) i).measurable.comp
    (measurable_fourReserveRestColumn right s odd k)

def fourReserveCartesianColumn (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) : Canonical.CellFrame.Fibre :=
  reserveSpatialFibreColumn (n := 2) (fourProfile c M ϑ j) (fourReserveShapeColumn right s odd k) P

def fourReserveCartesianRealColumn (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) : Canonical.CellFrame.Fibre :=
  fun l q i => Complex.I ^ s * fourReserveCartesianColumn c M ϑ j right s odd k P l q i

/-- In occupation four the representative uses the profile of the installed
reserve, with only the returning phase applied to its rest field. -/
theorem fourReserveCartesianRealColumn_installed (x : Realized c) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) (q : Shell 3) (i : Spins 4) :
    fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q i =
      (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
        cartesian c (transportedProfile (fourReserve x M ϑ j).profile
          (fun Q r a => Complex.I ^ s * fourReserveShapeColumn right s odd k Q r a))
          (atSpatial c P q) i := by
  let p := fourProfile c M ϑ j
  let u := fourReserveShapeColumn right s odd k
  change Complex.I ^ s * ((Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
      cartesian c (transportedProfile p u) (atSpatial c P q) i) =
    (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
      cartesian c (transportedProfile p (fun Q r a => Complex.I ^ s * u Q r a)) (atSpatial c P q) i
  rw [cartesian_transportedProfile_mul]
  ring

theorem measurable_fourReserveCartesianRealColumn (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k l : ℕ) (i : Spins (l+1)) :
    Measurable (fun z : Space3 × Shell l =>
      fourReserveCartesianRealColumn c M ϑ j right s odd k z.1 l z.2 i) := by
  apply measurable_const.mul
  unfold fourReserveCartesianColumn reserveSpatialFibreColumn
  split
  next h =>
    exact measurable_reserveSpatialEmbedding_component _ h _
      (measurable_fourReserveShapeColumn right s odd k) (h ▸ i)
  next => exact measurable_const

theorem fourReserveCartesianRealColumn_cellSupport (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) {l : ℕ} (q : Shell l) (hq : energy c (atSpatial c P q) ∉ M.cell j) :
    fourReserveCartesianRealColumn c M ϑ j right s odd k P l q = 0 := by
  funext i
  have h := reserveSpatialFibreColumn_cellSupport (n := 2) (fourProfile c M ϑ j)
    (fourReserveShapeColumn right s odd k) P q hq
  simp [fourReserveCartesianRealColumn, fourReserveCartesianColumn, h]

private theorem ae_fourReserveCartesianColumn_pairing (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) (left right : Bool) (s t : ℤ) (odd even : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      fibreInner (fourReserveCartesianColumn c M ϑ j left s odd k P)
        (fourReserveCartesianColumn c M ϑ j right t even l P) =
      ∫ q, spinPair (fourReserveShapeColumn left s odd k P q)
        (fourReserveShapeColumn right t even l P q) ∂occupationRestMeasure 2 := by
  have h (k l : ℕ) := ae_reserveSpatialFibreColumn_inner_eq (n := 2) (fourProfile c M ϑ j)
    (rfl : 3 + 1 = 2 + 2) (fourReserveShapeColumn left s odd k)
    (fourReserveShapeColumn right t even l) (measurable_fourReserveShapeColumn left s odd k)
    (measurable_fourReserveShapeColumn right t even l) (fourReserveRestColumn_screen left s odd k)
    (fourReserveRestColumn_screen right t even l)
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr (h k))] with P hP hPe k l
  exact hP k l hPe (fourReserveRestColumn_component_memLp hPe.1 left s odd k)
    (fourReserveRestColumn_component_memLp hPe.1 right t even l)

theorem ae_fourReserveCartesianRealColumn_orthonormal (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      fibreInner (fourReserveCartesianRealColumn c M ϑ j right s odd k P)
        (fourReserveCartesianRealColumn c M ϑ j right s odd l P) = if k = l then 1 else 0 := by
  filter_upwards [ae_fourReserveCartesianColumn_pairing c M ϑ j right right s s odd odd]
    with P hP hPe k l
  unfold fourReserveCartesianRealColumn
  rw [fibreInner_mul, hP hPe k l]
  unfold fourReserveShapeColumn
  rw [fourReserveRestColumn_inner hPe.1 c ϑ right s odd k l]
  simp only [map_zpow₀, Complex.conj_I, ← mul_zpow, neg_mul, ← pow_two, Complex.I_sq, neg_neg,
    one_zpow, one_mul]

theorem ae_fourReserveCartesianRealColumn_cross_inner_zero (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) (s t : ℤ) (odd even : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      fibreInner (fourReserveCartesianRealColumn c M ϑ j false s odd k P)
        (fourReserveCartesianRealColumn c M ϑ j true t even l P) = 0 := by
  filter_upwards [ae_fourReserveCartesianColumn_pairing c M ϑ j false true s t odd even]
    with P hP hPe k l
  unfold fourReserveCartesianRealColumn
  rw [fibreInner_mul, hP hPe k l]
  unfold fourReserveShapeColumn
  rw [fourReserveRestColumn_cross_inner_zero, mul_zero]

theorem ae_fourReserveCartesianRealColumn_memLp (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ, ∀ i : Spins (l+1),
      MemLp (fun q => fourReserveCartesianRealColumn c M ϑ j right s odd k P l q i) 2 volume := by
  have h (k : ℕ) := ae_reserveSpatialFibreColumn_squareIntegrable (n := 2) (fourProfile c M ϑ j)
    (rfl : 3 + 1 = 2 + 2) (fourReserveShapeColumn right s odd k)
    (measurable_fourReserveShapeColumn right s odd k) (fourReserveRestColumn_screen right s odd k)
  filter_upwards [ae_all_iff.mpr h] with P hP hPe k l i
  exact ((hP k hPe (fourReserveRestColumn_component_memLp hPe.1 right s odd k)).1 l i).const_smul (Complex.I ^ s)

private theorem fourReserveCartesianColumn_return (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3)
    (l : ℕ) (q : Shell l) (i : Spins (l+1)) :
    conj (fourReserveCartesianColumn c M ϑ j right s odd k (-P) l (-q) i) =
      (-1 : ℂ) ^ s * fourReserveCartesianColumn c M ϑ j right s odd k P l q i := by
  let p := fourProfile c M ϑ j
  let u := fourReserveShapeColumn right s odd k
  have hp (Q : Space3) : p.value (-Q) = p.value Q := fourProfile_radial c M ϑ j (-Q) Q (norm_neg Q)
  have hu : (fun Q r a => conj (u (-Q) (-r) a)) = fun Q r a => (-1 : ℂ) ^ s * u Q r a := by
    funext Q r a
    unfold u fourReserveShapeColumn
    simp only [fourReserveRestColumn_return, map_mul, map_zpow₀, map_neg, map_one, Complex.conj_conj]
  by_cases hl : l+1 = 2+2
  · let z := spatialShell c P hl q
    let a : Spins (2+2) := hl ▸ i
    have he := congrFun (congrFun (reserve_mate_cartesian p hp u) z) a
    change conj (cartesian c (transportedProfile p u) (-z) a) =
      cartesian c (transportedProfile p (fun Q r b => conj (u (-Q) (-r) b))) z a at he
    rw [hu, cartesian_transportedProfile_mul] at he
    simp only [fourReserveCartesianColumn, reserveSpatialFibreColumn, dite_eq_left hl,
      reserveSpatialEmbedding, spatialShell_neg, map_mul, Complex.conj_ofReal]
    change _ * conj (cartesian c (transportedProfile p u) (-z) a) =
      (-1 : ℂ) ^ s * (_ * cartesian c (transportedProfile p u) z a)
    rw [he, ← mul_assoc, mul_comm _ ((-1 : ℂ) ^ s), mul_assoc]
  · simp [fourReserveCartesianColumn, reserveSpatialFibreColumn, hl]

theorem fourReserveCartesianRealColumn_return (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3)
    (l : ℕ) (q : Shell l) (i : Spins (l+1)) :
    conj (fourReserveCartesianRealColumn c M ϑ j right s odd k (-P) l (-q) i) =
      fourReserveCartesianRealColumn c M ϑ j right s odd k P l q i := by
  simp only [fourReserveCartesianRealColumn, map_mul, map_zpow₀, Complex.conj_I,
    fourReserveCartesianColumn_return, ← mul_assoc, ← mul_zpow, mul_neg, mul_one, neg_neg]

end QG.Scalar.Scattering
