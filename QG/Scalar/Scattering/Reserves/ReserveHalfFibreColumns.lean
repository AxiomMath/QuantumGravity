import QG.Scalar.Scattering.Reserves.ReserveHalfMeasurableColumns
import QG.Scalar.Scattering.Reserves.ReserveSpatialPair
import QG.Scalar.Scattering.Reserves.ReserveCellFibreRegularity

/-! The explicit Borel rest columns in the canonical Cartesian fibres. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles
open Canonical.CellFrame (fibreInner)
open private reserveShellCongr from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity
open private reserveJointBandMass from QG.Scalar.Scattering.Reserves.ReserveHalfMeasurableColumns

variable {c : Constants} {M : UpperMesh} {j m l : ℕ}

private def reserveOccupationShell (m : ℕ) : Shell (2+(m+2)) ≃ᵐ Shell (m+4) :=
  reserveShellCongr (by omega)

private def reserveOccupationSpin (m : ℕ) : Spins (2+(m+2)) ≃ Spins (m+4) :=
  Equiv.cast (by congr 1; omega)

private theorem reserveOccupationShell_measurePreserving (m : ℕ) :
    MeasurePreserving (reserveOccupationShell m) (occupationRestMeasure (m+2)) (reserveAxialMeasure m) :=
  ⟨(reserveOccupationShell m).measurable, rfl⟩

private theorem reserveOccupation_screen {a b : ℕ} (h : a = b) (q : Shell a) (w : Spins b → ℂ)
    (hw : SpinScreened (reserveShellCongr h q) w) :
    SpinScreened q (fun i => w (Equiv.cast (congrArg Spins h) i)) := by
  subst b
  exact hw

/-- The same rest column with the occupation order of the log-mass product. -/
def reserveHalfOccupationColumn (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool)
    (s : ℤ) (odd : Bool) (l : ℕ) : ShapeField (2+(m+2)) :=
  fun P q i => (reserveHalfAxialColumn (c := c) C ϑ j m right s odd l P (reserveOccupationShell m q)).ofLp
    (reserveOccupationSpin m i)

/-- The concrete reserve column in the actual Cartesian spatial fibre. -/
def reserveHalfCartesianColumn (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool)
    (s : ℤ) (odd : Bool) (l : ℕ) (P : Space3) : Canonical.CellFrame.Fibre :=
  reserveSpatialFibreColumn (largeProfile c M ϑ j m) (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l) P

set_option maxHeartbeats 600000 in
private theorem reserveHalfOccupationColumn_measurable (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (l : ℕ) (i : Spins (2+(m+2))) :
    Measurable (fun z : Space3 × Shell (2+(m+2)) =>
      reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l z.1 z.2 i) := by
  let k := reserveOccupationSpin m i
  let eval (u : ReserveSpinSpace (m+4)) := u.ofLp k
  let e := reserveOccupationShell m
  let I (z : Space3 × Shell (2+(m+2))) : Space3 × Shell (m+4) := (z.1, e z.2)
  let W (z : Space3 × Shell (m+4)) := reserveHalfAxialColumn (c := c) C ϑ j m right s odd l z.1 z.2
  have he : Measurable eval := (PiLp.continuous_apply 2 (fun _ : Spins (m+4) => ℂ) k).measurable
  have hI : Measurable I := measurable_fst.prodMk (e.measurable.comp measurable_snd)
  have hW : Measurable W := measurable_reserveHalfAxialColumn (c := c) C ϑ j m right s odd l
  change Measurable (eval ∘ W ∘ I)
  exact he.comp (hW.comp hI)

private theorem reserveHalfAxialColumn_screen_all (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (l : ℕ) (P : Space3) (q : Shell (m+4)) :
    SpinScreened q (reserveHalfAxialColumn (c := c) C ϑ j m right s odd l P q).ofLp := by
  let D := reserveAxialInterval (reserveHalfBandIndex right l)
  let a := (Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D P))⁻¹
  exact spinScreened_const_mul (a : ℂ) (reserveAxialColumn_screen (c := c) (ϑ := ϑ) (j := j) (m := m)
    C P (reservePlaneE P) (reservePlaneF P) D s odd q)

private theorem reserveHalfOccupationColumn_screen (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (l : ℕ) (P : Space3) (q : Shell (2+(m+2))) :
    SpinScreened q (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l P q) :=
  reserveOccupation_screen (by omega) q _ (reserveHalfAxialColumn_screen_all C ϑ j m right s odd l P _)

private theorem reserveHalfOccupationColumn_memLp (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool)
    (l : ℕ) (P : Space3) (hP : eligible c M j P) (i : Spins (2+(m+2))) :
    MemLp (fun q => reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l P q i) 2
      (occupationRestMeasure (m+2)) := by
  obtain ⟨v,_,hv⟩ := reserveHalfAxialColumn_orthonormal C ϑ j m hfloor right s odd P hP
  have hV := (Lp.memLp (v l)).ae_eq (hv l)
  let L : ReserveSpinSpace (m+4) →L[ℂ] ℂ := PiLp.proj 2 (fun _ => ℂ) (reserveOccupationSpin m i)
  exact (L.comp_memLp' hV).comp_measurePreserving (reserveOccupationShell_measurePreserving m)

private theorem reserveHalfOccupationColumn_inner (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool)
    (k l : ℕ) (P : Space3) (hP : eligible c M j P) :
    (∫ q, spinPair (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P q)
      (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l P q) ∂occupationRestMeasure (m+2)) =
      if k = l then 1 else 0 := by
  let u (i : ℕ) := reserveHalfAxialColumn (c := c) C ϑ j m right s odd i P
  obtain ⟨v, hv, hr⟩ := reserveHalfAxialColumn_orthonormal C ϑ j m hfloor right s odd P hP
  have hinner := orthonormal_iff_ite.mp hv k l
  rw [L2.inner_def] at hinner
  rw [← hinner]
  let G (q : Shell (m+4)) := spinPair (u k q).ofLp (u l q).ofLp
  have hG (q : Shell (2+(m+2))) : spinPair
      (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P q)
      (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd l P q) = G (reserveOccupationShell m q) := by
    unfold spinPair reserveHalfOccupationColumn G
    exact Fintype.sum_equiv (reserveOccupationSpin m) _ _ (fun _ => rfl)
  simp_rw [hG]
  rw [← integral_map_equiv (reserveOccupationShell m) G]
  change (∫ q, G q ∂reserveAxialMeasure m) = _
  apply integral_congr_ae
  filter_upwards [hr k, hr l] with q hk hl
  rw [hk, hl]
  simp only [G, u, spinPair, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Each prescribed axial character and scalar parity yields an infinite
orthonormal Cartesian sequence in its real physical reserve half. -/
theorem ae_reserveHalfCartesianColumn_orthonormal (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      fibreInner (reserveHalfCartesianColumn (c := c) C ϑ j m right s odd k P)
        (reserveHalfCartesianColumn (c := c) C ϑ j m right s odd l P) = if k = l then 1 else 0 := by
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd
  have h (k l : ℕ) := ae_reserveSpatialFibreColumn_inner_eq p (by omega : (m+3)+1 = 2+(m+2)) (u k) (u l)
    (reserveHalfOccupationColumn_measurable C ϑ j m right s odd k)
    (reserveHalfOccupationColumn_measurable C ϑ j m right s odd l)
    (reserveHalfOccupationColumn_screen C ϑ j m right s odd k)
    (reserveHalfOccupationColumn_screen C ϑ j m right s odd l)
  have he := ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr (h k))
  filter_upwards [he] with P hP hPe k l
  have hLp (i : ℕ) := reserveHalfOccupationColumn_memLp C ϑ j m hfloor right s odd i P hPe
  exact (hP k l hPe (hLp k) (hLp l)).trans (reserveHalfOccupationColumn_inner C ϑ j m hfloor right s odd k l P hPe)

/-- Every column in either half lies in its chosen upper cell. -/
theorem reserveHalfCartesianColumn_cellSupport (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) (q : Shell l)
    (hq : energy c (Canonical.CellFrame.atSpatial c P q) ∉ M.cell j) :
    reserveHalfCartesianColumn (c := c) C ϑ j m right s odd k P l q = 0 :=
  reserveSpatialFibreColumn_cellSupport (largeProfile c M ϑ j m)
    (reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k) P q hq

/-- Every column has the square-integrability required by the canonical
finite-frame restriction, on a common conull set for the entire sequence. -/
theorem ae_reserveHalfCartesianColumn_squareIntegrable (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k : ℕ,
      (∀ l i, MemLp (fun q => reserveHalfCartesianColumn (c := c) C ϑ j m right s odd k P l q i) 2 volume) ∧
        Summable (fun l => Canonical.CellFrame.fibrePair
          (reserveHalfCartesianColumn (c := c) C ϑ j m right s odd k P)
          (reserveHalfCartesianColumn (c := c) C ϑ j m right s odd k P) l) := by
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m right s odd
  have h (k : ℕ) := ae_reserveSpatialFibreColumn_squareIntegrable p (by omega : (m+3)+1 = 2+(m+2)) (u k)
    (reserveHalfOccupationColumn_measurable C ϑ j m right s odd k)
    (reserveHalfOccupationColumn_screen C ϑ j m right s odd k)
  filter_upwards [ae_all_iff.mpr h] with P hP hPe k
  exact hP k hPe (reserveHalfOccupationColumn_memLp C ϑ j m hfloor right s odd k P hPe)

end QG.Scalar.Scattering
