import QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns

/-! Cross-half orthogonality in the physical Cartesian reserve fibre. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles
open Canonical.CellFrame (fibreInner)
open private reserveOccupationShell reserveHalfOccupationColumn_measurable
  reserveHalfOccupationColumn_screen reserveHalfOccupationColumn_memLp
  from QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns

variable {c : Constants} {M : UpperMesh}

private theorem reserveHalfOccupationColumn_eq_zero (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool)
    (k : ℕ) (P : Space3) (hP : eligible c M j P) (q : Shell (2+(m+2)))
    (hq : reserveOccupationShell m q ∉ reserveHalfShapes (c := c) C ϑ j m right P) :
    reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k P q = 0 := by
  have hz := (reserveHalfAxialColumn_properties C ϑ j m hfloor right s odd k P hP).1 _ hq
  funext i
  simp [reserveHalfOccupationColumn, hz]

/-- The two full sequences are orthogonal across halves on a common
conull set of eligible Cartesian fibres. The characters and parities
can be chosen independently in the two halves. -/
theorem ae_reserveHalfCartesianColumn_cross_inner_zero (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (s t : ℤ) (odd even : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      fibreInner (reserveHalfCartesianColumn (c := c) C ϑ j m false s odd k P)
        (reserveHalfCartesianColumn (c := c) C ϑ j m true t even l P) = 0 := by
  let p := largeProfile c M ϑ j m
  let u := reserveHalfOccupationColumn (c := c) C ϑ j m false s odd
  let v := reserveHalfOccupationColumn (c := c) C ϑ j m true t even
  have h (k l : ℕ) := ae_reserveSpatialFibreColumn_inner_eq p (by omega : (m+3)+1 = 2+(m+2)) (u k) (v l)
    (reserveHalfOccupationColumn_measurable C ϑ j m false s odd k)
    (reserveHalfOccupationColumn_measurable C ϑ j m true t even l)
    (reserveHalfOccupationColumn_screen C ϑ j m false s odd k)
    (reserveHalfOccupationColumn_screen C ϑ j m true t even l)
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr (h k))] with P hPair hPe k l
  have hL (i : Spins (2+(m+2))) := reserveHalfOccupationColumn_memLp C ϑ j m hfloor false s odd k P hPe i
  have hR (i : Spins (2+(m+2))) := reserveHalfOccupationColumn_memLp C ϑ j m hfloor true t even l P hPe i
  change fibreInner (reserveSpatialFibreColumn p (u k) P) (reserveSpatialFibreColumn p (v l) P) = 0
  rw [hPair k l hPe hL hR, ← integral_zero (G := ℂ) (μ := occupationRestMeasure (m+2))]
  apply integral_congr_ae
  filter_upwards with q
  have hdisj := (reserveHalfShapes_partition (c := c) (ϑ := ϑ) (j := j) (m := m) C P).1
  by_cases hq : reserveOccupationShell m q ∈ reserveHalfShapes (c := c) C ϑ j m false P
  · have hz : v l P q = 0 := reserveHalfOccupationColumn_eq_zero C ϑ j m hfloor true t even l P hPe q
      (Set.disjoint_left.mp hdisj hq)
    simp [spinPair, hz]
  · have hz : u k P q = 0 := reserveHalfOccupationColumn_eq_zero C ϑ j m hfloor false s odd k P hPe q hq
    simp [spinPair, hz]

end QG.Scalar.Scattering
