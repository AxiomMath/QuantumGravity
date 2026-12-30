import QG.Scalar.Scattering.Reserves.ReserveHalfCartesianOrthogonality
import QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReturn

/-! Borel Cartesian reserve columns with their returning phase removed. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles
open Canonical.CellFrame (fibreInner fibrePair)
open private profileAmplitude profileAmplitude_measurable profileAmplitude_return
  from QG.Scalar.Scattering.Reserves.ReserveSpatialEmbedding
open private reserveHalfOccupationColumn_measurable
  from QG.Scalar.Scattering.Reserves.ReserveHalfFibreColumns

variable {c : Constants} {M : UpperMesh}

private theorem measurable_reserveSpatialEmbedding_component {ϑ : Cutoff} {j n l : ℕ}
    (p : Profile c M ϑ j) (h : l + 1 = 2 + n) (u : ShapeField (2+n))
    (hu : ∀ i, Measurable (fun z : Space3 × Shell (2+n) => u z.1 z.2 i))
    (i : Spins (2+n)) :
    Measurable (fun z : Space3 × Shell l => reserveSpatialEmbedding p h u z.1 z.2 i) := by
  classical
  let g (z : Space3 × Shell l) := spatialShell c z.1 h z.2
  have hg : Measurable g := measurable_spatialShell c h
  have hmass : MeasurableSet {z : Space3 × Shell l | massShell (c.hbar • g z)} :=
    isOpen_massShell.measurableSet.preimage ((measurable_const_smul c.hbar).comp hg)
  have hreturn : Measurable (fun z : Space3 × Shell l => (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) *
      cartesian c (occupationRadialReturn ϑ (profileAmplitude p u)) (g z) i) :=
    measurable_const.mul ((measurable_cartesian_component c (measurable_occupationRadialReturn ϑ
      (profileAmplitude_measurable p u hu) i)).comp hg)
  convert hreturn.indicator hmass using 1
  funext z
  by_cases hz : massShell (c.hbar • g z)
  · rw [Set.indicator_of_mem (show z ∈ {a | massShell (c.hbar • g a)} from hz)]
    change (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) * cartesian c (transportedProfile p u) (g z) i = _
    simp only [cartesian, profileAmplitude_return p u hz]
  · rw [Set.indicator_of_notMem (show z ∉ {a | massShell (c.hbar • g a)} from hz)]
    change (Real.sqrt ((c.hbar ^ 3)⁻¹) : ℂ) * cartesian c (transportedProfile p u) (g z) i = 0
    simp [cartesian, transportedProfile, hz]

/-- Joint Borel measurability in physical total momentum and the free
Cartesian coordinates, in each occupation and spin component. -/
theorem measurable_reserveHalfCartesianColumn (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k l : ℕ) (i : Spins (l+1)) :
    Measurable (fun z : Space3 × Shell l =>
      reserveHalfCartesianColumn (c := c) C ϑ j m right s odd k z.1 l z.2 i) := by
  unfold reserveHalfCartesianColumn reserveSpatialFibreColumn
  split
  next h =>
    exact measurable_reserveSpatialEmbedding_component _ h _
      (reserveHalfOccupationColumn_measurable C ϑ j m right s odd k) (h ▸ i)
  next => exact measurable_const

/-- Multiply by the axial power of the imaginary unit to obtain a column
fixed by returning conjugation. -/
def reserveHalfCartesianRealColumn (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool)
    (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) : Canonical.CellFrame.Fibre :=
  fun l q a => Complex.I ^ s * reserveHalfCartesianColumn (c := c) C ϑ j m right s odd k P l q a

theorem reserveHalfCartesianRealColumn_return (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3)
    (l : ℕ) (q : Shell l) (i : Spins (l+1)) :
    conj (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k (-P) l (-q) i) =
      reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P l q i := by
  simp only [reserveHalfCartesianRealColumn, map_mul, map_zpow₀, Complex.conj_I,
    reserveHalfCartesianColumn_return, ← mul_assoc, ← mul_zpow, mul_neg, mul_one, neg_neg]

theorem measurable_reserveHalfCartesianRealColumn (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k l : ℕ) (i : Spins (l+1)) :
    Measurable (fun z : Space3 × Shell l =>
      reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k z.1 l z.2 i) :=
  measurable_const.mul (measurable_reserveHalfCartesianColumn C ϑ j m right s odd k l i)

private theorem fibreInner_mul (z w : ℂ) (a b : Canonical.CellFrame.Fibre) :
    fibreInner (fun l q i => z * a l q i) (fun l q i => w * b l q i) =
      (conj z * w) * fibreInner a b := by
  unfold fibreInner fibrePair
  rw [← tsum_mul_left]
  congr 1
  funext l
  rw [← integral_const_mul]
  congr 1
  funext q
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  ring

theorem ae_reserveHalfCartesianRealColumn_orthonormal (C : Blocks M) (ϑ : Cutoff)
    (j m : ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      fibreInner (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P)
        (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd l P) = if k = l then 1 else 0 := by
  filter_upwards [ae_reserveHalfCartesianColumn_orthonormal (c := c) C ϑ j m hfloor right s odd]
    with P h hP k l
  unfold reserveHalfCartesianRealColumn
  rw [fibreInner_mul, h hP k l]
  simp only [map_zpow₀, Complex.conj_I, ← mul_zpow, neg_mul, ← pow_two, Complex.I_sq, neg_neg,
    one_zpow, one_mul]

theorem ae_reserveHalfCartesianRealColumn_cross_inner_zero (C : Blocks M) (ϑ : Cutoff)
    (j m : ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (s t : ℤ) (odd even : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      fibreInner (reserveHalfCartesianRealColumn (c := c) C ϑ j m false s odd k P)
        (reserveHalfCartesianRealColumn (c := c) C ϑ j m true t even l P) = 0 := by
  filter_upwards [ae_reserveHalfCartesianColumn_cross_inner_zero (c := c) C ϑ j m hfloor s t odd even]
    with P h hP k l
  unfold reserveHalfCartesianRealColumn
  rw [fibreInner_mul, h hP k l, mul_zero]

end QG.Scalar.Scattering
