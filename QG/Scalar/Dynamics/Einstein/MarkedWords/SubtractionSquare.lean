import QG.Scalar.Dynamics.Einstein.MarkedWords.ExteriorSquare
import QG.Scalar.Dynamics.Einstein.MarkedWords.EndpointColumn

/-! Transfer of the clipped square cap across the subtraction step. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private face_energy_read from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces
open private leakage_project from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage
open private project_union from QG.Scalar.Integration.LocalTests.RegisteredVisibleSum

set_option autoImplicit false

private theorem subtraction_square_of_energy {c : Constants} {A : ℝ} {v : completedHilbert.E}
    (hCap : ShiftCap c A v) : SquareCap c (2*c.hbar*A) v := by
  unfold SquareCap clippedSquareSpectrum
  apply completedSectors.ext
  intro n
  have hRead := face_energy_read (c := c) (measurableSet_Iic (a := A)) v n
  unfold ShiftCap at hCap
  rw [hCap] at hRead
  filter_upwards [hRead, (clippedSquare c.hbar).spectral_event completedSectors _
    measurableSet_Iic n v] with k hEnergy hSquare
  rw [hSquare]
  by_cases hk : (freeTotal c.hbar k).1 ∈ Iic A
  · exact ite_eq_left (mem_Iic.mpr ((clippedSquare_le c.quantum.le k).trans
      (mul_le_mul_of_nonneg_left (mem_Iic.mp hk) (mul_nonneg (by norm_num) c.quantum.le))))
  · have hZero : completedSectors.wave n v k = 0 := funext fun σ => (hEnergy σ).trans (ite_eq_right hk)
    rw [hZero, ite_self]

/-- The lower input energies use the ordinary cap transfer, and the reached energies
use the vanishing exterior event. -/
theorem subtraction_square_transfer (c : Constants) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ d : ℝ in atTop,
      let E := (base c).F.energy
      let P := ((exteriorSquare c (d^(-(1/3) : ℝ))).spectral completedSectors).P
        (Ioi (K*d^(17/20 : ℝ)))
      ∀ U : Unitary completedHilbert completedHilbert,
        (∀ A : ℝ, 0 < A → ∀ v, ShiftCap c A v → ShiftCap c (9*A) (U v)) →
        (∀ w, E.P (Icc (d^(4/5 : ℝ)) (K*d)) w = w → P w = 0 → P (U w) = 0) →
        ∀ v, ShiftCap c (K*d) v → SquareCap c (K*d^(17/20 : ℝ)) v →
          SquareCap c ((K+1)*d^(17/20 : ℝ)) (U v) := by
  have hK₀ := zero_lt_one.trans_le hK
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    shell_impulse_eventual_rpow_le (A := 1) (B := K) (p := 4/5) (q := 1)
      (by norm_num) hK₀,
    shell_impulse_eventual_rpow_le (A := 2*c.hbar*9) (B := K+1) (p := 4/5) (q := 17/20)
      (by norm_num) (by positivity),
    shell_impulse_eventual_rpow_le (A := c.mass*(9*K)) (B := 1) (p := 2/3) (q := 17/20)
      (by norm_num) zero_lt_one] with d hd hBand hLowScale hHighScale
  simp only [one_mul, Real.rpow_one] at hBand hHighScale
  intro E P U hTransfer hReached v hCap hSquare
  let u : completedHilbert.E := E.P (Iio (d^(4/5 : ℝ))) v
  let w : completedHilbert.E := E.P (Icc (d^(4/5 : ℝ)) (K*d)) v
  have hSplit : v = u + w := by
    have hDisjoint : Disjoint (Iio (d^(4/5 : ℝ))) (Icc (d^(4/5 : ℝ)) (K*d)) :=
      Set.disjoint_left.mpr fun _ hlo hhi => (not_lt_of_ge hhi.1) hlo
    have hUnion : Iio (d^(4/5 : ℝ)) ∪ Icc (d^(4/5 : ℝ)) (K*d) = Iic (K*d) := by
      ext a
      simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
      constructor
      · rintro (ha | ha)
        · exact ha.le.trans hBand
        · exact ha.2
      · intro ha
        exact (lt_or_ge a (d^(4/5 : ℝ))).imp_right fun hlo => ⟨hlo, ha⟩
    have h := project_union E measurableSet_Iio measurableSet_Icc hDisjoint v
    rw [hUnion, show E.P (Iic (K*d)) v = v from hCap] at h
    exact h
  have hu : ShiftCap c (d^(4/5 : ℝ)) u :=
    leakage_project E measurableSet_Iio measurableSet_Iic Iio_subset_Iic_self v
  have hw : E.P (Icc (d^(4/5 : ℝ)) (K*d)) w = w :=
    leakage_project E measurableSet_Icc measurableSet_Icc (Subset.rfl) v
  have hwCap : ShiftCap c (K*d) w :=
    leakage_project E measurableSet_Icc measurableSet_Iic (fun _ hx => hx.2) v
  have hwExterior : P w = 0 := by
    let O := exteriorSquare c (d^(-(1/3) : ℝ))
    have hvExterior : P v = 0 := exterior_square_zero hSquare
    have hZero := (O.event_zero_iff completedSectors (measurableSet_Ioi (a := K*d^(17/20 : ℝ))) v).mp
      hvExterior
    apply (O.event_zero_iff completedSectors measurableSet_Ioi w).mpr
    intro n
    filter_upwards [face_energy_read (c := c)
      (measurableSet_Icc (a := d^(4/5 : ℝ)) (b := K*d)) v n, hZero n]
      with k hk hz σ hExterior
    change (base c).F.wave n w k σ = 0
    rw [hk σ, show (base c).F.wave n v k σ = 0 from hz σ hExterior, ite_self]
  have hLow : SquareCap c ((K+1)*d^(17/20 : ℝ)) (U u) := by
    apply ShiftRows.square_cap_mono (subtraction_square_of_energy (hTransfer _ (by positivity) u hu))
    rw [← mul_assoc]
    exact hLowScale
  have hHigh : SquareCap c ((K+1)*d^(17/20 : ℝ)) (U w) := by
    have h := square_cap_of_exterior (Real.rpow_nonneg hd.le (-(1/3)))
      (hTransfer _ (mul_pos hK₀ hd) w hwCap) (hReached w hw hwExterior)
    apply ShiftRows.square_cap_mono h
    have hCost : c.mass*d^(-(1/3) : ℝ)*(9*(K*d)) ≤ d^(17/20 : ℝ) := by
      calc
        _ = (c.mass*(9*K))*(d^(-(1/3) : ℝ)*d) := by ring
        _ = (c.mass*(9*K))*(d^(-(1/3) : ℝ)*d^(1 : ℝ)) := by rw [Real.rpow_one]
        _ = (c.mass*(9*K))*d^(2/3 : ℝ) := by rw [← Real.rpow_add hd]; norm_num
        _ ≤ _ := hHighScale
    rw [add_mul, one_mul]
    exact add_le_add le_rfl hCost
  have hMapped : U v = U u + U w := by
    change unitaryOp U v = unitaryOp U u + unitaryOp U w
    exact (congrArg (unitaryOp U) hSplit).trans ((unitaryOp U).map_add u w)
  unfold SquareCap at hLow hHigh ⊢
  rw [hMapped, map_add, hLow, hHigh]

end QG.Scalar.Dynamics.Radiation
