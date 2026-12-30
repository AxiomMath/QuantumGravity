import QG.Scalar.Scattering.Reserves.FourReserveRestColumns
import QG.Scalar.Scattering.Reserves.ReserveHalfReturningColumn

/-! Scalar parity, axial transport and returning reality for the ordinary reserve. -/

noncomputable section
open Set MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve
open private fourReserveBandMass fourReserveBandScale fourReserveRestRaw
  from QG.Scalar.Scattering.Reserves.FourReserveRestColumns
open private reserveIsLargest reserveAxialColumn_eq reserveAxialUnitSpin
  from QG.Scalar.Scattering.Reserves.ReserveAxialColumns
open private reserveAxialUnitSpin_rotate from QG.Scalar.Scattering.Reserves.ReserveAxialCovariance
open private reserveAxialUnitSpin_return reserveRestRotation
  from QG.Scalar.Scattering.Reserves.ReserveHalfReturningColumn
open private occupationRestMeasure_reserveRotate from QG.Scalar.Scattering.Reserves.ReserveBandRotationMeasure
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

theorem fourReserveRestColumn_parity (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) (q : Shell 4) (a : Spins 4) :
    reserveScalarSign a * (fourReserveRestColumn right s odd k P q).ofLp a =
      (if odd then -1 else 1) * (fourReserveRestColumn right s odd k P q).ofLp a := by
  let U := fourReserveAxialBand P (reserveAxialInterval (reserveHalfBandIndex right k))
  by_cases hq : q ∈ unitShapes 4 ∩ U
  · obtain ⟨i, _, hi⟩ := hq.2.2
    unfold fourReserveRestColumn fourReserveRestRaw
    rw [reserveAxialColumn_eq hq hi]
    by_cases ha : reserveAxialSpinColumn P q odd i a = 0
    · simp [reserveAxialUnitSpin, ha]
    · congr 1
      unfold reserveScalarSign
      simp_rw [reserveAxialSpinColumn_scalar_iff P q odd i a ha]
      cases odd
      · simp
      · simp only [true_and, ↓reduceIte]
        rw [Finset.prod_eq_single i]
        · simp
        · intro l _ hl
          simp [hl]
        · simp
  · rw [fourReserveRestColumn_zero right s odd k P q hq]
    simp

/-- The weight is stated in forward rest coordinates with the canonical
transport of each spin component. -/
theorem fourReserveRestColumn_rotate (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (L : Lorentz) (hL : ∀ x : Four, L.L x = (x.1,R x.2))
    {P : Space3} (hP : R P = P) (a b : ℝ) (hab : a^2 + b^2 = 1)
    (he : R (reservePlaneE P) = a • reservePlaneE P + b • reservePlaneF P)
    (hf : R (reservePlaneF P) = -b • reservePlaneE P + a • reservePlaneF P) (q : Shell 4) :
    (fourReserveRestColumn right s odd k P (R ∘ q)).ofLp =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) •
        transport L.L q (fourReserveRestColumn right s odd k P q).ofLp := by
  let D := reserveAxialInterval (reserveHalfBandIndex right k)
  let U := fourReserveAxialBand P D
  have hU : R ∘ q ∈ unitShapes 4 ∩ U ↔ q ∈ unitShapes 4 ∩ U :=
    and_congr (reserveAxialUnit_rotate R q) (by
      simpa only [hP] using fourReserveAxialBand_joint_rotate R P q D)
  by_cases hq : q ∈ unitShapes 4 ∩ U
  · obtain ⟨i, _, hi⟩ := hq.2.2
    have hi' : reserveIsLargest (R ∘ q) i := by
      simpa only [reserveIsLargest, Function.comp_apply, R.norm_map] using hi
    unfold fourReserveRestColumn fourReserveRestRaw
    rw [reserveAxialColumn_eq hq hi, reserveAxialColumn_eq (hU.2 hq) hi']
    have h := reserveAxialUnitSpin_rotate R L hL hP _ _ a b hab he hf hq.1.1 s odd i
    simp only [WithLp.ofLp_smul, h]
    funext d
    change _ * (_ * transport L.L q _ d) =
      _ * transport L.L q (fun u => (_ : ℂ) * (reserveAxialUnitSpin P _ _ s odd q i).ofLp u) d
    rw [transport_const_mul]
    ring
  · rw [fourReserveRestColumn_zero right s odd k P (R ∘ q) (mt hU.1 hq),
      fourReserveRestColumn_zero right s odd k P q hq]
    funext i
    simp [transport]

private theorem fourReserveBandMass_neg (P : Space3) (l : ℕ) :
    fourReserveBandMass (-P) l = fourReserveBandMass P l := by
  by_cases hP : P = 0
  · simp [hP]
  let e := reservePlaneE P
  let K := ℝ ∙ e
  let R := K.reflection
  have hf := reservePlaneFrame_spec hP
  have hne : e ≠ 0 := by
    intro hz
    have he : ‖e‖ = 1 := hf.1
    simp [hz] at he
  have heK : e ∈ (ℝ ∙ P)ᗮ := by
    rw [← hf.2.2.2]
    exact (show (ℝ ∙ e) ≤ (ℝ ∙ e) ⊔ (ℝ ∙ reservePlaneF P) from le_sup_left)
      (Submodule.mem_span_singleton_self e)
  have hpK : P ∈ Kᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact (real_inner_comm P e).trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp heK)
  have hdim : Module.finrank ℝ Kᗮ = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal K
    have hK : Module.finrank ℝ K = 1 := finrank_span_singleton hne
    have h3 : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    omega
  have hR : LinearMap.det R.toLinearMap = 1 := by
    rw [Submodule.det_reflection, hdim]
    norm_num
  let A := reserveRestRotation R hR
  have hA (x : Four) : A.L x = (x.1,R x.2) := rfl
  have hRP : R P = -P := K.reflection_mem_subspace_orthogonalComplement_eq_neg hpK
  let D := reserveAxialInterval l
  have h := occupationRestMeasure_reserveRotate R A hA 2
  have hU := (isOpen_fourReserveAxialBand (R P) (D := D) isOpen_Ioo).measurableSet
  have heq : (fun q : Shell 4 => R ∘ q) ⁻¹' fourReserveAxialBand (R P) D = fourReserveAxialBand P D :=
    Set.ext (fun q => fourReserveAxialBand_joint_rotate R P q D)
  simp only [fourReserveBandMass, measureReal_def, ← hRP]
  exact congrArg _ ((h.measure_preimage hU.nullMeasurableSet).symm.trans (congrArg _ heq))

theorem fourReserveRestColumn_return (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) (q : Shell 4) (i : Spins 4) :
    (fourReserveRestColumn right s odd k (-P) (-q)).ofLp i =
      (-1 : ℂ) ^ s * conj ((fourReserveRestColumn right s odd k P q).ofLp i) := by
  let D := reserveAxialInterval (reserveHalfBandIndex right k)
  let R : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ
  have hU : -q ∈ fourReserveAxialBand (-P) D ↔ q ∈ fourReserveAxialBand P D :=
    fourReserveAxialBand_joint_rotate R P q D
  have hu : -q ∈ unitShapes 4 ↔ q ∈ unitShapes 4 := reserveAxialUnit_rotate R q
  have hcut := and_congr hu hU
  have he : fourReserveBandScale (-P) (reserveHalfBandIndex right k) =
      fourReserveBandScale P (reserveHalfBandIndex right k) := by
    rw [fourReserveBandScale, fourReserveBandScale, fourReserveBandMass_neg]
  by_cases hq : q ∈ unitShapes 4 ∩ fourReserveAxialBand P D
  · obtain ⟨l, _, hl⟩ := hq.2.2
    have hl' : reserveIsLargest (-q) l := by simpa [reserveIsLargest] using hl
    unfold fourReserveRestColumn fourReserveRestRaw
    rw [he, reserveAxialColumn_eq (hcut.mpr hq) hl', reserveAxialColumn_eq hq hl,
      reservePlaneE_neg, reservePlaneF_neg]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, reserveAxialUnitSpin_return]
    change (_ : ℂ) * _ = (-1 : ℂ) ^ s * conj ((_ : ℂ) * _)
    rw [map_mul, Complex.conj_ofReal]
    ring
  · rw [fourReserveRestColumn_zero right s odd k (-P) (-q) (mt hcut.mp hq),
      fourReserveRestColumn_zero right s odd k P q hq]
    simp

end QG.Scalar.Scattering
