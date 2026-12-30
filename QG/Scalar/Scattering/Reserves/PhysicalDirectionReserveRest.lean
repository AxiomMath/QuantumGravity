import QG.Scalar.Scattering.Reserves.FourReserveRestSymmetry

/-! Rotate the fixed-momentum rest columns together with their oriented
transverse frames and physical rest-band measures. -/

noncomputable section
open Set Matrix MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel QG.Boson Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open QG.Scalar.Records (axisRotation entrance_TTproject_rotation)
open QG.Geometry (SpatialSimilarity)
open private reserveAxialFactor reserveAxialScalar reserveAxialTT reserveAxialTensor
  reserveAxialTT_screen from QG.Scalar.Scattering.Reserves.ReserveAxialSpin
open private screenMatrix tensorPart projMatrix projMatrix_symm projMatrix_mul mul_projMatrix
  transportFibre_tensor from QG.Boson.Boost.Fibre
open private spinAction_componentTransport from QG.Scalar.Scattering.LateTime.Groups.LogMassSpin
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private reserveIsLargest reserveAxialUnitSpin reserveAxialColumn_eq
  from QG.Scalar.Scattering.Reserves.ReserveAxialColumns
open private reserveAxialRankOne_rotation reserveAxial_screenMatrix
  from QG.Scalar.Scattering.Reserves.ReserveAxialCovariance
open private fourReserveBandMass fourReserveBandScale fourReserveRestRaw
  from QG.Scalar.Scattering.Reserves.FourReserveRestColumns
open private occupationRestMeasure_reserveRotate from QG.Scalar.Scattering.Reserves.ReserveBandRotationMeasure
open private reserveJointBandMass from QG.Scalar.Scattering.Reserves.ReserveHalfMeasurableColumns

private theorem directionReserveTensor_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (P : Space3) (k : Space3) :
    reserveAxialTensor (R P) (R k) = (axisRotation R).mat (reserveAxialTensor P k) := by
  have h := entrance_TTproject_rotation R k (Matrix.of fun i j => P i * P j)
  rwa [reserveAxialRankOne_rotation] at h

private theorem directionReserveTT_transport (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) (P : Space3) {k : Space3}
    (hk : k ≠ 0) :
    transportFibre A k (reserveAxialTT P k) = reserveAxialTT (R P) (R k) := by
  let C : Matrix Axis Axis ℂ := (axisRotation R).R.map Complex.ofReal
  let Q := projMatrix k
  let T := tensorPart (reserveAxialTT P k)
  have hscreen := reserveAxialTT_screen P hk
  have hmul : (C * Q) * T * (C * Q)ᵀ = C * T * Cᵀ := by
    calc
      _ = C * (Q * T * Q) * Cᵀ := by
        simp only [Matrix.transpose_mul, Q, projMatrix_symm, Matrix.mul_assoc]
      _ = _ := by
        change C * (projMatrix k * tensorPart (reserveAxialTT P k) * projMatrix k) * Cᵀ = _
        rw [projMatrix_mul hscreen, mul_projMatrix hscreen]
  have hT : tensorPart (reserveAxialTT (R P) (R k)) = C * T * Cᵀ := by
    change (reserveAxialTensor (R P) (R k)).map Complex.ofReal = _
    rw [directionReserveTensor_rotation R P k]
    change (((axisRotation R).R * reserveAxialTensor P k) * (axisRotation R).Rᵀ).map (Complex.ofRealHom : ℝ → ℂ) = _
    rw [Matrix.map_mul (f := Complex.ofRealHom), Matrix.map_mul (f := Complex.ofRealHom)]
    rfl
  have ht : tensorPart (transportFibre A k (reserveAxialTT P k)) =
      tensorPart (reserveAxialTT (R P) (R k)) := by
    rw [transportFibre_tensor, reserveAxial_screenMatrix R A hA, hT]
    exact hmul
  funext a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · exact congrFun (congrFun ht i) j
  · rfl

private theorem directionReserveFactor_transport (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) (P : Space3)
    {n : ℕ} {q : Shell n} (hq : ∀ i, q i ≠ 0) (odd : Bool) (i k : Fin n) :
    spinAction (componentTransport A.L (q k)) (reserveAxialFactor P q odd i k) =
      reserveAxialFactor (R P) (R ∘ q) odd i k := by
  rw [spinAction_componentTransport]
  by_cases h : odd = true ∧ k = i
  · simp only [reserveAxialFactor, ite_eq_left h]
    funext a
    rcases a with ⟨r,s⟩ | ⟨⟩
    · change transportFibre A (q k) reserveAxialScalar (tt r s) = _
      rw [transportFibre_tt]
      simp [reserveAxialScalar, tt, sc]
    · rfl
  · simp only [reserveAxialFactor, ite_eq_right h, Function.comp_apply]
    exact directionReserveTT_transport R A hA P (hq k)

private theorem directionReserveSpinColumn_transport (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) (P : Space3)
    {n : ℕ} {q : Shell n} (hq : ∀ i, q i ≠ 0) (odd : Bool) (i : Fin n) :
    transport A.L q (reserveAxialSpinColumn P q odd i) =
      reserveAxialSpinColumn (R P) (R ∘ q) odd i := by
  funext a
  simp only [transport, reserveAxialSpinColumn]
  simp_rw [← Finset.prod_mul_distrib]
  have hsum := Fintype.prod_sum (fun (k : Fin n) (b : Component) =>
    componentTransport A.L (q k) b (a k) * reserveAxialFactor P q odd i k b)
  rw [← hsum]
  change (∏ k, spinAction (componentTransport A.L (q k)) (reserveAxialFactor P q odd i k) (a k)) = _
  simp only [directionReserveFactor_transport R A hA P hq]

private theorem directionReserveUnitSpin_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) (P e f : Space3)
    {n : ℕ} {q : Shell n} (hq : ∀ i, q i ≠ 0) (s : ℤ) (odd : Bool) (i : Fin n) :
    (reserveAxialUnitSpin (R P) (R e) (R f) s odd (R ∘ q) i).ofLp =
      transport A.L q (reserveAxialUnitSpin P e f s odd q i).ofLp := by
  have hnorm :
      ‖(WithLp.toLp 2 (reserveAxialSpinColumn (R P) (R ∘ q) odd i) : ReserveSpinSpace n)‖ =
        ‖(WithLp.toLp 2 (reserveAxialSpinColumn P q odd i) : ReserveSpinSpace n)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← directionReserveSpinColumn_transport R A hA P hq]
    exact transport_lorentz_norm_sq A hq (reserveAxialSpinColumn_screen P hq odd i)
  have hphase : reserveAxialPhase (R e) (R f) s (R (q i)) = reserveAxialPhase e f s (q i) := by
    simp only [reserveAxialPhase, reserveAxialCoordinate, R.inner_map_map]
  simp only [reserveAxialUnitSpin, Function.comp_apply, hnorm, hphase]
  funext d
  rw [← directionReserveSpinColumn_transport R A hA P hq]
  change _ * transport A.L q (reserveAxialSpinColumn P q odd i) d =
    transport A.L q (fun u => (_ : ℂ) * reserveAxialSpinColumn P q odd i u) d
  rw [transport_const_mul]

private theorem directionReserveBandColumn_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) (P e f : Space3)
    {n : ℕ} (U V : Set (Shell n)) (s : ℤ) (odd : Bool) (q : Shell n)
    (hBand : R ∘ q ∈ V ↔ q ∈ U) :
    (reserveAxialColumn V (R P) (R e) (R f) s odd (R ∘ q)).ofLp =
      transport A.L q (reserveAxialColumn U P e f s odd q).ofLp := by
  have hu : R ∘ q ∈ unitShapes n ∩ V ↔ q ∈ unitShapes n ∩ U :=
    and_congr (reserveAxialUnit_rotate R q) hBand
  by_cases hq : q ∈ unitShapes n ∩ U
  · by_cases hi : ∃ i, reserveIsLargest q i
    · obtain ⟨i, hi⟩ := hi
      have hi' : reserveIsLargest (R ∘ q) i := by
        simpa only [reserveIsLargest, Function.comp_apply, R.norm_map] using hi
      rw [reserveAxialColumn_eq (hu.2 hq) hi', reserveAxialColumn_eq hq hi]
      exact directionReserveUnitSpin_rotate R A hA P e f hq.1.1 s odd i
    · have he (i : Fin n) : ¬reserveIsLargest (R ∘ q) i := by
        intro h
        exact hi ⟨i, by simpa only [reserveIsLargest, Function.comp_apply, R.norm_map] using h⟩
      simp [reserveAxialColumn, hq, hu.2 hq, fun i => not_exists.mp hi i, he]
      funext i
      simp [transport]
  · rw [reserveAxialColumn_zero (mt hu.1 hq), reserveAxialColumn_zero hq]
    funext i
    simp [transport]

/-- Joint rest rotation of the four-leg band preserves its exact column,
including the real band normalizer. -/
theorem fourReserveRestColumn_direction_rotate (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz) (hA : ∀ x : Four, A.L x = (x.1, R x.2))
    (P : Space3) (he : R (reservePlaneE P) = reservePlaneE (R P))
    (hf : R (reservePlaneF P) = reservePlaneF (R P)) (q : Shell 4) :
    (fourReserveRestColumn right s odd k (R P) (R ∘ q)).ofLp =
      transport A.L q (fourReserveRestColumn right s odd k P q).ofLp := by
  let l := reserveHalfBandIndex right k
  let D := reserveAxialInterval l
  have hMass : fourReserveBandMass (R P) l = fourReserveBandMass P l := by
    have h := occupationRestMeasure_reserveRotate R A hA 2
    have hU := (isOpen_fourReserveAxialBand (R P) (D := D) isOpen_Ioo).measurableSet
    have heq : (fun q : Shell 4 => R ∘ q) ⁻¹' fourReserveAxialBand (R P) D = fourReserveAxialBand P D :=
      Set.ext (fun q => fourReserveAxialBand_joint_rotate R P q D)
    simp only [fourReserveBandMass, measureReal_def]
    exact congrArg _ ((h.measure_preimage hU.nullMeasurableSet).symm.trans (congrArg _ heq))
  have hBand := directionReserveBandColumn_rotate R A hA P (reservePlaneE P) (reservePlaneF P)
    (fourReserveAxialBand P D) (fourReserveAxialBand (R P) D) s odd q (fourReserveAxialBand_joint_rotate R P q D)
  rw [he, hf] at hBand
  change (fun i => ((Real.sqrt (fourReserveBandMass (R P) l))⁻¹ : ℝ) *
      (reserveAxialColumn (fourReserveAxialBand (R P) D) (R P)
        (reservePlaneE (R P)) (reservePlaneF (R P)) s odd (R ∘ q)).ofLp i) =
    transport A.L q (fun i => ((Real.sqrt (fourReserveBandMass P l))⁻¹ : ℝ) *
      (reserveAxialColumn (fourReserveAxialBand P D) P (reservePlaneE P) (reservePlaneF P) s odd q).ofLp i)
  rw [hMass, hBand]
  funext i
  rw [transport_const_mul]

/-- Joint rest rotation of either large-count reserve half preserves the
actual band column and its real normalizer. -/
theorem reserveHalfAxialColumn_direction_rotate {c : Constants} {M : UpperMesh} (C : Blocks M)
    (ϑ : Cutoff) (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz) (hA : ∀ x : Four, A.L x = (x.1, R x.2))
    (P : Space3) (he : R (reservePlaneE P) = reservePlaneE (R P))
    (hf : R (reservePlaneF P) = reservePlaneF (R P)) (q : Shell (m+4)) :
    (reserveHalfAxialColumn (c := c) C ϑ j m right s odd k (R P) (R ∘ q)).ofLp =
      transport A.L q (reserveHalfAxialColumn (c := c) C ϑ j m right s odd k P q).ofLp := by
  let D := reserveAxialInterval (reserveHalfBandIndex right k)
  let U := reserveAxialBand (c := c) C ϑ j m P D
  let V := reserveAxialBand (c := c) C ϑ j m (R P) D
  have hMass := reserveJointBandMass_rotate (c := c) (ϑ := ϑ) (j := j) (m := m) C R A hA P (D := D) isOpen_Ioo
  have hBand := directionReserveBandColumn_rotate R A hA P (reservePlaneE P) (reservePlaneF P)
    U V s odd q (reserveAxialBand_joint_rotate C R P q D)
  rw [he, hf] at hBand
  change (fun i => ((Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D (R P)))⁻¹ : ℝ) *
      (reserveAxialColumn V (R P) (reservePlaneE (R P)) (reservePlaneF (R P)) s odd (R ∘ q)).ofLp i) =
    transport A.L q (fun i => ((Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D P))⁻¹ : ℝ) *
      (reserveAxialColumn U P (reservePlaneE P) (reservePlaneF P) s odd q).ofLp i)
  rw [hMass, hBand]
  funext i
  rw [transport_const_mul]

end QG.Scalar.Scattering
