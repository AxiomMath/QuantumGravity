import QG.Scalar.Scattering.Reserves.ReserveAxialColumns
import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation

/-! The reserve columns carry their axial character under canonical
physical screen transport, including the tensor indices. -/

noncomputable section
open Set Matrix
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay QG.Boson
open QG.Scalar.Records (axisRotation entrance_TTproject_rotation)
open QG.Geometry (SpatialSimilarity)

open private reserveAxialFactor reserveAxialScalar reserveAxialTT reserveAxialTensor
  reserveAxialTT_screen
  from QG.Scalar.Scattering.Reserves.ReserveAxialSpin
open private screenMatrix tensorPart projMatrix projMatrix_symm projMatrix_mul mul_projMatrix
  transportFibre_tensor from QG.Boson.Boost.Fibre
open private spinAction_componentTransport from QG.Scalar.Scattering.LateTime.Groups.LogMassSpin
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private reserveIsLargest reserveAxialUnitSpin reserveAxialColumn_eq
  from QG.Scalar.Scattering.Reserves.ReserveAxialColumns

private theorem reserveAxialRankOne_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Space3) :
    (axisRotation R).mat (Matrix.of fun i j => P i * P j) =
      Matrix.of fun i j => R P i * R P j := by
  have hm (x : Space3) : (axisRotation R).R *ᵥ (fun i => x i) = fun i => R x i :=
    funext fun i => ((axisRotation R).rotation_vec x i).symm
  change (axisRotation R).mat (vecMulVec _ _) = vecMulVec _ _
  rw [SpatialSimilarity.mat, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hm]

private theorem reserveAxialTensor_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {P : Space3} (hP : R P = P) (k : Space3) :
    reserveAxialTensor P (R k) = (axisRotation R).mat (reserveAxialTensor P k) := by
  have h := entrance_TTproject_rotation R k (Matrix.of fun i j => P i * P j)
  rwa [reserveAxialRankOne_rotation, hP] at h

private theorem reserveAxial_screenMatrix (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) (k : Space3) :
    screenMatrix A k = ((axisRotation R).R.map Complex.ofReal) * projMatrix k := by
  ext i j
  have haxis (a : Axis) :
      (axis j - (k j / ‖k‖ ^ 2) • k) a = (if a = j then 1 else 0) - k a * k j / ‖k‖ ^ 2 := by
    simp [axis, PiLp.single_apply, PiLp.sub_apply, PiLp.smul_apply]
    ring
  have hs : screenMap A k j = R (axis j - (k j / ‖k‖ ^ 2) • k) := by
    simp [screenMap, hA]
  have hrot (x : Space3) : R x i = (axisRotation R).vec x i := (axisRotation R).rotation_vec x i
  simp only [screenMatrix, Matrix.of_apply, hs, hrot, SpatialSimilarity.vec,
    Matrix.mulVec, dotProduct, haxis, Matrix.mul_apply, Matrix.map_apply, projMatrix,
    Complex.ofReal_sum, Complex.ofReal_mul]

private theorem reserveAxialTT_transport (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) {P k : Space3} (hP : R P = P)
    (hk : k ≠ 0) :
    transportFibre A k (reserveAxialTT P k) = reserveAxialTT P (R k) := by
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
  have hT : tensorPart (reserveAxialTT P (R k)) = C * T * Cᵀ := by
    change (reserveAxialTensor P (R k)).map Complex.ofReal = _
    rw [reserveAxialTensor_rotation R hP k]
    change (((axisRotation R).R * reserveAxialTensor P k) * (axisRotation R).Rᵀ).map (Complex.ofRealHom : ℝ → ℂ) = _
    rw [Matrix.map_mul (f := Complex.ofRealHom), Matrix.map_mul (f := Complex.ofRealHom)]
    rfl
  have ht : tensorPart (transportFibre A k (reserveAxialTT P k)) =
      tensorPart (reserveAxialTT P (R k)) := by
    rw [transportFibre_tensor, reserveAxial_screenMatrix R A hA, hT]
    exact hmul
  funext a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · exact congrFun (congrFun ht i) j
  · rfl

private theorem reserveAxialFactor_transport (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) {P : Space3} (hP : R P = P)
    {n : ℕ} {q : Shell n} (hq : ∀ i, q i ≠ 0) (odd : Bool) (i k : Fin n) :
    spinAction (componentTransport A.L (q k)) (reserveAxialFactor P q odd i k) =
      reserveAxialFactor P (R ∘ q) odd i k := by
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
    exact reserveAxialTT_transport R A hA hP (hq k)

private theorem reserveAxialSpinColumn_transport (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) {P : Space3} (hP : R P = P)
    {n : ℕ} {q : Shell n} (hq : ∀ i, q i ≠ 0) (odd : Bool) (i : Fin n) :
    transport A.L q (reserveAxialSpinColumn P q odd i) =
      reserveAxialSpinColumn P (R ∘ q) odd i := by
  funext a
  simp only [transport, reserveAxialSpinColumn]
  simp_rw [← Finset.prod_mul_distrib]
  have hsum := Fintype.prod_sum (fun (k : Fin n) (b : Component) =>
    componentTransport A.L (q k) b (a k) * reserveAxialFactor P q odd i k b)
  rw [← hsum]
  change (∏ k, spinAction (componentTransport A.L (q k)) (reserveAxialFactor P q odd i k) (a k)) = _
  simp only [reserveAxialFactor_transport R A hA hP hq]

private theorem reserveAxialUnitSpin_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ p : Four, A.L p = (p.1, R p.2)) {P : Space3} (hP : R P = P)
    (e f : Space3) (a b : ℝ) (hab : a^2 + b^2 = 1)
    (he : R e = a • e + b • f) (hf : R f = -b • e + a • f)
    {n : ℕ} {q : Shell n} (hq : ∀ i, q i ≠ 0) (s : ℤ) (odd : Bool) (i : Fin n) :
    (reserveAxialUnitSpin P e f s odd (R ∘ q) i).ofLp =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) •
        transport A.L q (reserveAxialUnitSpin P e f s odd q i).ofLp := by
  have hnorm :
      ‖(WithLp.toLp 2 (reserveAxialSpinColumn P (R ∘ q) odd i) : ReserveSpinSpace n)‖ =
        ‖(WithLp.toLp 2 (reserveAxialSpinColumn P q odd i) : ReserveSpinSpace n)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← reserveAxialSpinColumn_transport R A hA hP hq]
    exact transport_lorentz_norm_sq A hq (reserveAxialSpinColumn_screen P hq odd i)
  simp only [reserveAxialUnitSpin, Function.comp_apply, hnorm]
  rw [reserveAxialPhase_rotate R e f (q i) a b hab he hf s]
  funext d
  change (((a : ℂ) + (b : ℂ) * Complex.I) ^ s * reserveAxialPhase e f s (q i)) * _ *
      reserveAxialSpinColumn P (R ∘ q) odd i d = _
  rw [← reserveAxialSpinColumn_transport R A hA hP hq]
  change _ = _ * transport A.L q (fun u => (_ * _) * (reserveAxialSpinColumn P q odd i u)) d
  rw [transport_const_mul]
  ring

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

/-- The character is written in forward coordinates: the value at a
rotated shape equals the character times the canonically transported value. -/
theorem reserveAxialColumn_rotate (C : Blocks M) (R : Space3 ≃ₗᵢ[ℝ] Space3) (L : Lorentz)
    (hL : ∀ p : Four, L.L p = (p.1, R p.2)) {P : Space3} (hP : R P = P)
    (e f : Space3) (a b : ℝ) (hab : a^2 + b^2 = 1)
    (he : R e = a • e + b • f) (hf : R f = -b • e + a • f)
    (D : Set ℝ) (s : ℤ) (odd : Bool) (q : Shell (m+4)) :
    let U := reserveAxialBand (c := c) C ϑ j m P D
    (reserveAxialColumn U P e f s odd (R ∘ q)).ofLp =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) •
        transport L.L q (reserveAxialColumn U P e f s odd q).ofLp := by
  let U := reserveAxialBand (c := c) C ϑ j m P D
  have hu : R ∘ q ∈ unitShapes (m+4) ∩ U ↔ q ∈ unitShapes (m+4) ∩ U :=
    and_congr (reserveAxialUnit_rotate R q) (reserveAxialBand_rotate C R hP q D)
  by_cases hq : q ∈ unitShapes (m+4) ∩ U
  · obtain ⟨i, _, hi⟩ := hq.2.2.2
    have hi' : reserveIsLargest (R ∘ q) i := by
      simpa only [reserveIsLargest, Function.comp_apply, R.norm_map] using hi
    dsimp only
    rw [reserveAxialColumn_eq (hu.2 hq) hi', reserveAxialColumn_eq hq hi]
    exact reserveAxialUnitSpin_rotate R L hL hP e f a b hab he hf hq.1.1 s odd i
  · dsimp only
    rw [reserveAxialColumn_zero (mt hu.1 hq), reserveAxialColumn_zero hq]
    funext i
    simp [transport]

end QG.Scalar.Scattering
