import QG.Scalar.Measurements.Area.Synthesis.SlotGeometry
import QG.Scalar.Measurements.Area.Synthesis.SlotExteriorWick
import QG.Scalar.Measurements.Area.Synthesis.SlotApplicationPrice

/-! The projected white monomial supplier on an orthonormal centre frame. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Physical QG.Scalar.Geometry.NativeCoherentAnalytic
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band} {L : ℝ}
  {ι : Type} [Fintype ι] {k n : ℕ}

def slotGeometricCoordinates (A : Shear c) (hL : 0 < L) (frame : ι → realFrameSpace)
    (U V : realFrameSpace →L[ℝ] realFrameSpace) (W : realFrameSpace → WickForm) :
    SlotCoordinateData ι where
  realLinear i := V (frame i) - U (frame i)
  wickLinear i := W (frame i)
  hessian i j := slotGeometricHessian A hL U V (frame i) (frame j)
  symmetric i j := slotGeometricHessian_symm A hL U V (frame i) (frame j)

def slotGeometricJets (A : Shear c) (hL : 0 < L) (frame : ι → realFrameSpace)
    (U V P : realFrameSpace →L[ℝ] realFrameSpace) (W : realFrameSpace → WickForm)
    (r s : Fin k → Fin n → ι → ℝ) (residual : Fin k → Fin n → WickForm)
    (exteriorReal exteriorImag : Fin k → realFrameSpace) (coeff : Fin k → Fin n → ℂ)
    (targetReal targetImag : realFrameSpace) : SlotJetData ι k n where
  ordinary := slotGeometricCoordinates A hL frame U V W
  centre i := U (frame i)
  first := r
  second := s
  firstTiny i m j := slotGeometricHessian A hL U V (frame j) (slotFrameAssemble frame (r i m)) -
    P (scaledShearVector A hL (slotFrameAssemble frame (r i m)) (frame j))
  firstWick := residual
  principal i m := P (scaledShearVector A hL (slotFrameAssemble frame (r i m))
    (slotFrameAssemble frame (s i m)))
  exteriorReal := exteriorReal
  exteriorImag := exteriorImag
  coeff := coeff
  targetReal := targetReal
  targetImag := targetImag

private theorem slot_geometric_row (A : Shear c) (hL : 0 < L) (frame : ι → realFrameSpace)
    (U V : realFrameSpace →L[ℝ] realFrameSpace) (W : realFrameSpace → WickForm)
    (v : ι → ℝ) (i : ι) :
    (slotGeometricCoordinates A hL frame U V W).hessianRow v i =
      slotGeometricHessian A hL U V (frame i) (slotFrameAssemble frame v) := by
  simp only [SlotCoordinateData.hessianRow, slotGeometricCoordinates, slotFrameAssemble, map_sum, map_smul]

theorem slot_geometric_markedTrace (A : Shear c) (hL : 0 < L) (frame : ι → realFrameSpace)
    (U V P : realFrameSpace →L[ℝ] realFrameSpace) (W : realFrameSpace → WickForm)
    (r s : Fin k → Fin n → ι → ℝ) (residual : Fin k → Fin n → WickForm)
    (exteriorReal exteriorImag : Fin k → realFrameSpace) (coeff : Fin k → Fin n → ℂ)
    (targetReal targetImag : realFrameSpace) (i : Fin k) (m : Fin n) :
    let J := slotGeometricJets A hL frame U V P W r s residual exteriorReal exteriorImag coeff
      targetReal targetImag
    J.ordinary.markedTrace J.centre (J.first i m) (J.firstTiny i m) =
      ∑ j, ⟪U (frame j), P (scaledShearVector A hL (slotFrameAssemble frame (r i m)) (frame j))⟫_ℝ := by
  simp only [SlotCoordinateData.markedTrace, slotGeometricJets, slot_geometric_row, sub_sub_cancel]

omit [Fintype ι] in
theorem slot_geometric_trace_entry (A : Shear c) (hL : 0 < L) (frame : ι → realFrameSpace)
    (U P : realFrameSpace →L[ℝ] realFrameSpace) (hP : IsSelfAdjoint P) (hPe : ∀ j, P (frame j) = 0)
    (r : realFrameSpace) (j : ι) :
    ⟪U (frame j), P (scaledShearVector A hL r (frame j))⟫_ℝ =
      ⟪U (frame j) - frame j, P (scaledShearVector A hL r (frame j))⟫_ℝ := by
  have hZero : ⟪frame j, P (scaledShearVector A hL r (frame j))⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hP.adjoint_eq, hPe, inner_zero_left]
  rw [inner_sub_left, hZero, sub_zero]

private theorem slot_geometric_wickValue (A : Shear c) (hL : 0 < L)
    (frame : ι → realFrameSpace) (U V : realFrameSpace →L[ℝ] realFrameSpace)
    (Q W : realFrameSpace → WickForm)
    (hQ : ∀ u x y, (Q u).B x y = -(scaledShear A hL u (U.adjoint x) (U.adjoint y))/(2*c.hbar))
    (hW : ∀ u x y, (W u).B x y = -(scaledShear A hL (V u) x y)/(2*c.hbar) - (Q u).B x y)
    (v : ι → ℝ) (x y : realFrameSpace) :
    (W (slotFrameAssemble frame v)).B x y = ∑ i, v i * (W (frame i)).B x y := by
  simp only [hW, hQ, slot_assembly_map V frame, slot_scaledShear_assemble_left, neg_div,
    ← sum_neg_distrib, sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem slot_geometric_wickCancellation (A : Shear c) (hL : 0 < L) (frame : ι → realFrameSpace)
    (U V P : realFrameSpace →L[ℝ] realFrameSpace) (hP : IsSelfAdjoint P)
    (Q W : realFrameSpace → WickForm)
    (hQ : ∀ u x y, (Q u).B x y = -(scaledShear A hL u (U.adjoint x) (U.adjoint y))/(2*c.hbar))
    (hW : ∀ u x y, (W u).B x y = -(scaledShear A hL (V u) x y)/(2*c.hbar) - (Q u).B x y)
    (r s : Fin k → Fin n → ι → ℝ) (residual : Fin k → Fin n → WickForm)
    (hResidual : ∀ i m x y, let u := slotFrameAssemble frame (r i m)
      (residual i m).B x y = (W u).B x y +
        (scaledShear A hL u (slotFrameProjection frame (U.adjoint x)) (P y) +
         scaledShear A hL u (P x) (slotFrameProjection frame (U.adjoint y)))/(2*c.hbar))
    (exteriorReal exteriorImag : Fin k → realFrameSpace) (coeff : Fin k → Fin n → ℂ)
    (targetReal targetImag : realFrameSpace) :
    (slotGeometricJets A hL frame U V P W r s residual exteriorReal exteriorImag coeff
      targetReal targetImag).WickCancellation c.hbar := by
  intro i m x y
  simp only [slotGeometricJets]
  change (residual i m).B x y - (∑ j, r i m j * (W (frame j)).B x y) = _
  let u := slotFrameAssemble frame (r i m)
  have hRx := hResidual i m x y
  have hWAt := slot_geometric_wickValue A hL frame U V Q W hQ hW (r i m) x y
  have hCross₁ := slot_geometric_cross A hL U P hP frame u x y
  have hCross₂ := (slot_scaledShear_swap₂ A hL u (P x) (slotFrameProjection frame (U.adjoint y))).trans
    (slot_geometric_cross A hL U P hP frame u y x)
  calc
    _ = (scaledShear A hL u (slotFrameProjection frame (U.adjoint x)) (P y) +
        scaledShear A hL u (P x) (slotFrameProjection frame (U.adjoint y)))/(2*c.hbar) := by
      linear_combination hRx + hWAt
    _ = _ := by
      simp only [slot_geometric_row, sub_sub_cancel, hCross₁, hCross₂, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun j _ => by ring

/-- The geometric slot supplier gives the normalized projected white column
in the pulled interval commutant. The Wick factors are generated by the
included exterior subspace, and the coefficient hypotheses are on the
actual Hilbert labels and fixed-basis Wick kernels. -/
theorem projected_white_monomial_of_geometric_slots [DecidableEq ι]
    (w : Field x) (B : FlatInverse e H I) (hB : B.inverse = (markedModeInverse c I).inverse)
    (species : Set Species) (A : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary (sectors x.F) b)
    {Y : Profile} (hY : B.Admitted Y) {a T R : ℝ} (q : ℕ)
    (hq : 1 ≤ q) (hL : 1 ≤ L) (hLa : L ≤ Real.exp a)
    (ha : 16 ≤ a) (hR : 12*a^2 ≤ R) (hk : (k : ℝ) ≤ a)
    (frame : ι → realFrameSpace) (hFrame : Orthonormal ℝ frame)
    (X : Submodule ℝ realFrameSpace) [X.HasOrthogonalProjection]
    (hExterior : ∀ (v : X) Y, chosen species Y → smoothList Y I.range → ⟪v.val,shift (B.test Y)⟫_ℝ = 0)
    (U V P : realFrameSpace →L[ℝ] realFrameSpace) (hU : ∀ v, U v ∈ X)
    (hV : ‖V‖ ≤ 2) (hP : IsSelfAdjoint P)
    (hWeyl : ∀ v, unitaryOp (pulledWeyl w L (whiteShiftAmplitude (V (slotFrameAssemble frame v)))) ∈
      commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L))
    (Q W : realFrameSpace → WickForm)
    (hQ : ∀ u x y, (Q u).B x y =
      -(scaledShear A (show 0 < L by linarith) u (U.adjoint x) (U.adjoint y))/(2*c.hbar))
    (hW : ∀ u x y, (W u).B x y =
      -(scaledShear A (show 0 < L by linarith) (V u) x y)/(2*c.hbar) - (Q u).B x y)
    (r s : Fin k → Fin n → ι → ℝ)
    (hr : ∀ i m, ‖slotFrameAssemble frame (r i m)‖ ≤ 1)
    (hs : ∀ i m, ‖slotFrameAssemble frame (s i m)‖ ≤ 1)
    (residual : Fin k → Fin n → WickForm)
    (hResidual : ∀ i m x y, let u := slotFrameAssemble frame (r i m)
      (residual i m).B x y = (W u).B x y +
        (scaledShear A (show 0 < L by linarith) u (slotFrameProjection frame (U.adjoint x)) (P y) +
         scaledShear A (show 0 < L by linarith) u (P x) (slotFrameProjection frame (U.adjoint y)))/(2*c.hbar))
    (extReal extImag : Fin k → X) (coeff : Fin k → Fin n → ℂ)
    (hTrace : ∀ i m,
      |∑ j, ⟪U (frame j), P (scaledShearVector A (show 0 < L by linarith)
        (slotFrameAssemble frame (r i m)) (frame j))⟫_ℝ| ≤ slotMarkedRadius a R)
    (hCoeff : ∀ i, ∑ m, ‖coeff i m‖ ≤ Real.exp (4*a^8*R))
    (hDim : (Fintype.card ι : ℝ) ≤ a^q) (hN : (n : ℝ) ≤ a^q) (hRadius : R ≤ a^q)
    (hQuantum : c.hbar⁻¹ ≤ a^q) (hSlack : 100*(a^(38*q+9 : ℕ))^7 ≤ Real.exp a) :
    let f := projectedAmplitude c hY.1 T
    let hf := projectedAmplitude_valid c hY.1 T
    let norm := max 1 (normAmp (B.test Y))
    let J := slotGeometricJets A (show 0 < L by linarith) frame U V P W r s residual
      (fun i => (extReal i).val) (fun i => (extImag i).val) coeff
      (norm⁻¹ • whiteImag f hf) ((-norm⁻¹) • whiteReal f hf)
    (∀ t, ‖J.linearLabels c.hbar t‖ ≤ SlotJetData.linearRadii a R t) →
    (∀ t, (∑' ij : ℕ × ℕ, (J.wickLabels t).matrix b ij.1 ij.2 ^ 2) ≤
      (SlotJetData.wickRadii a R t)^2) →
    ∃ op : Op x.H,
      op ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
      ‖((sectors x.F).gaussian b).symm
        (sqRep Gaussian.law (fun y => whiteMonomialCoordinate b f hf norm y ^ k)) - op x.F.o‖ ≤
          Real.exp (-a^2) ∧ Real.log (1 + ‖op‖) ≤ a^(2*(38*q+9)+18 : ℕ) := by
  classical
  intro f hf norm J hLin hWick
  let hL₀ : 0 < L := by linarith
  let u := slotFrameAssemble frame
  let iCentre (j : ι) : X := ⟨U (frame j), hU _⟩
  let iLeft (i : Fin k) (t : Bool) := if t then extImag i else extReal i
  let iU (v : ι → ℝ) : X := ⟨U (u v), hU _⟩
  let iCorrected (v : ι → ℝ) : X := ⟨U (scaledShearVector A hL₀ (u v) (u v)), hU _⟩
  have hExteriorQ (v : ι → ℝ) : ∀ z ∈ Xᗮ, ∀ y, (Q (u v)).B z y = 0 := by
    intro z hz y
    calc
      _ = -(scaledShear A hL₀ (u v) (U.adjoint z) (U.adjoint y))/(2*c.hbar) := hQ _ _ _
      _ = 0 := by
        simp only [slot_adjoint_orthogonal_zero X U hU z hz, scaledShear_apply, map_zero,
          zero_apply, mul_zero, neg_zero, zero_div]
  choose g φ hg hφ hRep using fun v : ι → ℝ => slot_exterior_wick_approx X b (Q (u v)) (hExteriorQ v)
  have hUp := slot_application_caps (ι := ι) hq ha hk hDim hN hRadius
    (show 0 ≤ R by nlinarith only [hR, sq_nonneg a])
  have hPow : a^q ≤ a^(38*q+9 : ℕ) := pow_le_pow_right₀ (by linarith only [ha]) (by omega)
  have hConst : (8 : ℝ) ≤ a^(38*q+9 : ℕ) := by
    calc
      _ ≤ a := by linarith only [ha]
      _ ≤ _ := le_self_pow₀ (by linarith only [ha]) (by omega)
  apply projected_white_monomial_of_deterministic_slots w B hB species A b hBoundary hY
    (38*q+9) hL hLa ha hR hk J
    (fun i m => slot_frame_direction frame hFrame (hr i m))
    (fun i m => slot_frame_direction frame hFrame (hs i m))
    (slot_geometric_wickCancellation A hL₀ frame U V P hP Q W hQ hW r s residual hResidual _ _ _ _ _)
    ?_ hLin hWick hCoeff (fun v : X => v.val) hExterior iCentre (fun _ => rfl)
    iLeft (fun _ => rfl) (fun _ => rfl) iU iCorrected (V ∘ u) (Q ∘ u)
    ?_ (by positivity : 0 ≤ 2*(Fintype.card ι : ℝ)) ?_ hWeyl ?_ ?_ ?_
    g hg φ hφ hRep (hDim.trans hPow) (hN.trans hPow) (hRadius.trans hPow)
    (hQuantum.trans hPow) hConst hSlack rfl rfl hUp.1 hUp.2
  · intro i m
    rw [show J.ordinary.markedTrace J.centre (J.first i m) (J.firstTiny i m) = _ from
      slot_geometric_markedTrace A hL₀ frame U V P W r s residual _ _ coeff _ _ i m]
    exact hTrace i m
  · intro v
    exact slot_assembly_map U frame v
  · intro v
    change ‖V (u v)‖ ≤ _
    calc
      _ ≤ ‖V‖ * ‖u v‖ := V.le_opNorm _
      _ ≤ 2 * ((Fintype.card ι : ℝ) * ‖v‖) :=
        mul_le_mul hV (slot_frame_norm frame hFrame v) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · intro v
    change V (u v) - U (u v) = ∑ j, v j • (V (frame j) - U (frame j))
    calc
      _ = slotFrameAssemble (fun j => V (frame j)) v - slotFrameAssemble (fun j => U (frame j)) v :=
        congrArg₂ (· - ·) (slot_assembly_map V frame v) (slot_assembly_map U frame v)
      _ = _ := by simp only [slotFrameAssemble, smul_sub, sum_sub_distrib]
  · intro v y z
    rw [physicalCenteredWick_kernel]
    exact (hW (u v) y z).symm.trans
      (slot_geometric_wickValue A hL₀ frame U V Q W hQ hW v y z)
  · intro v
    change scaledShearVector A hL₀ (V (u v)) (V (u v)) -
      U (scaledShearVector A hL₀ (u v) (u v)) =
      ∑ i, v i • ∑ j, v j • slotGeometricHessian A hL₀ U V (frame i) (frame j)
    exact slot_hessian_finite (slotGeometricHessian A hL₀ U V) frame v v

end QG.Scalar.Measurements.Area.Synthesis
