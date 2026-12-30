import QG.Scalar.Measurements.Area.Synthesis.SlotApplication
import QG.Scalar.Measurements.Area.Synthesis.SlotKernelForms
import QG.Scalar.Measurements.Area.Synthesis.SlotKernelRates

/-! The slot approximation with the Wick and jet estimates derived
from the infrared kernel, the projection identities and single-slot fit. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Physical QG.Scalar.Geometry.NativeCoherentAnalytic
open QG.Scalar.Measurements.Area.LowBlock
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

section Hilbert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem slot_projection_commutes (A e : E →L[ℝ] E)
    (hA : IsSelfAdjoint A) (he : IsSelfAdjoint e)
    (hAe : ∀ x, A (e x) = e x) (x : E) : e (A x) = e x := by
  have h := congrArg (fun T : E →L[ℝ] E => T.adjoint)
    (show A.comp e = e from ContinuousLinearMap.ext hAe)
  rw [ContinuousLinearMap.adjoint_comp, hA.adjoint_eq, he.adjoint_eq] at h
  exact DFunLike.congr_fun h x

private theorem slot_adjoint_close (U A : E →L[ℝ] E) (hA : IsSelfAdjoint A) :
    ‖U.adjoint-A‖ = ‖U-A‖ := by
  calc
    _ = ‖(U-A).adjoint‖ := by rw [map_sub, hA.adjoint_eq]
    _ = _ := ContinuousLinearMap.adjoint.norm_map _

omit [CompleteSpace E] in
private theorem slot_close_apply (U A : E →L[ℝ] E) (x : E) (δ : ℝ)
    (hd : ‖U-A‖ ≤ δ) (hx : ‖x‖ ≤ 1) (hA : A x = x) :
    ‖U x-x‖ ≤ δ := by
  have hEq : U x - x = (U-A) x := by rw [sub_apply, hA]
  rw [hEq]
  exact ((U-A).le_opNorm x).trans ((mul_le_mul hd hx (norm_nonneg _)
    ((norm_nonneg _).trans hd)).trans_eq (mul_one _))

end Hilbert

variable {c : Constants} {x : Realized c} {bg : QG.Canonical.Background x}
  {I : Band} {H : Harmonics} {L : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ}

private theorem slot_frame_project_assembly (frame : ι → realFrameSpace) (hFrame : Orthonormal ℝ frame)
    (v : ι → ℝ) : slotFrameProjection frame (slotFrameAssemble frame v) = slotFrameAssemble frame v := by
  unfold slotFrameProjection
  exact congrArg (slotFrameAssemble frame) (funext (slot_frame_coordinate frame hFrame v))

private theorem slot_frame_project_basis (frame : ι → realFrameSpace) (hFrame : Orthonormal ℝ frame)
    (i : ι) : slotFrameProjection frame (frame i) = frame i := by
  have h : slotFrameAssemble frame (fun j => if j = i then 1 else 0) = frame i := by
    unfold slotFrameAssemble
    simp only [ite_smul, one_smul, zero_smul]
    rw [sum_eq_single i]
    · exact ite_eq_left rfl
    · intro j _ hj
      exact ite_eq_right hj
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  exact h ▸ slot_frame_project_assembly frame hFrame (fun j => if j = i then 1 else 0)

/-- The geometric supplier from a polynomial-size orthonormal infrared
centre, the marked kernel estimates and the physical single-slot fit. -/
theorem projected_white_monomial_of_infrared_slots
    (w : Field x) (B : FlatInverse bg H I) (hB : B.inverse = (markedModeInverse c I).inverse)
    (species : Set Species) (shear : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = shear.boundary (sectors x.F) b)
    {Y : Profile} (hY : B.Admitted Y) {a T R : ℝ} (q : ℕ)
    (hq : 1 ≤ q) (hL : 1 ≤ L) (hLa : L ≤ Real.exp a)
    (ha : 16 ≤ a) (hR : 12*a^2 ≤ R) (hk : (k : ℝ) ≤ a)
    (frame : ι → realFrameSpace) (hFrame : Orthonormal ℝ frame)
    (X : Submodule ℝ realFrameSpace) [X.HasOrthogonalProjection]
    (hExterior : ∀ (v : X) Y, chosen species Y → smoothList Y I.range → ⟪v.val,shift (B.test Y)⟫_ℝ = 0)
    (D P A e U V : realFrameSpace →L[ℝ] realFrameSpace)
    (hDSelf : IsSelfAdjoint D) (hPSelf : IsSelfAdjoint P)
    (hASelf : IsSelfAdjoint A) (heSelf : IsSelfAdjoint e)
    (hP : ‖P‖ ≤ 1) (hA : ‖A‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (hDA : ∀ u, D u = A u + P u) (hAe : ∀ u, A (e u) = e u)
    (hPe : ∀ u, P (e u) = 0) (hDe : ∀ u, D (e u) = e u)
    (heFrame : ∀ u, e u = slotFrameProjection frame u)
    (hU : ∀ u, U u ∈ X) (hUnorm : ‖U‖ ≤ 1) (hVnorm : ‖V‖ ≤ 1)
    (hWeyl : ∀ v, unitaryOp (pulledWeyl w L (whiteShiftAmplitude (V (slotFrameAssemble frame v)))) ∈
      commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L))
    (hUdiff : ‖U-A‖ ≤ Real.exp (-17*(a^16*R)/20))
    (hVdiff : ‖V-A‖ ≤ Real.exp (-17*(a^16*R)/20))
    (hGlobal : ∀ d, SquareBound b (scaledKernel shear (show 0 < L by linarith) d) (Real.exp (2*a)*‖d‖))
    (hInfrared : ∀ d, D d = d →
      SquareBound b (scaledKernel shear (show 0 < L by linarith) d) (Real.exp (-17*R/20)*‖d‖))
    (r s : Fin k → Fin n → ι → ℝ)
    (hr : ∀ i m, ‖slotFrameAssemble frame (r i m)‖ ≤ 1)
    (hs : ∀ i m, ‖slotFrameAssemble frame (s i m)‖ ≤ 1)
    (hMarked : ∀ i m,
      let K := scaledKernel shear (show 0 < L by linarith) (slotFrameAssemble frame (r i m))
      (∀ u v, K (D u) (D v) = K u v) ∧
      (∀ u v, K (P u) (P v) = 0) ∧
      SquareBound b (K.bilinearComp P (A-e)) (Real.exp (-(a^16*R))))
    (hOff : ∀ i j, i ≠ j → ∀ m p,
      let B' := scaledShearVector shear (show 0 < L by linarith) (slotFrameAssemble frame (r i m))
      B' (slotFrameAssemble frame (r j p)) = 0 ∧ B' (slotFrameAssemble frame (s j p)) = 0)
    (extReal extImag : Fin k → X) (coeff : Fin k → Fin n → ℂ)
    (hExtR : ∀ i, ‖(extReal i).val‖ ≤ Real.exp (4*a^8*R))
    (hExtI : ∀ i, ‖(extImag i).val‖ ≤ Real.exp (4*a^8*R))
    (hCoeff : ∀ i, ∑ m, ‖coeff i m‖ ≤ Real.exp (4*a^8*R))
    (hDim : (Fintype.card ι : ℝ) ≤ a^q) (hN : (n : ℝ) ≤ a^q) (hRadius : R ≤ a^q)
    (hQuantum : c.hbar⁻¹ ≤ a^q) (hSlack : 100*(a^(38*q+9 : ℕ))^7 ≤ Real.exp a) :
    let f := projectedAmplitude c hY.1 T
    let hf := projectedAmplitude_valid c hY.1 T
    let norm := max 1 (normAmp (B.test Y))
    let targetReal := norm⁻¹ • whiteImag f hf
    let targetImag := (-norm⁻¹) • whiteReal f hf
    let p := fun i m => P (scaledShearVector shear (show 0 < L by linarith)
      (slotFrameAssemble frame (r i m)) (slotFrameAssemble frame (s i m)))
    ‖targetReal‖ ≤ 1 → ‖targetImag‖ ≤ 1 →
    (∀ i, ‖(extReal i).val + (∑ m, ((coeff i m).re/c.hbar) • p i m) - targetReal‖ ≤ Real.exp (-a^5)) →
    (∀ i, ‖(extImag i).val + (∑ m, ((coeff i m).im/c.hbar) • p i m) - targetImag‖ ≤ Real.exp (-a^5)) →
    ∃ op : Op x.H,
      op ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
      ‖((sectors x.F).gaussian b).symm
        (sqRep Gaussian.law (fun y => whiteMonomialCoordinate b f hf norm y ^ k)) - op x.F.o‖ ≤
          Real.exp (-a^2) ∧ Real.log (1 + ‖op‖) ≤ a^(2*(38*q+9)+18 : ℕ) := by
  classical
  intro f hf norm targetReal targetImag p hTargetR hTargetI hFitR hFitI
  let hL₀ : 0 < L := zero_lt_one.trans_le hL
  let u := slotFrameAssemble frame
  let S := a^16*R
  let δ := Real.exp (-17*S/20)
  let η := Real.exp (-17*R/20)
  let ε := Real.exp (-S)
  let F := Real.exp a
  let G := Real.exp (2*a)
  let M := 10*Real.exp (4*a)
  let α : ℝ := 1/(2*c.hbar)
  let K := scaledKernel shear hL₀
  let C := scaledShearVector shear hL₀
  let Hess := slotGeometricHessian shear hL₀ U V
  let Q := slotKernelQ shear hL₀ U
  let W := slotKernelW shear hL₀ U V
  let residual := fun i m => slotKernelResidual shear hL₀ U V P e (u (r i m))
  let J := slotGeometricJets shear hL₀ frame U V P W r s residual
    (fun i => (extReal i).val) (fun i => (extImag i).val) coeff targetReal targetImag
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hR
  have hRS : R ≤ S := le_mul_of_one_le_left hR₀ (one_le_pow₀ (by linarith only [ha]))
  have hδ : δ ≤ η := Real.exp_le_exp.mpr (by linarith only [hRS])
  have hη : η ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hR₀])
  have hε : ε ≤ δ := Real.exp_le_exp.mpr (by linarith only [hR₀.trans hRS])
  have hOrd : M*η ≤ slotOrdinaryRadius R := slot_geometric_absorb ha hR
  have hMark : M*δ ≤ slotMarkedRadius a R := slot_geometric_absorb ha (hR.trans hRS)
  have hQExp : a^q ≤ F := slot_geometric_pow_le_exp ha hSlack
  have hF : 1 ≤ F := Real.one_le_exp (by linarith only [ha])
  have hG : G = F^2 := by simp only [F, G, ← Real.exp_nat_mul, Nat.cast_ofNat]
  have hM : M = 10*F^4 := by simp only [F, M, ← Real.exp_nat_mul, Nat.cast_ofNat]
  have hPow (t : ℕ) (ht : t ≤ 4) : F^t ≤ F^4 := pow_le_pow_right₀ hF ht
  have h1M : 1 ≤ M := by rw [hM]; linarith only [hPow 0 (by decide), pow_nonneg (by positivity : 0 ≤ F) 4]
  have h2M : 2 ≤ M := by linarith only [h1M, hM, one_le_pow₀ hF (n := 4)]
  have hFM : F ≤ M := by
    have hh : F ≤ F^4 := by simpa only [pow_one] using hPow 1 (by decide)
    linarith only [hh, hM, pow_nonneg (by positivity : 0 ≤ F) 4]
  have hCM : 3*G+2 ≤ M := by
    have hh : G ≤ F^4 := hG.trans_le (hPow 2 (by decide))
    linarith only [hh, hM, one_le_pow₀ hF (n := 4)]
  have hFCM : F*(6+G) ≤ M := by
    have h1 : F ≤ F^4 := by simpa only [pow_one] using hPow 1 (by decide)
    have h3 : F^3 ≤ F^4 := hPow 3 (by decide)
    rw [hM, hG]
    nlinarith only [h1, h3, pow_nonneg (by positivity : 0 ≤ F) 4]
  have hα : 0 ≤ α := by dsimp [α]; positivity [c.quantum]
  have hαF : |α| ≤ F := by
    rw [abs_of_nonneg hα]
    have hh : α ≤ c.hbar⁻¹ := by
      dsimp only [α]
      rw [one_div, mul_inv_rev]
      exact mul_le_of_le_one_right (inv_nonneg.mpr c.quantum.le) (by norm_num)
    exact hh.trans (hQuantum.trans hQExp)
  have hEFrame (i : ι) : e (frame i) = frame i :=
    (heFrame _).trans (slot_frame_project_basis frame hFrame i)
  have hEU (v : ι → ℝ) : e (u v) = u v :=
    (heFrame _).trans (slot_frame_project_assembly frame hFrame v)
  have hFix {z : realFrameSpace} (hz : e z = z) : A z = z ∧ D z = z ∧ P z = 0 := by
    exact ⟨hz ▸ hAe z, hz ▸ hDe z, hz ▸ hPe z⟩
  have hUclose {z : realFrameSpace} (hEz : e z = z) (hz : ‖z‖ ≤ 1) : ‖U z-z‖ ≤ δ :=
    slot_close_apply U A z δ hUdiff hz (hFix hEz).1
  have hVclose {z : realFrameSpace} (hEz : e z = z) (hz : ‖z‖ ≤ 1) : ‖V z-z‖ ≤ δ :=
    slot_close_apply V A z δ hVdiff hz (hFix hEz).1
  have hRel {z : realFrameSpace} (hEz : e z = z) (hz : ‖z‖ ≤ 1) : ‖V z-U z‖ ≤ 2*δ := by
    calc
      ‖V z-U z‖ = ‖(V z-z)-(U z-z)‖ := by congr 1; abel
      _ ≤ ‖V z-z‖ + ‖U z-z‖ := norm_sub_le _ _
      _ ≤ _ := by linarith only [hVclose hEz hz, hUclose hEz hz]
  have hHnorm (v z : realFrameSpace) : ‖C v z‖ ≤ G*(‖v‖*‖z‖) := by
    simpa only [mul_assoc] using scaledKernel_vector_bound shear hL₀ v z (hGlobal v)
  have hSmall {v : realFrameSpace} (hEv : e v = v) (hv : ‖v‖ ≤ 1) :
      SquareBound b (K v) η :=
    (hInfrared v (hFix hEv).2.1).mono (mul_le_of_le_one_right (Real.exp_nonneg _) hv)
  have hSmallVec {v z : realFrameSpace} (hEv : e v = v) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      ‖C v z‖ ≤ η :=
    (scaledKernel_vector_bound shear hL₀ v z (hSmall hEv hv)).trans
      (mul_le_of_le_one_right (Real.exp_nonneg _) hz)
  have hHErr {v z : realFrameSpace} (hEv : e v = v) (hEz : e z = z) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      ‖Hess v z - (C v z - A (C v z))‖ ≤ 3*G*δ :=
    slot_bilinear_perturbation (slotShearVectorBilinear shear hL₀) (Real.exp_nonneg _) hHnorm
      A U V hVnorm hUdiff hVdiff v z hv hz (hFix hEv).1 (hFix hEz).1
  have hHess {v z : realFrameSpace} (hEv : e v = v) (hEz : e z = z) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      ‖Hess v z‖ ≤ slotOrdinaryRadius R := by
    have hCorr : ‖C v z - A (C v z)‖ ≤ 2*η := by
      have hA' := (A.le_opNorm (C v z)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hA)
      exact (norm_sub_le _ _).trans (by linarith only [hA', hSmallVec hEv hv hz])
    calc
      ‖Hess v z‖ = ‖(Hess v z - (C v z - A (C v z))) + (C v z - A (C v z))‖ := by
        rw [sub_add_cancel]
      _ ≤ 3*G*δ+2*η := (norm_add_le _ _).trans (add_le_add (hHErr hEv hEz hv hz) hCorr)
      _ ≤ (3*G+2)*η := by
        linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ 3*G by positivity)]
      _ ≤ M*η := mul_le_mul_of_nonneg_right hCM (Real.exp_nonneg _)
      _ ≤ _ := hOrd
  have hPVec {v z : realFrameSpace} (hEv : e v = v) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      ‖P (C v z)‖ ≤ η :=
    ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans (hSmallVec hEv hv hz)
  have hMarkedHess (i : Fin k) (m : Fin n) {z : realFrameSpace} (hEz : e z = z) (hz : ‖z‖ ≤ 1) :
      ‖Hess (u (r i m)) z - P (C (u (r i m)) z)‖ ≤ slotMarkedRadius a R := by
    have hBfix : D (C (u (r i m)) z) = C (u (r i m)) z := by
      apply ext_inner_right ℝ
      intro y
      rw [← ContinuousLinearMap.adjoint_inner_right, hDSelf.adjoint_eq]
      simp only [C, scaledKernel_inner]
      have hh := (hMarked i m).1 z y
      rwa [(hFix hEz).2.1] at hh
    have hBP : P (C (u (r i m)) z) = C (u (r i m)) z - A (C (u (r i m)) z) := by
      rw [hDA] at hBfix
      calc
        P (C (u (r i m)) z) = A (C (u (r i m)) z) + P (C (u (r i m)) z) - A (C (u (r i m)) z) := by abel
        _ = _ := by rw [hBfix]
    rw [hBP]
    exact (hHErr (hEU _) hEz (hr i m) hz).trans
      ((mul_le_mul_of_nonneg_right (by linarith only [hCM]) (Real.exp_nonneg _)).trans hMark)
  have hTrace (i : Fin k) (m : Fin n) :
      |∑ j, ⟪U (frame j), P (C (u (r i m)) (frame j))⟫_ℝ| ≤ slotMarkedRadius a R := by
    have hTraceEntry (j : ι) : |⟪U (frame j),P (C (u (r i m)) (frame j))⟫_ℝ| ≤ δ := by
      rw [slot_geometric_trace_entry shear hL₀ frame U P hPSelf (fun j => (hFix (hEFrame j)).2.2)]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hUclose (hEFrame j) (hFrame.norm_eq_one j).le)
          ((hPVec (hEU _) (hr i m) (hFrame.norm_eq_one j).le).trans hη)
          (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_one _))
    change ‖∑ j, ⟪U (frame j), P (C (u (r i m)) (frame j))⟫_ℝ‖ ≤ _
    calc
      _ ≤ ∑ j : ι, δ := (norm_sum_le _ _).trans (sum_le_sum fun j _ => hTraceEntry j)
      _ = (Fintype.card ι : ℝ)*δ := by simp only [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ M*δ := mul_le_mul_of_nonneg_right (hDim.trans (hQExp.trans hFM)) (Real.exp_nonneg _)
      _ ≤ _ := hMark
  have hWickOrd (j : ι) : SquareBound b (W (frame j)).B (slotOrdinaryRadius R) := by
    have hj := (hFrame.norm_eq_one j).le
    have h := slotKernelW_square shear hL₀ b G η δ hGlobal (frame j)
      (hSmall (hEFrame j) hj) U V hUnorm (hVclose (hEFrame j) hj)
    apply h.mono
    change |α| *(2*η+G*δ) ≤ _
    calc
      _ ≤ F*((2+G)*η) := by
        gcongr
        linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ G by positivity)]
      _ ≤ M*η := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hFCM, show 0 ≤ F by positivity])
          (Real.exp_nonneg _)
      _ ≤ _ := hOrd
  have hWickMark (i : Fin k) (m : Fin n) :
      SquareBound b (residual i m).B (slotMarkedRadius a R) := by
    have h := hMarked i m
    have hUadj : ‖U.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map U).trans_le hUnorm
    have hUadjDiff : ‖U.adjoint-A‖ ≤ δ := (slot_adjoint_close U A hASelf).trans_le hUdiff
    have hR' := slotKernelResidual_square shear hL₀ b G η δ ε hGlobal (u (r i m))
      (hSmall (hEU _) (hr i m)) D P A e U V hDA (slot_projection_commutes A e hASelf heSelf hAe)
      h.1 h.2.1 h.2.2 hUadj hA hP he hUadjDiff (hVclose (hEU _) (hr i m))
    apply hR'.mono
    change |α| *(4*η*δ+2*ε+G*δ) ≤ _
    calc
      _ ≤ F*((6+G)*δ) := by
        gcongr
        linarith only [hε, mul_le_mul_of_nonneg_right hη (Real.exp_nonneg (-17*S/20))]
      _ ≤ M*δ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hFCM (Real.exp_nonneg _)
      _ ≤ _ := hMark
  refine projected_white_monomial_of_geometric_slots w B hB species shear b hBoundary hY q hq
    hL hLa ha hR hk frame hFrame X hExterior U V P hU (hVnorm.trans (by norm_num)) hPSelf hWeyl
    Q W (slotKernelQ_apply shear hL₀ U) (slotKernelW_apply shear hL₀ U V) r s hr hs residual ?_
    extReal extImag coeff hTrace hCoeff hDim hN hRadius hQuantum hSlack ?_ ?_
  · intro i m v z
    dsimp only [residual, u]
    simpa only [heFrame] using slotKernelResidual_apply shear hL₀ U V P e (u (r i m)) v z
  · change ∀ t, ‖J.linearLabels c.hbar t‖ ≤ _
    intro t
    cases t with
    | centre j =>
      change ‖U (frame j)‖ ≤ 2
      have h : ‖U (frame j)‖ ≤ ‖U‖ := by
        simpa only [hFrame.norm_eq_one, mul_one] using U.le_opNorm (frame j)
      exact h.trans (hUnorm.trans (by norm_num))
    | real j =>
      exact (hRel (hEFrame j) (hFrame.norm_eq_one j).le).trans
        ((mul_le_mul h2M hδ (Real.exp_nonneg _) (by positivity)).trans hOrd)
    | hessian i j =>
      exact hHess (hEFrame i) (hEFrame j) (hFrame.norm_eq_one i).le (hFrame.norm_eq_one j).le
    | firstReal i m =>
      have h := hRel (hEU (r i m)) (hr i m)
      change ‖∑ j, r i m j • (V (frame j)-U (frame j))‖ ≤ _
      rw [show (∑ j, r i m j • (V (frame j)-U (frame j))) = V (u (r i m)) - U (u (r i m)) by
        calc
          _ = slotFrameAssemble (fun j => V (frame j)) (r i m) -
              slotFrameAssemble (fun j => U (frame j)) (r i m) := by
            simp only [slotFrameAssemble, smul_sub, sum_sub_distrib]
          _ = _ := congrArg₂ (· - ·) (slot_assembly_map V frame (r i m)).symm
            (slot_assembly_map U frame (r i m)).symm]
      exact h.trans ((mul_le_mul_of_nonneg_right h2M (Real.exp_nonneg _)).trans hMark)
    | firstTiny i m j =>
      change ‖Hess (frame j) (u (r i m)) - P (C (u (r i m)) (frame j))‖ ≤ _
      rw [slotGeometricHessian_symm shear hL₀ U V]
      exact hMarkedHess i m (hEFrame j) (hFrame.norm_eq_one j).le
    | principal i m =>
      exact (hPVec (hEU _) (hr i m) (hs i m)).trans
        ((le_mul_of_one_le_left (Real.exp_nonneg _) h1M).trans hOrd)
    | own i m =>
      change ‖(∑ t, r i m t • ∑ j, s i m j • Hess (frame t) (frame j)) - p i m‖ ≤ _
      rw [← slot_hessian_finite Hess frame]
      exact hMarkedHess i m (hEU _) (hs i m)
    | off i m j p t =>
      by_cases hij : i = j
      · simp only [SlotJetData.linearLabels, ite_eq_left hij, norm_zero, SlotJetData.linearRadii]
        exact Real.exp_nonneg _
      · have hZ := hOff i j hij m p
        cases t
        · simp only [SlotJetData.linearLabels, ite_eq_right hij, Bool.false_eq_true, ↓reduceIte]
          change ‖∑ t, r i m t • ∑ l, r j p l • Hess (frame t) (frame l)‖ ≤ _
          rw [← slot_hessian_finite Hess frame]
          have hZero : C (u (r i m)) (u (r j p)) = 0 := hZ.1
          have h := hMarkedHess i m (hEU (r j p)) (hr j p)
          rw [hZero, map_zero, sub_zero] at h
          exact h
        · simp only [SlotJetData.linearLabels, ite_eq_right hij, ↓reduceIte]
          change ‖∑ t, r i m t • ∑ l, s j p l • Hess (frame t) (frame l)‖ ≤ _
          rw [← slot_hessian_finite Hess frame]
          have hZero : C (u (r i m)) (u (s j p)) = 0 := hZ.2
          have h := hMarkedHess i m (hEU (s j p)) (hs j p)
          rw [hZero, map_zero, sub_zero] at h
          exact h
    | exterior i t =>
      cases t
      · exact hExtR i
      · exact hExtI i
    | fit i t =>
      cases t
      · exact hFitR i
      · exact hFitI i
    | target t =>
      cases t
      · exact hTargetR
      · exact hTargetI
  · change ∀ t, (∑' ij : ℕ × ℕ, (J.wickLabels t).matrix b ij.1 ij.2 ^ 2) ≤ _
    intro t
    cases t with
    | ordinary i => exact (hWickOrd i).cost
    | first i m => exact (hWickMark i m).cost

end QG.Scalar.Measurements.Area.Synthesis
