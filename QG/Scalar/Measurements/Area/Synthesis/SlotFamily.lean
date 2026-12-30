import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyData
import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyFit
import QG.Scalar.Measurements.Area.Synthesis.SlotKernel
import QG.Scalar.Measurements.Area.Synthesis.Upper
import QG.Scalar.Measurements.Area.Exterior.Targets

/-! The exterior projections and radial fits supply the slot theorem
on the actual measured commutant, uniformly in the physical scale. -/

noncomputable section

open Filter MeasureTheory Finset QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Physical QG.Scalar.Geometry.NativeCoherentAnalytic
open QG.Scalar.Measurements.Area.LowBlock QG.Scalar.Measurements.Area.Exterior
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

private theorem slot_fit_norm {c : Constants} (shear : Shear c) {L β a R : ℝ}
    (hL : 0 < L) {b : WhiteBasis} {J : Type} [Fintype J] (M : ℕ)
    (ha : 16 ≤ a) (hR : a^100 ≤ R) (hbar : c.hbar⁻¹ ≤ Real.exp a)
    (r s : J → realFrameSpace) (coeff : J → ℂ) (g : ℂ → ℝ)
    (hg : ∀ z, ‖g z‖ ≤ ‖z‖)
    (hCoeff : ∑ j, ‖coeff j‖ ≤ Real.exp (((⌈a^8⌉₊ : ℝ)+2+1/16)*R))
    (hr : ∀ j, SquareBound b (scaledKernel shear hL (r j)) (Real.exp (-17*R/20)))
    (hs : ∀ j, ‖s j‖ ≤ 1) :
    ‖∑ j, (g (coeff j)/c.hbar) • whiteMomentProjection β M
        (scaledShearVector shear hL (r j) (s j))‖ ≤
      Real.exp (((⌈a^8⌉₊ : ℝ)+5/4)*R) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, ‖coeff j‖ * (c.hbar⁻¹ * Real.exp (-17*R/20)) := by
      apply sum_le_sum
      intro j _
      have hVec := (scaledKernel_vector_bound shear hL (r j) (s j) (hr j)).trans
        (mul_le_of_le_one_right (Real.exp_nonneg _) (hs j))
      let v := scaledShearVector shear hL (r j) (s j)
      have hP := ((whiteMomentProjection β M).le_opNorm v).trans
        (mul_le_of_le_one_left (norm_nonneg v) (slot_moment_norm_le β M))
      rw [norm_smul, norm_div, Real.norm_of_nonneg c.quantum.le, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hg _) (inv_nonneg.mpr c.quantum.le))
        (hP.trans hVec) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr c.quantum.le))
    _ = c.hbar⁻¹ * (∑ j, ‖coeff j‖) * Real.exp (-17*R/20) := by
      rw [← sum_mul]
      ring
    _ ≤ Real.exp a * Real.exp (((⌈a^8⌉₊ : ℝ)+2+1/16)*R)*Real.exp (-17*R/20) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hbar hCoeff (sum_nonneg fun j _ => norm_nonneg _) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ ≤ _ := (slot_family_coeff_budget ha hR).2.1

variable {c : Constants} {x : Realized c} {bg : QG.Canonical.Background x} {I : Band}

/-- A uniform polynomial-size supplier of the physical pairs implies the
literal monomial approximation on the assigned vacuum column. -/
theorem whiteApproximation_of_infrared_pairs
    (w : Field x) (B : FlatInverse bg Barriers.modes I)
    (hB : B.inverse = (markedModeInverse c I).inverse)
    (species : Set Species) (shear : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = shear.boundary (sectors x.F) b)
    {Y : Profile} (hY : B.Admitted Y) (q : ℕ) (hq : 1 ≤ q)
    (hPairs : ∀ᶠ a : ℝ in atTop, ∀ L ≥ (1 : ℝ), ∀ hL : 0 < L,
      1+Real.log L ≤ a → ∀ k : ℕ, (k : ℝ) ≤ a →
      ∀ y₀ y₁ : realFrameSpace, ‖y₀‖ ≤ 1 → ‖y₁‖ ≤ 1 →
        whiteInfraredCut a y₀ = y₀ → whiteInfraredCut a y₁ = y₁ →
        (∀ j, a < (j.degree : ℝ) → whiteRadialEquiv y₀ j = 0 ∧ whiteRadialEquiv y₁ j = 0) →
        InfraredPairs shear b q hL a k y₀ y₁) :
    WhiteApproximation w B b species hY := by
  classical
  let cap := max 0 (2*I.B+|2*I.center|)
  obtain ⟨C₁, hC₁, hCorrection⟩ := whiteExteriorCorrection_rate cap (le_max_left _ _)
  obtain ⟨C₂, hC₂, hSmall⟩ := scaledKernel_infrared shear
  let G := 6 * Real.sqrt (contractionCost shear.C / 2^shear.cut.first)
  have hScales : ∀ᶠ a : ℝ in atTop, ∀ L ≥ (1 : ℝ), 1+Real.log L ≤ a →
      ∀ T ≥ (2 : ℝ), T ≤ a → ∀ k : ℕ, (k : ℝ) ≤ T → ∃ A : Op x.H,
        A ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
        ‖((sectors x.F).gaussian b).symm (sqRep Gaussian.law
          (fun y => whiteMonomialCoordinate b (projectedAmplitude c hY.1 T)
            (projectedAmplitude_valid c hY.1 T) (max 1 (normAmp (B.test Y))) y ^ k)) - A x.F.o‖ ≤
          Real.exp (-a^2) ∧ Real.log (1 + ‖A‖) ≤ a^(2*(38*q+9)+18 : ℕ) := by
    filter_upwards [hPairs, eventually_ge_atTop (400 : ℝ), eventually_ge_atTop (c.hbar⁻¹),
      eventually_slot_exterior_fit c I, slot_family_small_radius C₂ hC₂.le,
      slot_family_poly_exp C₁ 0, slot_family_poly_exp G 0,
      slot_family_poly_exp 100 (7*(38*q+9))] with a hSupply ha₄ hQuant hFit hRadius hCexp hGexp hSlack
    intro L hL hLa T _ hTa k hk
    have ha : 16 ≤ a := (by norm_num : (16 : ℝ) ≤ 400).trans ha₄
    have ha₁ : 1 ≤ a := (by norm_num : (1 : ℝ) ≤ 16).trans ha
    have hL₀ : 0 < L := zero_lt_one.trans_le hL
    have hLexp : L ≤ Real.exp a := by
      rw [← Real.exp_log hL₀]
      exact Real.exp_le_exp.mpr (by linarith only [hLa])
    have hQuantPow : c.hbar⁻¹ ≤ a^q := hQuant.trans (le_self_pow₀ ha₁ (by omega))
    have hQuantExp : c.hbar⁻¹ ≤ Real.exp a := hQuant.trans (by linarith [Real.add_one_le_exp a])
    simp only [pow_zero, mul_one] at hCexp hGexp
    rw [mul_comm 7, pow_mul] at hSlack
    obtain ⟨⟨hy₀Norm, hy₀Cut, hy₀High⟩, ⟨hy₁Norm, hy₁Cut, hy₁High⟩⟩ :=
      projectedWhiteTargets_bounds B hB hY.1 T
    let y₀ := (max 1 (normAmp (B.test Y)))⁻¹ •
      whiteImag (projectedAmplitude c hY.1 T) (projectedAmplitude_valid c hY.1 T)
    let y₁ := (-(max 1 (normAmp (B.test Y)))⁻¹) •
      whiteReal (projectedAmplitude c hY.1 T) (projectedAmplitude_valid c hY.1 T)
    have hy₀Fixed : whiteInfraredCut a y₀ = y₀ := slot_cut_mono hTa hy₀Cut
    have hy₁Fixed : whiteInfraredCut a y₁ = y₁ := slot_cut_mono hTa hy₁Cut
    have hHigh (j : ModeIndex) (hj : a < (j.degree : ℝ)) :
        whiteRadialEquiv y₀ j = 0 ∧ whiteRadialEquiv y₁ j = 0 :=
      ⟨hy₀High j (hTa.trans_lt hj), hy₁High j (hTa.trans_lt hj)⟩
    obtain ⟨R, hR, hRq, E, hFinite, J, hCardJ, hDim, hJ, hFixed,
      r, s, coeff, hUnit, hMarked, hOff, hCoeff, hMoment⟩ :=
      hSupply L hL hL₀ hLa k (hk.trans hTa) y₀ y₁ hy₀Norm hy₁Norm hy₀Fixed hy₁Fixed hHigh
    let _ : FiniteDimensional ℝ E := hFinite
    let _ : CompleteSpace E := E.closed_of_finiteDimensional.completeSpace_coe
    let _ : Fintype J := hCardJ
    let β := lowRadius R
    let m := ⌈a^8⌉₊
    let M := ⌈a^16⌉₊
    let D := whiteInfraredCut β
    let P := whiteMomentProjection β M
    let A := whiteInfraredResidual β M
    let e := E.starProjection
    let U := whiteExteriorCorrection c I true β M
    let V := whiteExteriorCorrection c I false β M
    let X := whiteExteriorSpace c I true
    have hR₄ : 400 ≤ R := ha₄.trans ((le_self_pow₀ ha₁ (by decide : (100 : ℕ) ≠ 0)).trans hR)
    have hRslot : 12*a^2 ≤ R := by
      calc
        _ ≤ a^3 := by
          have h := mul_le_mul_of_nonneg_right (show 12 ≤ a by linarith only [ha]) (sq_nonneg a)
          nlinarith only [h]
        _ ≤ a^100 := pow_le_pow_right₀ ha₁ (by decide)
        _ ≤ R := hR
    have hEcut (v : realFrameSpace) (hv : v ∈ E) : D v = v := by
      rw [← hFixed v hv]
      exact whiteInfraredCut_residual β M v
    have hEP (v : realFrameSpace) (hv : v ∈ E) : P v = 0 := by
      rw [← hFixed v hv]
      exact whiteMomentProjection_residual β M v
    have hGlobal (d : realFrameSpace) :
        SquareBound b (scaledKernel shear hL₀ d) (Real.exp (2*a)*‖d‖) := by
      refine (scaledKernel_full shear hL₀ b d).mono ?_
      calc
        _ = G*L*‖d‖ := by dsimp [G]; ring
        _ ≤ Real.exp a * Real.exp a * ‖d‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hGexp hLexp hL₀.le (Real.exp_nonneg _)) (norm_nonneg _)
        _ = _ := by rw [← Real.exp_add, two_mul]
    have hInfrared (d : realFrameSpace) (hd : D d = d) :
        SquareBound b (scaledKernel shear hL₀ d) (Real.exp (-17*R/20)*‖d‖) := by
      obtain ⟨hβ, hSmallRate⟩ := hRadius R hR L hL hLa
      have hSupport := (whiteInfraredCut_eq_self_iff_physicalSupport β d).mp hd
      exact (hSmall hL₀ (Real.exp_pos _) hβ d hSupport b).mono
        (mul_le_mul_of_nonneg_right hSmallRate (norm_nonneg _))
    have hCorrectionRate (imag : Bool) :
        ‖whiteExteriorCorrection c I imag β M - A‖ ≤ Real.exp (-17*(a^16*R)/20) :=
      (hCorrection c I imag M R (le_max_right _ _) hR₄).trans (slot_family_correction_rate ha hR hCexp)
    have hLocal (i : Fin k) (j : J) :=
      (hInfrared (r i j) (hEcut _ (hUnit i j).1)).mono
        (mul_le_of_le_one_right (Real.exp_nonneg _) (hUnit i j).2.2.1)
    let z (i : Fin k) (g : ℂ → ℝ) :=
      ∑ j, (g (coeff i j)/c.hbar) • P (scaledShearVector shear hL₀ (r i j) (s i j))
    have hz i (g : ℂ → ℝ) (hg : ∀ v, ‖g v‖ ≤ ‖v‖) :
        ‖z i g‖ ≤ Real.exp (((m : ℝ)+5/4)*R) :=
      slot_fit_norm shear hL₀ M ha hR hQuantExp (r i) (s i) (coeff i) g hg (hCoeff i)
        (hLocal i) (fun j => (hUnit i j).2.2.2)
    have hzCut i g : D (z i g) = z i g := slot_cut_moment_sum β M _ _
    choose extR hFitR hNormR using fun i : Fin k =>
      hFit R hR y₀ (z i Complex.re) hy₀Norm hy₀Fixed (hz i _ Complex.abs_re_le_norm)
        (hzCut i _) (fun j hj => ⟨(hHigh j hj).1, ((hMoment i j).1 hj).1⟩)
        (fun j t ht => ((hMoment i j).2 t ht).1)
    choose extI hFitI hNormI using fun i : Fin k =>
      hFit R hR y₁ (z i Complex.im) hy₁Norm hy₁Fixed (hz i _ Complex.abs_im_le_norm)
        (hzCut i _) (fun j hj => ⟨(hHigh j hj).2, ((hMoment i j).1 hj).2⟩)
        (fun j t ht => ((hMoment i j).2 t ht).2)
    let basis := stdOrthonormalBasis ℝ E
    let frame := fun j => (basis j).val
    let index := (Fintype.equivFin J).symm
    let rc (i : Fin k) (j : Fin (Fintype.card J)) := basis.repr ⟨r i (index j), (hUnit i _).1⟩
    let sc (i : Fin k) (j : Fin (Fintype.card J)) := basis.repr ⟨s i (index j), (hUnit i _).2.1⟩
    have hrc i j : slotFrameAssemble frame (rc i j) = r i (index j) :=
      slot_assemble_frame_repr E basis _
    have hsc i j : slotFrameAssemble frame (sc i j) = s i (index j) :=
      slot_assemble_frame_repr E basis _
    have hZ i (g : ℂ → ℝ) :
        (∑ j, (g (coeff i (index j))/c.hbar) • P
          (scaledShearVector shear hL₀ (slotFrameAssemble frame (rc i j))
            (slotFrameAssemble frame (sc i j)))) = z i g := by
      simp only [hrc, hsc, z]
      exact index.sum_comp (fun j => (g (coeff i j)/c.hbar) •
        P (scaledShearVector shear hL₀ (r i j) (s i j)))
    have hExterior (v : X) (f : Profile) (_ : chosen species f) (hf : smoothList f I.range) :
        ⟪v.val, shift (B.test f)⟫_ℝ = 0 := by
      rw [QG.Canonical.Null.FlatInverse.test, hB]
      exact whiteExteriorSpace_shift v.property hf
    refine projected_white_monomial_of_infrared_slots w B hB species shear b hBoundary hY q hq
      hL hLexp ha hRslot (hk.trans hTa) frame (basis.orthonormal.comp_linearIsometry E.subtypeₗᵢ)
      X hExterior D P A e U V (slot_cut_selfAdjoint β) (slot_moment_selfAdjoint β M)
      (slot_residual_selfAdjoint β M) (slot_projection_selfAdjoint E)
      (slot_moment_norm_le β M) (slot_residual_norm_le β M) (slot_projection_norm_le E)
      (slot_cut_add_moment β M) (fun v => hFixed _ (E.starProjection_apply_mem v))
      (fun v => hEP _ (E.starProjection_apply_mem v)) (fun v => hEcut _ (E.starProjection_apply_mem v))
      (slot_projection_frame E basis) (whiteExteriorCorrection_mem c I true β M)
      (whiteExteriorCorrection_norm_le c I true β M) (whiteExteriorCorrection_norm_le c I false β M)
      (fun v => whiteExteriorCorrection_pulledShift w B hB species hL₀ β M (slotFrameAssemble frame v))
      (hCorrectionRate true) (hCorrectionRate false) hGlobal hInfrared
      (fun i j l => rc i j l) (fun i j l => sc i j l)
      (fun i j => (hrc i j).symm ▸ (hUnit i (index j)).2.2.1)
      (fun i j => (hsc i j).symm ▸ (hUnit i (index j)).2.2.2)
      (fun i j => (hrc i j).symm ▸ hMarked i (index j)) ?_
      extR extI (fun i j => coeff i (index j)) hNormR hNormI ?_
      (by simpa only [Fintype.card_fin] using hDim) hJ hRq hQuantPow hSlack
      hy₀Norm hy₁Norm ?_ ?_
    · intro i j hij l p
      simpa only [hrc, hsc] using hOff i j hij (index l) (index p)
    · intro i
      rw [index.sum_comp (fun j => ‖coeff i j‖)]
      exact (hCoeff i).trans (slot_family_coeff_budget ha hR).1
    · intro i
      rw [hZ i Complex.re]
      exact hFitR i
    · intro i
      rw [hZ i Complex.im]
      exact hFitI i
  obtain ⟨U₀, h⟩ := eventually_atTop.1 hScales
  refine ⟨(2*(38*q+9)+18 : ℕ), by exact_mod_cast (by omega : 1 ≤ 2*(38*q+9)+18),
    U₀, ?_⟩
  intro L hL U hU T hT hTU k hk
  obtain ⟨A, hA, hError, hPrice⟩ :=
    h U (le_max_left _ _ |>.trans hU) L hL (le_max_right _ _ |>.trans hU) T hT hTU k hk
  exact ⟨A, hA, hError, by rwa [Real.rpow_natCast]⟩

end QG.Scalar.Measurements.Area.Synthesis
