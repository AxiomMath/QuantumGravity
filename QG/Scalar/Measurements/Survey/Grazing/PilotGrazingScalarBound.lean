import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingScalarZero

/-! A uniform bound for the rescaled leading scalar polynomial with weak off-diagonal forcing. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set MvPolynomial QG.Scalar.Laboratory
open scoped Matrix
open private FlowExponent FlowCoordinates flowEncode flowDecode flowDecode_encode flowCoeff_zero
  flowDiffusion flowDrift flowMix flowOperator flowOperator_apply flowDoubleSum_bound
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolynomialFlow

set_option autoImplicit false
set_option maxHeartbeats 1200000

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Poly := MvPolynomial (Fin 3) ℂ

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

theorem pilotGrazingScalarBound (τ : Type) [Fintype τ] [DecidableEq τ]
    {b R K : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hK : 1 ≤ K) (n : ℕ) :
    ∃ L ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (A B C Z : ℝ → Mat)
      (d : ℝ → Matrix τ τ ℂ) (q : ℝ → τ → Poly) (a : τ),
    (∀ t ∈ Icc (-b) b, (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      ‖d t a a‖ ≤ R ∧ (∀ j, j ≠ a → ‖d t a j‖ ≤ l⁻¹) ∧
      ∀ j h, ‖AddMonoidAlgebra.coeff (q t j) h‖ ≤ K) →
    (∀ t, (q t a).totalDegree ≤ n) → q 0 a = 0 →
    (∀ t ∈ Icc (-b) b, ∀ h,
      HasDerivAt (fun s => AddMonoidAlgebra.coeff (q s a) h) (AddMonoidAlgebra.coeff
        ((-Complex.I) • (pilotGrazingH₂ (A t) (B t) (C t) (Z t) (q t a) +
          pilotGrazingQuadratic (grazingGaussianRate (A t) (B t) (C t) (Z t)) (q t a) +
          ∑ j, d t a j • q t j)) h) t) →
    ∀ t ∈ Icc (-b) b, ∀ h, l * ‖AddMonoidAlgebra.coeff (q t a) h‖ ≤ L := by
  classical
  let E := FlowCoordinates (Fin 3) Unit n
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let R' := R + 3 * (R * R)
  let S := 4 * R'
  have hRR : R ≤ R' := le_add_of_nonneg_right (by positivity)
  have hR'S : R' ≤ S := by dsimp only [S]; linarith [hR0.trans hRR]
  let N := S * ((∑ i : Fin 3, ∑ j : Fin 3, ‖flowDiffusion (τ := Unit) (n := n) i j‖) +
    (∑ i : Fin 3, ∑ j : Fin 3, ‖flowDrift (τ := Unit) (n := n) i j‖) +
    ∑ i : Unit, ∑ j : Unit, ‖flowMix (ι := Fin 3) (n := n) i j‖)
  let Fcap := (Fintype.card τ : ℝ) * K
  have hFcap : 0 ≤ Fcap := by dsimp only [Fcap]; positivity
  let L := max 1 (gronwallBound 0 (b * N) (b * Fcap) 1)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL, ?_⟩
  intro l hl A B C Z d q a hData hdeg hzero hD
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  let P (t : ℝ) : Mat := (Complex.I / 2) • C t
  let M (t : ℝ) := B t + Z t * C t
  let Q (t : ℝ) := -M t
  let δ (t : ℝ) := -(M t).trace / 2 + (-Complex.I) * d t a a
  let f (t : ℝ) : Poly :=
    ∑ j ∈ Finset.univ.erase a, ((-Complex.I) * d t a j) • q t j
  let u (t : ℝ) : E := flowEncode (fun _ : Unit => q t a)
  let v (t : ℝ) : E := (l : ℂ) • u t
  let F (t : ℝ) : E := (l : ℂ) • flowEncode (fun _ : Unit => f t)
  let G (t : ℝ) : E →L[ℂ] E := flowOperator (P t) (Q t) (fun _ _ : Unit => δ t)
  have hM (t : ℝ) (ht : t ∈ Icc (-b) b) (i j : Fin 3) : ‖M t i j‖ ≤ R' := by
    have H := (hData t ht).2.2.1
    have hProd : ‖(Z t * C t) i j‖ ≤ 3 * (R * R) := by
      rw [Matrix.mul_apply]
      calc
        _ ≤ ∑ _ : Fin 3, R * R := norm_sum_le_of_le _ fun k _ =>
          (norm_mul_le _ _).trans (mul_le_mul (H i k).2.2 (H k j).2.1 (norm_nonneg _) hR0)
        _ = _ := by simp [nsmul_eq_mul]
    exact (norm_add_le _ _).trans (add_le_add (H i j).1 hProd)
  have hGnorm (t : ℝ) (ht : t ∈ Icc (-b) b) : ‖G t‖ ≤ N := by
    have hP (i j : Fin 3) : ‖P t i j‖ ≤ S := by
      simp only [P, Matrix.smul_apply, norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
        (((hData t ht).2.2.1 i j).2.1.trans (hRR.trans hR'S))
    have hQ (i j : Fin 3) : ‖Q t i j‖ ≤ S := by
      simpa only [Q, Matrix.neg_apply, norm_neg] using (hM t ht i j).trans hR'S
    have hTrace : ‖-(M t).trace / 2‖ ≤ 3 * R' := by
      change ‖-(∑ i : Fin 3, M t i i) / 2‖ ≤ _
      rw [norm_div, norm_neg, Complex.norm_ofNat]
      calc
        _ ≤ ‖∑ i : Fin 3, M t i i‖ := div_le_self (norm_nonneg _) (by norm_num)
        _ ≤ ∑ _ : Fin 3, R' := norm_sum_le_of_le _ fun i _ => hM t ht i i
        _ = _ := by simp [nsmul_eq_mul]
    have hδ : ∀ i j : Unit, ‖(fun _ _ : Unit => δ t) i j‖ ≤ S := by
      intro i j
      change ‖δ t‖ ≤ S
      have hDiag : ‖(-Complex.I) * d t a a‖ ≤ R' := by
        simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using
          (hData t ht).2.2.2.1.trans hRR
      exact (norm_add_le _ _).trans ((add_le_add hTrace hDiag).trans (by dsimp only [S]; linarith))
    change ‖flowOperator (P t) (Q t) (fun _ _ : Unit => δ t)‖ ≤ N
    unfold flowOperator
    simp only [N, mul_add]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (flowDoubleSum_bound _ _ hP) (flowDoubleSum_bound _ _ hQ)))
      (flowDoubleSum_bound _ _ hδ))
  have hFnorm (t : ℝ) (ht : t ∈ Icc (-b) b) : ‖F t‖ ≤ Fcap := by
    rw [pi_norm_le_iff_of_nonneg hFcap]
    intro i
    rw [pi_norm_le_iff_of_nonneg hFcap]
    intro m
    change ‖(l : ℂ) • coeff m.val (f t)‖ ≤ Fcap
    simp only [f, coeff_sum, coeff_smul, Finset.smul_sum]
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase a, K := norm_sum_le_of_le _ fun j hj => by
        rw [norm_smul, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hl0.le, ← mul_assoc]
        have hj' := (Finset.mem_erase.mp hj).1
        have hSmall := (hData t ht).2.2.2.2.1 j hj'
        have hCoeff := (hData t ht).2.2.2.2.2 j m.val
        calc
          _ ≤ (l * l⁻¹) * K := mul_le_mul (mul_le_mul_of_nonneg_left hSmall hl0.le)
            hCoeff (norm_nonneg _) (mul_nonneg hl0.le (inv_nonneg.mpr hl0.le))
          _ = K := by rw [mul_inv_cancel₀ hl0.ne', one_mul]
      _ ≤ Fcap := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hK0
  have hDecode (t : ℝ) : flowDecode (u t) = fun _ : Unit => q t a :=
    flowDecode_encode _ (fun _ => hdeg t)
  have hWeyl (t : ℝ) (ht : t ∈ Icc (-b) b) :
      (-Complex.I) • (pilotGrazingH₂ (A t) (B t) (C t) (Z t) (q t a) +
        pilotGrazingQuadratic (grazingGaussianRate (A t) (B t) (C t) (Z t)) (q t a) +
        ∑ j, d t a j • q t j) =
        grazingPolynomialTransport (P t) (Q t) 0 (q t a) + δ t • q t a + f t := by
    have hOp := pilotGrazingGaussianOperator (A t) (B t) (C t) (Z t)
      (hData t ht).1 (hData t ht).2.1 (q t a)
    change _ + _ = Complex.I • grazingPolynomialTransport (P t) (Q t)
      (-(M t).trace / 2) (q t a) at hOp
    have hI : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    have hSum : (∑ j, d t a j • q t j) =
        d t a a • q t a + ∑ j ∈ Finset.univ.erase a, d t a j • q t j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    rw [hOp, hSum, smul_add, smul_smul, hI, one_smul, smul_add, smul_smul]
    simp only [δ, f, grazingPolynomialTransport, zero_smul, add_zero, add_smul,
      Finset.smul_sum, smul_smul]
    abel
  have hDeriv (t : ℝ) (ht : t ∈ Icc (-b) b) : HasDerivAt v (G t (v t) + F t) t := by
    have hu : HasDerivAt u (G t (u t) + flowEncode (fun _ : Unit => f t)) t := by
      apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro m
      have hOp : G t (u t) i m =
          coeff m.val (grazingPolynomialTransport (P t) (Q t) 0 (q t a) + δ t • q t a) := by
        simpa only [G, hDecode, Fintype.sum_unique] using
          flowOperator_apply (P t) (Q t) (fun _ _ : Unit => δ t) (u t) i m
      change HasDerivAt (fun s => coeff m.val (q s a))
        (G t (u t) i m + coeff m.val (f t)) t
      have hs := hD t ht m.val
      rw [hWeyl t ht] at hs
      simpa only [hOp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using hs
    simpa only [v, F, map_smul, smul_add] using hu.fun_const_smul (l : ℂ)
  have hv0 : v 0 = 0 := by
    funext i m
    change (l : ℂ) • coeff m.val (q 0 a) = 0
    rw [hzero, AddMonoidAlgebra.coeff_zero]
    exact smul_zero _
  intro t ht h
  have h0mem : (0 : ℝ) ∈ Icc (-b) b := ⟨neg_nonpos.mpr hb.le, hb.le⟩
  have hMem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s * t ∈ Icc (-b) b := by
    simpa only [smul_eq_mul, mul_zero, zero_add] using
      (convex_Icc (-b) b) h0mem ht (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  let w (s : ℝ) := v (s * t)
  let w' (s : ℝ) := t • (G (s * t) (v (s * t)) + F (s * t))
  have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt w (w' s) s := by
    have hTime : HasDerivAt (fun r : ℝ => r * t) t s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id' s).mul_const t
    exact (hDeriv (s * t) (hMem s hs)).scomp s hTime
  have hBound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖w' s‖ ≤ (b * N) * ‖w s‖ + b * Fcap := by
    have hst := hMem s (Ico_subset_Icc_self hs)
    have hOp := ((G (s * t)).le_opNorm (v (s * t))).trans
      (mul_le_mul_of_nonneg_right (hGnorm (s * t) hst) (norm_nonneg _))
    change ‖t • (G (s * t) (v (s * t)) + F (s * t))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ b * (N * ‖w s‖ + Fcap) := mul_le_mul (abs_le.mpr ht)
        ((norm_add_le _ _).trans (add_le_add hOp (hFnorm (s * t) hst))) (norm_nonneg _) hb.le
      _ = _ := by ring
  have hw0 : ‖w 0‖ ≤ 0 := by simp only [w, zero_mul, hv0, norm_zero, le_refl]
  have hEnd := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hw s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hw s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    hw0 hBound 1 ⟨zero_le_one, le_rfl⟩
  have hv : ‖v t‖ ≤ L := by
    exact (by simpa only [w, one_mul, sub_zero] using hEnd :
      ‖v t‖ ≤ gronwallBound 0 (b * N) (b * Fcap) 1).trans (le_max_right _ _)
  by_cases hm : h.degree ≤ n
  · let m : FlowExponent (Fin 3) n := ⟨h, hm⟩
    have hCoord := (norm_le_pi_norm (v t ()) m).trans ((norm_le_pi_norm (v t) ()).trans hv)
    change ‖(l : ℂ) • coeff h (q t a)‖ ≤ L at hCoord
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hl0.le] using hCoord
  · rw [flowCoeff_zero (hdeg t) hm, norm_zero, mul_zero]
    exact zero_le_one.trans hL

end QG.Scalar.Measurements.Stations
