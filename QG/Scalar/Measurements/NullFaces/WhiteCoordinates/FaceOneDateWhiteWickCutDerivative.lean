import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickUncutDerivative
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingJets

noncomputable section

open Filter Set
open scoped Classical ContDiff Topology
open QG.Boson QG.ScalarModel
open QG.Scalar.Evaporation
open TerminalActualShearCutJets TerminalActualShearJets TerminalActualShearSymbol
open TerminalContractedPhase TerminalOuterSymbolBudget

namespace QG.Scalar.Laboratory

open private scale radius weightTerm radialTerm from QG.Boson.Dyadic
open private apertureScale apertureScale_ge_scale scale_ge_one scale_pos norm_shell_le_radius
  norm_leg_le_radius radius_smul_of_nonneg radialProfile apertureProfile radialProfile_smooth
  apertureProfile_smooth radialProfile_zero weightTerm_contDiff weightTerm_eventuallyEq_zero
  termWindow_leg_bounds eventually_cutWeight_eq_partialSum cut_window_card_le_two
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private log_two_add_scale_ge_one from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets
open private translatedPair from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingJets

set_option maxHeartbeats 900000

private theorem wick_radial_fderiv_le (cut : ShearCut) (n : ℕ) :
    ∃ D ≥ 0, ∀ (i : ℕ) (k : Shell 3),
      ‖iteratedFDeriv ℝ n (fun l => (radialTerm cut (radius l) i : ℂ)) k‖ ≤
        D * (scale cut i)^n := by
  obtain ⟨D, hD, hB⟩ := wick_fderiv_constant_tail (radialProfile_smooth cut) 0
    (fun k hk => radialProfile_zero (.inr (hk.le.trans (norm_shell_le_radius k)))) n
  refine ⟨D, hD, fun i k => ?_⟩
  let L : Shell 3 →L[ℝ] Shell 3 := scale cut i • ContinuousLinearMap.id ℝ _
  have hL (v : Shell 3) : L v = scale cut i • v := rfl
  have hNorm : ‖L‖ ≤ scale cut i := by
    apply L.opNorm_le_bound (scale_pos cut i).le
    intro v
    rw [hL, norm_smul, Real.norm_of_nonneg (scale_pos cut i).le]
  have he (v : Shell 3) : radialProfile cut (L v) = (radialTerm cut (radius v) i : ℂ) := by
    rw [hL, radialProfile, radialTerm, radius_smul_of_nonneg _ (scale_pos cut i).le]
  simp_rw [← he]
  have hb := wick_fderiv_affine_le L 0 k n
    (f := radialProfile cut) (radialProfile_smooth cut).contDiffAt
  simp only [zero_add] at hb
  exact hb.trans (mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hNorm _)
    (by positivity) hD)

private theorem wick_aperture_fderiv_le (cut : ShearCut) (n : ℕ) :
    ∃ D ≥ 0, ∀ (A : ℝ), 0 ≤ A → ∀ (j : Fin 3) (k : Shell 3),
      ‖iteratedFDeriv ℝ n (fun l => (cut.mu (A * ‖l j‖) : ℂ)) k‖ ≤ D * A^n := by
  obtain ⟨D, hD, hB⟩ := wick_fderiv_constant_tail (apertureProfile_smooth cut) 1
    (fun k hk => by simp only [apertureProfile, cut.step.2.2 _ hk.le, Complex.ofReal_one]) n
  refine ⟨D, hD, fun A hA j k => ?_⟩
  let L : Shell 3 →L[ℝ] Space3 := A • ContinuousLinearMap.proj j
  have hL (v : Shell 3) : L v = A • v j := rfl
  have hNorm : ‖L‖ ≤ A := by
    apply L.opNorm_le_bound hA
    intro v
    rw [hL, norm_smul, Real.norm_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hA
  have he (v : Shell 3) : apertureProfile cut (L v) = (cut.mu (A * ‖v j‖) : ℂ) := by
    rw [hL, apertureProfile, norm_smul, Real.norm_of_nonneg hA]
  simp_rw [← he]
  have hb := wick_fderiv_affine_le L 0 k n
    (f := apertureProfile cut) (apertureProfile_smooth cut).contDiffAt
  simp only [zero_add] at hb
  exact hb.trans (mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hNorm _)
    (by positivity) hD)

private theorem wick_cutTerm_fderiv_le (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (n i : ℕ) (k : Shell 3),
      ‖iteratedFDeriv ℝ n (fun l => (weightTerm cut l i : ℂ)) k‖ ≤
        C n * apertureScale cut i ^ n := by
  choose R hR hRad using wick_radial_fderiv_le cut
  choose M hM hMu using wick_aperture_fderiv_le cut
  let M₂ := leibnizConstant M M
  let M₃ := leibnizConstant M₂ M
  have hM₂ : ∀ n, 0 ≤ M₂ n := leibnizConstant_nonneg hM hM
  have hM₃ : ∀ n, 0 ≤ M₃ n := leibnizConstant_nonneg hM₂ hM
  refine ⟨leibnizConstant R M₃, leibnizConstant_nonneg hR hM₃, fun n i k => ?_⟩
  let A := apertureScale cut i
  let f := fun l : Shell 3 => (radialTerm cut (radius l) i : ℂ)
  let g := fun (j : Fin 3) (l : Shell 3) => (cut.mu (A * ‖l j‖) : ℂ)
  have hA : 0 ≤ A := (scale_pos cut i).le.trans (apertureScale_ge_scale cut i)
  have hf (j : ℕ) : ‖iteratedFDeriv ℝ j f k‖ ≤ R j * A ^ j :=
    (hRad j i k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (scale_pos cut i).le (apertureScale_ge_scale cut i) _) (hR j))
  have hg (j : Fin 3) (m : ℕ) : ‖iteratedFDeriv ℝ m (g j) k‖ ≤ M m * A ^ m :=
    hMu m A hA j k
  have hfs : ContDiffAt ℝ ∞ f k := by
    have hLin : ContDiffAt ℝ ∞ (fun l : Shell 3 => scale cut i • l) k := by fun_prop
    have h := (radialProfile_smooth cut).contDiffAt.comp k hLin
    simpa only [Function.comp_def, radialProfile, radius_smul_of_nonneg _ (scale_pos cut i).le,
      radialTerm, f] using h
  have hgs (j : Fin 3) : ContDiffAt ℝ ∞ (g j) k := by
    have hLin : ContDiffAt ℝ ∞ (fun l : Shell 3 => A • l j) k := by fun_prop
    have h := (apertureProfile_smooth cut).contDiffAt.comp k hLin
    simpa only [Function.comp_def, apertureProfile, norm_smul, Real.norm_of_nonneg hA, g] using h
  have hg₂ (m : ℕ) : ‖iteratedFDeriv ℝ m (fun l => g 0 l * g 1 l) k‖ ≤ M₂ m * A ^ m :=
    wick_fderiv_mul_le k m (hgs 0) (hgs 1) hA hM (hg 0) (hg 1)
  have hg₃ (m : ℕ) : ‖iteratedFDeriv ℝ m (fun l => (g 0 l * g 1 l) * g 2 l) k‖ ≤ M₃ m * A ^ m :=
    wick_fderiv_mul_le k m ((hgs 0).mul (hgs 1)) (hgs 2) hA hM₂ hg₂ (hg 2)
  have he (l : Shell 3) : (weightTerm cut l i : ℂ) = f l * ((g 0 l * g 1 l) * g 2 l) := by
    simp only [weightTerm, Complex.ofReal_mul, Fin.prod_univ_three, f, g, A, apertureScale, mul_assoc]
  simp_rw [he]
  exact wick_fderiv_mul_le k n hfs (((hgs 0).mul (hgs 1)).mul (hgs 2)) hA hR hf hg₃

/-- The bound for the full complex symbol includes any simultaneous
directions in the two independent physical outgoing momenta. -/
theorem oneDate_whiteWick_term_fderiv_le (c : Constants) (cut : ShearCut) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (n i : ℕ) (k : Shell 3) (a : Spins 3),
      ‖iteratedFDeriv ℝ n (fun l => (weightTerm cut l i : ℂ) * uncutWhiteSymbol c l a) k‖ ≤
        C n * (scale cut i) ^ (1 / 2 + (n : ℝ)) *
          (Real.sqrt (Real.log (2 + scale cut i))) ^ (n+2) := by
  obtain ⟨B,hB,hCut⟩ := wick_cutTerm_fderiv_le cut
  choose D hD hRatio using fun n => oneDate_whiteWick_uncut_fderiv_le c (M := 2) (by norm_num) n
  refine ⟨leibnizConstant B D, leibnizConstant_nonneg hB hD, fun n i k a => ?_⟩
  let S := scale cut i
  let T := Real.sqrt (Real.log (2+S))
  let P := S * T
  let W := S ^ (1/2 : ℝ) * T^2
  let G := fun l : Shell 3 => (weightTerm cut l i : ℂ)
  let F := fun l : Shell 3 => uncutWhiteSymbol c l a
  have hS : 0 < S := scale_pos cut i
  have hLog := log_two_add_scale_ge_one (scale_ge_one cut i)
  have hT₁ : 1 ≤ T := (Real.le_sqrt zero_le_one (zero_le_one.trans hLog)).mpr (by simpa using hLog)
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  have hP : 0 ≤ P := mul_nonneg hS.le hT.le
  have hW : 0 ≤ W := by positivity
  by_cases hk : k ∈ weightTermWindow cut i
  · have hLegs := termWindow_leg_bounds hk
    have hk₀ (j : Fin 3) : k j ≠ 0 := norm_pos_iff.mp
      ((mul_pos (inv_pos.mpr hT) (inv_pos.mpr hS)).trans_le (hLegs j).1)
    have hF (m : ℕ) : ‖iteratedFDeriv ℝ m F k‖ ≤ (D m * W) * P ^ m := by
      have h := hRatio m T⁻¹ (inv_pos.mpr hT) ((inv_le_one₀ hT).mpr hT₁)
        S⁻¹ (inv_pos.mpr hS) k hLegs a
      rw [inv_inv, Real.inv_rpow hS.le, ← Real.rpow_neg hS.le,
        show -(-1 / 2 - (m : ℝ)) = 1 / 2 + (m : ℝ) by ring,
        Real.rpow_add hS, Real.rpow_natCast] at h
      refine h.trans_eq ?_
      change _ = (D m * (S ^ (1 / 2 : ℝ) * T^2)) * (S*T)^m
      simp only [mul_pow, pow_add]
      ring
    have hProd := wick_fderiv_mul_le k n (weightTerm_contDiff cut i).contDiffAt
      (uncutWhiteSymbol_contDiffAt c a hk₀) hP hB
      (fun m => hCut m i k) hF
    have hFactor : leibnizConstant B (fun m => D m * W) n = leibnizConstant B D n * W := by
      simp only [leibnizConstant, Finset.sum_mul, mul_assoc]
    rw [hFactor] at hProd
    refine hProd.trans_eq ?_
    change leibnizConstant B D n * (S ^ (1/2 : ℝ) * T^2) * (S*T)^n =
      leibnizConstant B D n * S ^ (1/2 + (n:ℝ)) * T^(n+2)
    simp only [mul_pow, pow_add, Real.rpow_add hS, Real.rpow_natCast]
    ring
  · have hz : (fun l => G l * F l) =ᶠ[𝓝 k] (fun _ => 0) := by
      filter_upwards [weightTerm_eventuallyEq_zero hk] with l hl
      rw [show G l = 0 from hl, zero_mul]
    rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
    have hRight : 0 ≤ leibnizConstant B D n * S ^ (1 / 2 + (n : ℝ)) * T ^ (n+2) :=
      mul_nonneg (mul_nonneg (leibnizConstant_nonneg hB hD n) (Real.rpow_nonneg hS.le _))
        (pow_nonneg hT.le _)
    cases n with
    | zero => simp only [norm_iteratedFDeriv_zero, norm_zero]; exact hRight
    | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]; exact hRight

end QG.Scalar.Laboratory
