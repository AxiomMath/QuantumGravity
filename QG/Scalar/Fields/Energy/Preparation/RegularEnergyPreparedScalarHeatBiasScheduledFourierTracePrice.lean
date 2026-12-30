import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledFourierJet
import QG.Canonical.BlackHoles.FractionSymbol

/-! Coefficient-by-radius jets of the original weighted Fourier evaluations. -/

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Canonical.BH.FractionSymbol (radialPoint)
open QG.Scalar.Geometry
open private lpMultiply fourierNormalization fourierEval from QG.Scalar.Geometry.Dirichlet.Fourier

set_option maxHeartbeats 1500000

/-- The Fourier moment prices suffice for joint coefficient-by-radius
derivatives. The constant depends on the weight and Fourier slot, and
is chosen before the coefficient chart. The variable coordinate price
enters linearly and with the same power of the coefficient scale. -/
theorem regularHeatScheduled_fourierTrace_jet_le (n : ℕ) {w : Space3 → ℂ}
    (hw : ∀ j ≤ n + 2, MemLp (QG.Scalar.Geometry.moment j w) 2 volume)
    (S : Phase →L[ℝ] FourierLp) :
    ∃ C ≥ (0 : ℝ), ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set X},
      IsOpen I → ∀ {z : X → Phase}, ContDiffOn ℝ n z I →
      ∀ {A B : ℝ}, 0 ≤ A → 1 ≤ B →
      (∀ m ≤ n, ∀ p ∈ I, ‖iteratedFDeriv ℝ m z p‖ ≤ A * B ^ m) →
      let g := fun p : X × ℝ => fourierEval w S (radialPoint p.2) (z p.1)
      ContDiffOn ℝ n g (I ×ˢ (univ : Set ℝ)) ∧
      ∀ m ≤ n, ∀ p : X × ℝ, p.1 ∈ I → ‖iteratedFDeriv ℝ m g p‖ ≤ C * A * B ^ m := by
  let H (m : Fin (n + 1)) :=
    (3 : ℝ) ^ m.val * ‖(hw m.val (by have := m.isLt; omega)).toLp _‖
  let K := ∑ m, H m
  have hH (m : Fin (n + 1)) : 0 ≤ H m := by dsimp [H]; positivity
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => hH _
  let R := fourierNormalization • Complex.reCLM
  let C := ‖R‖ * ‖lpMultiply‖ * K * ‖S‖ * (2 : ℝ) ^ n
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro X _ _ I hI z hz A B hA hB hJet g
  let U := I ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := hI.prod isOpen_univ
  let T := (ContinuousLinearMap.snd ℝ X ℝ).smulRight (axis 0)
  let P := ContinuousLinearMap.fst ℝ X ℝ
  let f : X × ℝ → FourierLp := fourierKernel w ∘ T
  let h : X × ℝ → FourierLp := S ∘ z ∘ P
  have hT : ‖T‖ ≤ 1 := by
    have hAxis : ‖axis (0 : Axis)‖ = 1 := by simp [axis]
    rw [show T = (ContinuousLinearMap.snd ℝ X ℝ).smulRight (axis 0) from rfl,
      ContinuousLinearMap.norm_smulRight_apply, hAxis, mul_one]
    exact ContinuousLinearMap.norm_snd_le _ _ _
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hPU : MapsTo P U I := fun _ hp => hp.1
  have hf : ContDiff ℝ n f := (kernel_contDiff n hw).comp T.contDiff
  have hZ : ContDiffOn ℝ n (z ∘ P) U :=
    hz.comp_continuousLinearMap P |>.mono hPU
  have hh : ContDiffOn ℝ n h U := S.contDiff.comp_contDiffOn hZ
  let v (p : X × ℝ) := lpMultiply (f p) (h p)
  have hv : ContDiffOn ℝ n v U := (lpMultiply.contDiff.comp_contDiffOn hf.contDiffOn).clm_apply hh
  refine ⟨R.contDiff.comp_contDiffOn hv, ?_⟩
  intro m hm p hp
  have hpU : p ∈ U := ⟨hp, mem_univ _⟩
  have hmN : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
  have hKernel (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i f p‖ ≤ K := by
    have hiN := hi.trans hm
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hiN⟩
    rw [T.iteratedFDeriv_comp_right (kernel_contDiff n hw) p (by exact_mod_cast hiN)]
    refine ((iteratedFDeriv ℝ i (fourierKernel w) (T p)).norm_compContinuousLinearMap_le
      (fun _ => T)).trans ?_
    have hW : ‖iteratedFDeriv ℝ i (fourierKernel w) (T p)‖ ≤ H j :=
      regularHeatScheduled_fourierKernel_jet_le i (fun u hu => hw u (by omega)) (T p)
    have hProd : (∏ _ : Fin i, ‖T‖) ≤ 1 := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow] using
        pow_le_pow_left₀ (norm_nonneg T) hT i
    calc
      _ ≤ H j * 1 := mul_le_mul hW hProd (by positivity) (hH j)
      _ ≤ K := by
        rw [mul_one]
        exact Finset.single_le_sum (fun u _ => hH u) (Finset.mem_univ j)
  have hCoeff (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i h p‖ ≤ ‖S‖ * (A * B ^ i) := by
    have hiN := hi.trans hm
    have hA : (i : ℕ∞ω) ≤ n := by exact_mod_cast hiN
    have hLeft := S.norm_iteratedFDeriv_comp_left (hZ.contDiffAt (hU.mem_nhds hpU)) hA
    refine hLeft.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hPre : IsOpen (P ⁻¹' I) := hI.preimage P.continuous
    rw [← iteratedFDerivWithin_of_isOpen i hPre (show P p ∈ I from hp),
      P.iteratedFDerivWithin_comp_right hz hI.uniqueDiffOn hPre.uniqueDiffOn hp hA,
      iteratedFDerivWithin_of_isOpen i hI (show P p ∈ I from hp)]
    exact ((iteratedFDeriv ℝ i z (P p)).norm_compContinuousLinearMap_le (fun _ => P)).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) (by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow] using
          pow_le_pow_left₀ (norm_nonneg P) hP i)).trans (hJet i hiN p.1 hp)
  have hBound := lpMultiply.norm_iteratedFDerivWithin_le_of_bilinear
    hf.contDiffOn hh hU.uniqueDiffOn hpU hmN
  simp only [iteratedFDerivWithin_of_isOpen _ hU hpU] at hBound
  have hSum : ‖iteratedFDeriv ℝ m v p‖ ≤ ‖lpMultiply‖ * (2 : ℝ) ^ m * (K * ‖S‖ * A * B ^ m) := by
    refine hBound.trans ?_
    calc
      _ ≤ ‖lpMultiply‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (K * ‖S‖ * A * B ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg lpMultiply)
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        calc
          _ ≤ (m.choose i : ℝ) * K * (‖S‖ * (A * B ^ (m - i))) := by
            gcongr
            · exact hKernel i hi'
            · exact hCoeff (m - i) (Nat.sub_le _ _)
          _ ≤ _ := by
            calc
              _ = (m.choose i : ℝ) * (K * ‖S‖ * A) * B ^ (m - i) := by ring
              _ ≤ (m.choose i : ℝ) * (K * ‖S‖ * A) * B ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.sub_le _ _)) (by positivity)
              _ = _ := by ring
      _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  change ‖iteratedFDeriv ℝ m (R ∘ v) p‖ ≤ _
  refine (R.norm_iteratedFDeriv_comp_left (hv.contDiffAt (hU.mem_nhds hpU)) hmN).trans ?_
  calc
    _ ≤ ‖R‖ * (‖lpMultiply‖ * (2 : ℝ) ^ m * (K * ‖S‖ * A * B ^ m)) :=
      mul_le_mul_of_nonneg_left hSum (norm_nonneg _)
    _ = (‖R‖ * ‖lpMultiply‖ * K * ‖S‖ * A * B ^ m) * (2 : ℝ) ^ m := by ring
    _ ≤ (‖R‖ * ‖lpMultiply‖ * K * ‖S‖ * A * B ^ m) * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm) (by positivity)
    _ = C * A * B ^ m := by dsimp [C]; ring

end QG.Scalar.Fields
