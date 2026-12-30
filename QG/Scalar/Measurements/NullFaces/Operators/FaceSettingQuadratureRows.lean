import QG.Scalar.Measurements.NullFaces.Operators.FaceNormalQuadratureRows
import QG.Scalar.Measurements.NullFaces.Operators.FaceOrdinaryNormalRows
import QG.Scalar.Measurements.NullFaces.Operators.FaceHighBandPairs

/-! Weighted finite-family estimates for the ordinary difference and the
signed Wick correction on the same combined cut. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Witness

open private frame_normAmp from QG.Boson.SpinForm
open private one_mode_norm_sq from QG.Boson.Removal.Linear

private theorem faceNormAmp_le_dyadicWeight (c : Constants) (R : ℝ) {f : Amp}
    (hf : Amplitude f)
    (hw : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f)) :
    normAmp f ≤ normAmp (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f) := by
  have h (x : Modes 1) : ‖modeProd f x‖ ≤
      ‖modeProd (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) f) x‖ := by
    simp only [modeProd, Fin.prod_univ_one, weightAmp, Pi.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
  have hi := integral_mono ((modeProd_memLp hf).integrable_norm_pow (by decide))
    ((modeProd_memLp hw).integrable_norm_pow (by decide))
    (fun x : Modes 1 => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
  rw [one_mode_norm_sq hf, one_mode_norm_sq hw] at hi
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hi

/-- The energy factor in the ordinary and Wick row estimates. -/
def faceQuadratureRowEnergy (D R : ℝ) : ℝ :=
  (Real.sqrt D + Real.sqrt (D + R)) * (9 * (1 + D))

/-- The uniform fibre factor for a single high-band normal ordering. -/
def faceQuadratureRowFibre (C : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card (Spins 3) : ℝ)^2 * (16 * (36 * faceFibreConstant C)))

private theorem faceQuadratureRowFibre_sq (C : ℝ) :
    (faceQuadratureRowFibre C)^2 = (Fintype.card (Spins 3) : ℝ)^2 * (16 * (36 * faceFibreConstant C)) := by
  unfold faceQuadratureRowFibre
  exact Real.sq_sqrt (by positivity [faceFibreConstant_nonneg C])

variable {H Y : Hilbert} {c : Constants} {ι : Type} {u : ι → Amp} {s : Finset ι}
variable (F : Fock H c.hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y) (E : Spectrum Y)
  (w : s → ℝ) (hw : ∀ i, 0 < w i) {D R : ℝ} (hD : 0 ≤ D) (hR : 1 ≤ R)
  (r : s → Amp) (hr : ∀ i, Amplitude (r i))
  (hrW : ∀ i, Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) (r i)))

include hD hR hr hrW in
set_option maxHeartbeats 1300000 in
/-- Two system legs and the copied quadrature give the uniform estimate
for one signed high-band correction. The same dyadic norm measures the
original correction amplitudes for the linear and Wick estimates. -/
theorem faceWickCorrection_quadrature_rows {L C Green : ℝ} (hL : 1 ≤ L) (hG : 0 ≤ Green)
    (cut : ShearCut) {K : Shell 3 → Spins 3 → ℂ}
    (hKm : ∀ a, Measurable fun k => K k a)
    (hKb : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio cut k)
    (hRows : ∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 *
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) (r i))^2 ≤ Green^2)
    (q : ℂ) :
    let S := faceFockSectors F
    let P := (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D)
    let b := faceAuxiliaryOccupationBasis F hu hOrtho
    let Z := fun i => faceAuxiliaryQuadratureCut b w hw D R i q
    let G := fun {d e : ℕ} (de : d + e = 2) i =>
      faceHighBandPairKernel de (fun k => c.hbar * ‖k‖) R L K (frameRep (shift (r i)))
    ∃ N : Op Y,
      (∀ (x z : H.E) (v a : (faceSelectedFock F u s).E), P x = x →
        ⟪J.pair z a, N (J.pair x v)⟫_ℂ =
          ∑ i, (-(1 / (2 * (c.hbar : ℂ))) *
            (normal S (G (d := 2) (e := 0) rfl i) z x -
              2 * normal S (G (d := 1) (e := 1) rfl i) z x +
              normal S (G (d := 0) (e := 2) rfl i) z x)) * ⟪a, Z i v⟫_ℂ) ∧
      ‖N * E.P (Iic D)‖ ≤ (8 * ‖1 / (2 * (c.hbar : ℂ))‖ * faceQuadratureRowFibre C) *
        ‖q‖ * faceQuadratureRowEnergy D R * Green := by
  intro S P b Z G
  let ω := faceDyadicSymbol c.hbar R
  let h : Space3 → ℝ := fun k => c.hbar * ‖k‖
  have hm : Measurable h := by dsimp only [h]; fun_prop
  have he (k : Space3) : h (-k) = h k := by simp only [h, norm_neg]
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hω (k : Space3) : 0 ≤ ω k := (mul_nonneg c.quantum.le (norm_nonneg _)).trans
    (faceDyadicRound_bounds hRpos (mul_nonneg c.quantum.le (norm_nonneg k))).1
  have hωPos (k : Space3) (hk : k ≠ 0) : 0 < ω k := (mul_pos c.quantum (norm_pos_iff.mpr hk)).trans_le
    (faceDyadicRound_bounds hRpos (mul_nonneg c.quantum.le (norm_nonneg k))).1
  have hωHigh (k : Space3) (hk : R < h k) : 1 ≤ ω k := hR.trans (hk.le.trans
    (faceDyadicRound_bounds hRpos (mul_nonneg c.quantum.le (norm_nonneg k))).1)
  let g (i : s) := normAmp (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) (r i))
  let Fibre := faceQuadratureRowFibre C
  have hF : 0 ≤ Fibre := Real.sqrt_nonneg _
  have hShift (i : s) : normAmp (frameRep (shift (r i))) ≤ 2 * g i := by
    rw [frame_normAmp]
    exact (shift_bound (hr i)).trans
      (mul_le_mul_of_nonneg_left (faceNormAmp_le_dyadicWeight c R (hr i) (hrW i)) (by norm_num))
  have hOne {d e : ℕ} (de : d + e = 2) (i : s) :=
    faceHighBandPair_weighted de (faceDyadicSymbol_measurable c.hbar R) hm he R hωHigh cut hL hKm hKb
      (frameRep_real (shift (r i))).1
  have hMass {d e : ℕ} (de : d + e = 2) (i : s) :
      (∫ p, ‖faceWickWeightedKernel ω (G de i) p‖ ^ 2 ∂(dm d).prod (dm e)) ≤
        (2 * Fibre)^2 * (g i)^2 := by
    have hn := (hOne de i).2.2
    rw [← faceQuadratureRowFibre_sq] at hn
    apply hn.trans
    calc
      _ ≤ Fibre^2 * (2 * g i)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hShift i) 2) (sq_nonneg _)
      _ = _ := by ring
  have hRep {d e : ℕ} (de : d + e = 2) :=
    faceSelected_normalQuadrature_rows F hu hOrtho J E hω hωPos (faceDyadicSymbol_measurable c.hbar R)
      w hw hD hRpos.le (le_of_eq de) (G de) (fun i => (hOne de i).1.aestronglyMeasurable)
      (fun i => (hOne de i).2.1) g (mul_nonneg (by norm_num) hF) hG (hMass de) hRows q
  obtain ⟨N20, h20, n20⟩ := hRep (d := 2) (e := 0) rfl
  obtain ⟨N11, h11, n11⟩ := hRep (d := 1) (e := 1) rfl
  obtain ⟨N02, h02, n02⟩ := hRep (d := 0) (e := 2) rfl
  let β : ℂ := -(1 / (2 * (c.hbar : ℂ)))
  refine ⟨β • (N20 - (2 : ℂ) • N11 + N02), ?_, ?_⟩
  · intro x z v a hx
    simp only [smul_apply, add_apply, sub_apply, inner_smul_right, inner_add_right, inner_sub_right,
      h20 x z v a hx, h11 x z v a hx, h02 x z v a hx, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [β, S, Z, b]
    ring
  · let M := ‖q‖ * (Real.sqrt D + Real.sqrt (D + R)) * (9 * (1 + D) * (2 * Fibre * Green))
    rw [smul_mul_assoc, norm_smul, add_mul, sub_mul, smul_mul_assoc]
    calc
      _ ≤ ‖β‖ * (‖N20 * E.P (Iic D)‖ + ‖(2 : ℂ) • (N11 * E.P (Iic D))‖ + ‖N02 * E.P (Iic D)‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) (norm_nonneg _)
      _ ≤ ‖β‖ * (M + 2 * M + M) := by
        rw [norm_smul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add n20 (mul_le_mul_of_nonneg_left n11 (by norm_num))) n02) (norm_nonneg _)
      _ = _ := by simp only [β, norm_neg, M, faceQuadratureRowEnergy, Fibre]; ring

include hD hR hr hrW in
set_option maxHeartbeats 1100000 in
/-- The ordinary correction uses the same copied ladder and weighted row
norm, with the two one-leg system kernels. -/
theorem faceOrdinaryCorrection_quadrature_rows {Green : ℝ} (hG : 0 ≤ Green)
    (hRows : ∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 *
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) (r i))^2 ≤ Green^2)
    (q : ℂ) :
    let S := faceFockSectors F
    let P := (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D)
    let b := faceAuxiliaryOccupationBasis F hu hOrtho
    let Z := fun i => faceAuxiliaryQuadratureCut b w hw D R i q
    ∃ N : Op Y,
      (∀ (x z : H.E) (v a : (faceSelectedFock F u s).E), P x = x →
        ⟪J.pair z a, N (J.pair x v)⟫_ℂ =
          ∑ i, (-Complex.I * (normal S (faceOrdinaryCreationKernel (r i)) z x -
            normal S (faceOrdinaryLoweringKernel (r i)) z x)) * ⟪a, Z i v⟫_ℂ) ∧
      ‖N * E.P (Iic D)‖ ≤ 2 * ‖q‖ * faceQuadratureRowEnergy D R * Green := by
  intro S P b Z
  let ω := faceDyadicSymbol c.hbar R
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hω (k : Space3) : 0 ≤ ω k := (mul_nonneg c.quantum.le (norm_nonneg _)).trans
    (faceDyadicRound_bounds hRpos (mul_nonneg c.quantum.le (norm_nonneg k))).1
  have hωPos (k : Space3) (hk : k ≠ 0) : 0 < ω k := (mul_pos c.quantum (norm_pos_iff.mpr hk)).trans_le
    (faceDyadicRound_bounds hRpos (mul_nonneg c.quantum.le (norm_nonneg k))).1
  let g (i : s) := normAmp (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) (r i))
  have h10 (i : s) := faceOrdinaryCreation_mass ω (hr i) (hrW i)
  have h01 (i : s) := faceOrdinaryLowering_mass ω (hr i) (hrW i)
  obtain ⟨N10, hN10, n10⟩ := faceSelected_normalQuadrature_rows F hu hOrtho J E hω hωPos
    (faceDyadicSymbol_measurable c.hbar R) w hw hD hRpos.le (by decide)
    (fun i => faceOrdinaryCreationKernel (r i)) (fun i => (h10 i).1.aestronglyMeasurable)
    (fun i => (h10 i).2.1) g zero_le_one hG (fun i => by rw [(h10 i).2.2, one_pow, one_mul]) hRows q
  obtain ⟨N01, hN01, n01⟩ := faceSelected_normalQuadrature_rows F hu hOrtho J E hω hωPos
    (faceDyadicSymbol_measurable c.hbar R) w hw hD hRpos.le (by decide)
    (fun i => faceOrdinaryLoweringKernel (r i)) (fun i => (h01 i).1.aestronglyMeasurable)
    (fun i => (h01 i).2.1) g zero_le_one hG (fun i => by rw [(h01 i).2.2, one_pow, one_mul]) hRows q
  refine ⟨(-Complex.I) • (N10 - N01), ?_, ?_⟩
  · intro x z v a hx
    simp only [smul_apply, sub_apply, inner_smul_right, inner_sub_right,
      hN10 x z v a hx, hN01 x z v a hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [S, Z, b]
    ring
  · rw [smul_mul_assoc, norm_smul, norm_neg, Complex.norm_I, one_mul, sub_mul]
    apply (norm_sub_le _ _).trans ((add_le_add n10 n01).trans_eq ?_)
    simp only [one_mul, faceQuadratureRowEnergy]
    ring

end QG.Scalar.Laboratory
