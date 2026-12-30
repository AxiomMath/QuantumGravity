import QG.Scalar.Geometry.CalibrationNative.NativeProbeFourthMoment
import QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality
import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
import Mathlib.Data.Nat.Choose.Sum

/-! Explicit spatial prices for the actual quartic probe weight. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.NativeProbeRegularity

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativePlaneLocality
open QG.Scalar.Fields QG.Recognition
open private scalar_affine pair_translate_affine from QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity
open private annular_scalar_bound from QG.Scalar.Geometry.CalibrationNative.NativeProbeFourthMoment
open private scalar_probe_pair_integral scalar_probe_pair_bound from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private amplitude_of_ae from QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality

set_option maxHeartbeats 1300000

private theorem integral_norm_sq_eq_lpNorm {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    (∫ x, ‖f x‖ ^ 2) = (lpNorm f 2 volume) ^ 2 := by
  have h := sqNorm hf
  rw [sqRepEq hf, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, toReal_eLpNorm] at h
  exact h.symm

/-- The fourth moment of a translated scalar overlap in spatial Lebesgue
measure. The factor `(2π)^3` is for the original angular Fourier phase. -/
theorem scalar_probe_fourth_integral_le {f z : Amp} (hf : Annular f) (hz : Amplitude z) :
    (∫ y : Space3, ‖pairAmp f (scalar (DS.translate y z))‖ ^ 4) ≤
      (2 * Real.pi) ^ 3 * (lpNorm (fun k => f k sc) ⊤ volume) ^ 2 *
        (lpNorm (fun k => f k sc) 2 volume) ^ 2 * (lpNorm (fun k => z k sc) 2 volume) ^ 4 := by
  let g (k : Space3) := conj (f k sc) * z k sc
  let h (y : Space3) := pairAmp f (scalar (DS.translate y z))
  let Ftop := lpNorm (fun k => f k sc) ⊤ volume
  let F₂ := lpNorm (fun k => f k sc) 2 volume
  let Z₂ := lpNorm (fun k => z k sc) 2 volume
  have hg₁ : Integrable g := (hf.1.1 sc).star.integrable_mul (hz.1 sc)
  obtain ⟨B, _, hB⟩ := annular_scalar_bound hf
  have hftop : MemLp (fun k => f k sc) ⊤ volume :=
    memLp_top_of_bound (hf.1.1 sc).aestronglyMeasurable B (Eventually.of_forall hB)
  have hg₂ : MemLp g 2 volume := hftop.star.mul (hz.1 sc)
  have hEq : h = regularRemovedFourier g := funext (scalar_probe_pair_integral f z)
  obtain ⟨hh₂, hPlancherel⟩ := regularRemovedFourier_plancherel hg₁ hg₂
  rw [← hEq] at hh₂ hPlancherel
  have hgNorm : (∫ k, ‖g k‖ ^ 2) ≤ Ftop ^ 2 * Z₂ ^ 2 := by
    rw [← integral_norm_sq_eq_lpNorm (hz.1 sc), ← integral_const_mul]
    refine integral_mono_ae (hg₂.integrable_norm_pow (by decide))
      (((hz.1 sc).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _) ?_
    filter_upwards [ae_le_lpNorm_exponent_top hftop] with x hx
    simp only [g, norm_mul, Complex.norm_conj, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
  have hPoint (y : Space3) : ‖h y‖ ≤ F₂ * Z₂ := scalar_probe_pair_bound (hf.1.1 sc) (hz.1 sc) y
  have hInt : Integrable (fun y => ‖h y‖ ^ 4) := integrable_scalar_probe_fourth hf hz
  calc
    (∫ y, ‖h y‖ ^ 4) ≤ ∫ y, (F₂ * Z₂) ^ 2 * ‖h y‖ ^ 2 := by
      refine integral_mono hInt ((hh₂.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _) ?_
      intro y
      change ‖h y‖ ^ 4 ≤ (F₂ * Z₂) ^ 2 * ‖h y‖ ^ 2
      rw [show ‖h y‖ ^ (4 : ℕ) = ‖h y‖ ^ 2 * ‖h y‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hPoint y) 2) (sq_nonneg _)
    _ = (F₂ * Z₂) ^ 2 * ((2 * Real.pi) ^ 3 * ∫ k, ‖g k‖ ^ 2) := by
      rw [integral_const_mul, hPlancherel]
    _ ≤ (F₂ * Z₂) ^ 2 * ((2 * Real.pi) ^ 3 * (Ftop ^ 2 * Z₂ ^ 2)) := by
      gcongr
    _ = _ := by
      change _ = (2 * Real.pi) ^ 3 * Ftop ^ 2 * F₂ ^ 2 * Z₂ ^ 4
      ring

private theorem affine_complex_jet_le {n : ℕ} (a : Option (Fin n) → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hA : ∀ i, ‖a i‖ ≤ L) (k : ℕ) {p : Fin n → ℝ} (hp : p ∈ closedBall 0 1) :
    let f := fun b : Fin n → ℝ => a none + ∑ l, b l • a (some l)
    ContDiff ℝ k f ∧ ‖iteratedFDeriv ℝ k f p‖ ≤ ((n : ℝ) + 1) * L := by
  let T : (Fin n → ℝ) →L[ℝ] ℂ := ∑ l, (ContinuousLinearMap.proj l).smulRight (a (some l))
  have hT (b : Fin n → ℝ) : T b = ∑ l, b l • a (some l) := by
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  have hTnorm : ‖T‖ ≤ (n : ℝ) * L := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro b
    rw [hT]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin n, ‖b‖ * L := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm b l) (hA (some l)) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let f := fun b : Fin n → ℝ => a none + T b
  have hF : (fun b : Fin n → ℝ => a none + ∑ l, b l • a (some l)) = f :=
    funext fun b => congrArg (a none + ·) (hT b).symm
  change ContDiff ℝ k _ ∧ ‖iteratedFDeriv ℝ k _ p‖ ≤ _
  rw [hF]
  refine ⟨contDiff_const.add T.contDiff, ?_⟩
  have hDiff : fderiv ℝ f = fun _ => T := funext fun b => (T.hasFDerivAt.const_add (a none)).fderiv
  rcases k with _ | _ | k
  · rw [norm_iteratedFDeriv_zero]
    have hp' : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp
    have hTp : ‖T p‖ ≤ (n : ℝ) * L := calc
      _ ≤ ‖T‖ * ‖p‖ := T.le_opNorm p
      _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg _) hp'
      _ ≤ _ := hTnorm
    exact (norm_add_le _ _).trans ((add_le_add (hA none) hTp).trans_eq (by ring))
  · rw [norm_iteratedFDeriv_one, hDiff]
    exact hTnorm.trans (by nlinarith)
  · rw [← norm_iteratedFDeriv_fderiv, hDiff, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    positivity

private theorem explicit_quartic_jet_le {m n : ℕ} (a : Fin m → Option (Fin n) → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hA : ∀ i l, ‖a i l‖ ≤ L) (k : ℕ)
    {p : Fin n → ℝ} (hp : p ∈ closedBall 0 1) :
    ‖iteratedFDeriv ℝ k (fun b : Fin n → ℝ =>
      (∑ i, ‖a i none + ∑ l, b l • a i (some l)‖ ^ 2) ^ 2) p‖ ≤
        ((m : ℝ)^2 * (4 : ℝ)^k * ((n : ℝ) + 1)^4) * L^4 := by
  let f (i : Fin m) (b : Fin n → ℝ) := a i none + ∑ l, b l • a i (some l)
  let D := ((n : ℝ) + 1) * L
  have hDiff (i : Fin m) (q : ℕ) : ContDiff ℝ q (f i) := (affine_complex_jet_le (a i) hL (hA i) q hp).1
  have hJet (i : Fin m) (q : ℕ) : ‖iteratedFDeriv ℝ q (f i) p‖ ≤ D :=
    (affine_complex_jet_le (a i) hL (hA i) q hp).2
  have hSq (i : Fin m) (q : ℕ) :
      ‖iteratedFDeriv ℝ q (fun b => ‖f i b‖ ^ 2) p‖ ≤ (2 : ℝ)^q * D^2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    have hInner := (innerSL ℝ (E := ℂ)).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (hDiff i q) (hDiff i q) p le_rfl (norm_innerSL_le ℝ)
    refine hInner.trans ?_
    calc
      _ ≤ ∑ l ∈ Finset.range (q + 1), (q.choose l : ℝ) * D^2 := by
        apply Finset.sum_le_sum
        intro l _
        rw [mul_assoc, pow_two D]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hJet i l) (hJet i (q-l)) (norm_nonneg _) (by dsimp [D]; positivity))
          (by positivity)
      _ = _ := by simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  let P (b : Fin n → ℝ) := ∑ i, ‖f i b‖ ^ 2
  have hDiffP (q : ℕ) : ContDiff ℝ q P := ContDiff.sum fun i _ => (hDiff i q).norm_sq ℂ
  have hJetP (q : ℕ) : ‖iteratedFDeriv ℝ q P p‖ ≤ (m : ℝ) * ((2 : ℝ)^q * D^2) := by
    simp only [P, iteratedFDeriv_fun_sum_apply fun i _ => ((hDiff i q).norm_sq ℂ).contDiffAt]
    exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hSq i q))
  change ‖iteratedFDeriv ℝ k (fun b => P b ^ 2) p‖ ≤ _
  simp_rw [pow_two (P _)]
  refine (norm_iteratedFDeriv_mul_le (hDiffP k) (hDiffP k) p le_rfl).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((m : ℝ)^2 * (2 : ℝ)^k * D^4) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hProd : ((m : ℝ) * ((2 : ℝ)^i * D^2)) * ((m : ℝ) * ((2 : ℝ)^(k-i) * D^2)) =
          (m : ℝ)^2 * (2 : ℝ)^k * D^4 := calc
        _ = (m : ℝ)^2 * ((2 : ℝ)^i * (2 : ℝ)^(k-i)) * D^4 := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']
      rw [← hProd, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hJetP i) (hJetP (k-i)) (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      dsimp [D]
      have hFour : (4 : ℝ)^k = (2 : ℝ)^k * (2 : ℝ)^k := by
        rw [← mul_pow]
        norm_num
      rw [hFour]
      ring

/-- A single explicit envelope for the derivative of the original translated
outer quartic on the closed unit parameter ball. Its integral is priced by
ordinary scalar Lebesgue norms of the stage probes, centre, and directions. -/
theorem affine_probePower_sq_explicit_price {s : Schedule} {j n : ℕ} (S : Stage s j)
    {w : Amp} (hw : Amplitude w) {v : Fin n → Amp} (hv : ∀ l, Amplitude (v l)) :
    let z (l : Option (Fin n)) := l.elim w v
    let W (y : Space3) := ∑ i, ∑ l, ‖pairAmp (S.probe i) (scalar (DS.translate y (z l)))‖ ^ 4
    Integrable W ∧ (∀ y, 0 ≤ W y) ∧
      (∫ y, W y) ≤ ∑ i, ∑ l : Option (Fin n),
        (2 * Real.pi) ^ 3 * (lpNorm (fun a => S.probe i a sc) ⊤ volume) ^ 2 *
          (lpNorm (fun a => S.probe i a sc) 2 volume) ^ 2 * (lpNorm (fun a => z l a sc) 2 volume) ^ 4 ∧
      ∀ k : ℕ, ∀ p ∈ closedBall (0 : Fin n → ℝ) 1, ∀ y : Space3,
        ‖iteratedFDeriv ℝ k
          (fun b : Fin n → ℝ => probePower S.probe (DS.translate y (w + ∑ l, b l • v l)) ^ 2) p‖
          ≤ ((S.count : ℝ)^2 * (4 : ℝ)^k * ((n : ℝ) + 1)^4) * W y := by
  let z (l : Option (Fin n)) : Amp := l.elim w v
  have hz (l : Option (Fin n)) : Amplitude (z l) := by cases l with
    | none => exact hw
    | some l => exact hv l
  let a (y : Space3) (i : Fin S.count) (l : Option (Fin n)) :=
    pairAmp (S.probe i) (scalar (DS.translate y (z l)))
  let W (y : Space3) : ℝ := ∑ i, ∑ l, ‖a y i l‖ ^ 4
  have hWi (i : Fin S.count) (l : Option (Fin n)) : Integrable (fun y => ‖a y i l‖ ^ 4) :=
    integrable_scalar_probe_fourth (S.probes i).1 (hz l)
  have hW (y : Space3) : 0 ≤ W y := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => by positivity
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hWi i l, hW, ?_, ?_⟩
  · change (∫ y, W y) ≤ _
    unfold W
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ => hWi i l)]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_finsetSum _ fun l _ => hWi i l]
    exact Finset.sum_le_sum fun l _ => scalar_probe_fourth_integral_le (S.probes i).1 (hz l)
  · intro k p hp y
    have hEq (b : Fin n → ℝ) :
        probePower S.probe (DS.translate y (w + ∑ l, b l • v l)) ^ 2 =
          (∑ i, ‖a y i none + ∑ l, b l • a y i (some l)‖ ^ 2) ^ 2 := by
      unfold probePower
      simp only [scalar_translate, scalar_affine,
        pair_translate_affine (S.probes _).1.1 (amplitude_scalar_part hw)
          (fun l => amplitude_scalar_part (hv l))]
      simp only [a, z, Option.elim, scalar_translate, Complex.real_smul]
    let L := Real.sqrt (Real.sqrt (W y))
    have hL : 0 ≤ L := Real.sqrt_nonneg _
    have hLp : L ^ 4 = W y := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hW y)]
    have hA (i : Fin S.count) (l : Option (Fin n)) : ‖a y i l‖ ≤ L := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) hL (by decide : (4 : ℕ) ≠ 0)).mp
      rw [hLp]
      calc
        _ ≤ ∑ q : Option (Fin n), ‖a y i q‖ ^ 4 :=
          Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ l)
        _ ≤ W y := Finset.single_le_sum (f := fun q : Fin S.count => ∑ l, ‖a y q l‖ ^ 4)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    rw [funext hEq]
    simpa only [hLp] using explicit_quartic_jet_le (a y) hL hA k hp

private theorem native_scalar_lpNorm_eq {R : ℝ} (hR : 0 < R) (j : ℕ) {y : Amp}
    (hy : Amplitude (toAmp units y)) :
    lpNorm (fun a => native R j y a sc) 2 volume =
      (R / r j) * lpNorm (fun a => toAmp units y a sc) 2 volume := by
  have hRatio : 0 < R / r j := div_pos hR (by unfold r; positivity)
  have hEq : scalar (native R j y) = (R / r j) • dilate (R / r j) (scalar (toAmp units y)) := by
    funext a i
    rcases i with ⟨i, t⟩ | ⟨⟩
    · simp [scalar, native, dilate]
    · rfl
  rw [← normAmp_scalar_eq_lpNorm (amplitude_native hR j hy), ← normAmp_scalar_eq_lpNorm hy,
    hEq, normAmp_smul_real (dilate_valid hRatio (amplitude_scalar_part hy)) hRatio.le, normAmp_dilate hRatio]

/-- The explicit prices on the prescribed native plane. Each fourth
moment uses the scalar norm before the native change of scale, with the
exact fourth power of `R / r_j` from that state's dilation. -/
theorem native_probePower_sq_explicit_price {s : Schedule} {j n : ℕ} (S : Stage s j)
    {R : ℝ} (hR : 0 < R) {y : Amp} (hy : Amplitude (toAmp units y)) {v : Fin n → Amp}
    (hv : ∀ i, Amplitude (v i)) :
    let z (l : Option (Fin n)) := l.elim (native R j y) (fun i => native R j (toEnergy units (v i)))
    let G : Option (Fin n) → Amp := fun l => l.elim (toAmp units y) v
    let W (a : Space3) := ∑ i, ∑ l, ‖pairAmp (S.probe i) (scalar (DS.translate a (z l)))‖ ^ 4
    Integrable W ∧ (∀ a, 0 ≤ W a) ∧
      (∫ a, W a) ≤ ∑ i, ∑ l : Option (Fin n),
        (2 * Real.pi) ^ 3 * (lpNorm (fun a => S.probe i a sc) ⊤ volume) ^ 2 *
          (lpNorm (fun a => S.probe i a sc) 2 volume) ^ 2 *
          ((R / r j)^4 * (lpNorm (fun a => G l a sc) 2 volume) ^ 4) ∧
      ∀ k : ℕ, ∀ p ∈ closedBall (0 : Fin n → ℝ) 1, ∀ a : Space3,
        ‖iteratedFDeriv ℝ k (fun b => probePower S.probe (DS.translate a (nativePlane R j y v b)) ^ 2) p‖
          ≤ ((S.count : ℝ)^2 * (4 : ℝ)^k * ((n : ℝ) + 1)^4) * W a := by
  obtain ⟨hInt, hPos, hMoment, hJet⟩ := affine_probePower_sq_explicit_price S
    (amplitude_native hR j hy) (fun i => amplitude_native_direction hR j (hv i))
  refine ⟨hInt, hPos, hMoment.trans_eq ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    cases l with
    | none => simp only [Option.elim, native_scalar_lpNorm_eq hR j hy, mul_pow]
    | some l =>
      have hEq := (QG.Scalar.Fields.toAmp_toEnergy units (v l)).symm
      have hAmp := amplitude_of_ae (hv l) hEq
      have hNorm : lpNorm (fun a => toAmp units (toEnergy units (v l)) a sc) 2 volume =
          lpNorm (fun a => v l a sc) 2 volume := by
        have hScalar : (fun a => toAmp units (toEnergy units (v l)) a sc) =ᵐ[volume]
            (fun a => v l a sc) := hEq.symm.mono fun _ h => congrFun h sc
        rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae hScalar]
      simp only [Option.elim, native_scalar_lpNorm_eq hR j hAmp, hNorm, mul_pow]
  · intro k p hp a
    simp_rw [nativePlane_eq_affine]
    exact hJet k p hp a

end QG.Scalar.Geometry.NativeProbeRegularity
