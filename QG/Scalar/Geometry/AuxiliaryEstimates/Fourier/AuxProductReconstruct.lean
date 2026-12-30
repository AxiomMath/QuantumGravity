import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxModeProduct
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Inverse Fourier evaluation sends normalized mode convolution to multiplication. -/

noncomputable section
open Filter MeasureTheory
open scoped Convolution ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem phase_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem twisted_integrable {f : Space3 → ℂ} (hf : Integrable f volume)
    (a : ℝ) (x : Space3) : Integrable (fun k => cis (a + ⟪k, x⟫_ℝ) * f k) volume := by
  refine hf.norm.mono' (?_ : AEStronglyMeasurable _ volume) (Eventually.of_forall fun k => ?_)
  · apply AEStronglyMeasurable.mul _ hf.aestronglyMeasurable
    exact (show Continuous (fun k : Space3 => cis (a + ⟪k, x⟫_ℝ)) by unfold cis; fun_prop).aestronglyMeasurable
  · simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]

private theorem integral_norm_modePair_le {f g : ℤ → Space3 → ℂ} (l m : ℤ)
    (hf : Integrable (f m) volume) (hg : Integrable (g (l - m)) volume) :
    (∫ k, ‖modePair f g l m k‖) ≤ (∫ k, ‖f m k‖) * ∫ k, ‖g (l - m) k‖ := by
  let F := fun k => ‖f m k‖
  let G := fun k => ‖g (l - m) k‖
  let L := ContinuousLinearMap.mul ℝ ℝ
  calc
    _ ≤ ∫ k, (F ⋆[L, volume] G) k := by
      apply integral_mono_ae ((hf.integrable_convolution _ hg).norm) (hf.norm.integrable_convolution L hg.norm)
      exact Eventually.of_forall fun k => by
        simpa only [modePair, convolution_def, ContinuousLinearMap.mul_apply', norm_mul, F, G, L] using
          norm_integral_le_integral_norm (fun y : Space3 => f m y * g (l - m) (k - y))
    _ = _ := integral_convolution L hf.norm hg.norm

theorem modePair_summable_ae {f g : ℤ → Space3 → ℂ}
    (hf : ∀ m, Integrable (f m) volume) (hg : ∀ m, Integrable (g m) volume)
    (hs : Summable (fun m => ∫ k, ‖f m k‖)) (hs' : Summable (fun m => ∫ k, ‖g m k‖)) (l : ℤ) :
    ∀ᵐ k ∂volume, Summable (fun m : ℤ => ‖modePair f g l m k‖) := by
  have hbound (m : ℤ) := integral_norm_modePair_le l m (hf m) (hg (l - m))
  have hsum := Summable.of_nonneg_of_le (fun m => integral_nonneg fun k => norm_nonneg (modePair f g l m k))
    hbound ((hs.mul_of_nonneg hs' (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun _ => integral_nonneg fun _ => norm_nonneg _)).comp_injective
        (i := fun m : ℤ => (m, l - m)) fun _ _ h => congrArg Prod.fst h)
  have he (m : ℤ) : eLpNorm (modePair f g l m) 1 volume = ENNReal.ofReal (∫ k, ‖modePair f g l m k‖) := by
    have h : Integrable (modePair f g l m) volume :=
      (hf m).integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) (hg (l - m))
    rw [eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable, ofReal_integral_norm_eq_lintegral_enorm h]
  apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum]
  exact ENNReal.ofReal_ne_top

theorem modeProduct_sub_left_ae {f g h : ℤ → Space3 → ℂ}
    (hf : ∀ m, Integrable (f m) volume) (hg : ∀ m, Integrable (g m) volume)
    (hh : ∀ m, Integrable (h m) volume) (sf : Summable (fun m => ∫ k, ‖f m k‖))
    (sg : Summable (fun m => ∫ k, ‖g m k‖)) (sh : Summable (fun m => ∫ k, ‖h m k‖)) (l : ℤ) :
    modeProduct (fun m k => f m k - g m k) h l =ᵐ[volume]
      fun k => modeProduct f h l k - modeProduct g h l k := by
  have hPair (m : ℤ) : ∀ᵐ k ∂volume, modePair (fun m k => f m k - g m k) h l m k =
      modePair f h l m k - modePair g h l m k := by
    let L := ContinuousLinearMap.mul ℝ ℂ
    filter_upwards [((hf m).convolution_integrand L (hh (l - m))).prod_right_ae,
      ((hg m).convolution_integrand L (hh (l - m))).prod_right_ae] with k hk hk'
    change Integrable (fun y => f m y * h (l - m) (k - y)) volume at hk
    change Integrable (fun y => g m y * h (l - m) (k - y)) volume at hk'
    simp only [modePair, convolution_def, ContinuousLinearMap.mul_apply', sub_mul]
    exact integral_sub hk hk'
  filter_upwards [ae_all_iff.mpr hPair, modePair_summable_ae hf hh sf sh l,
    modePair_summable_ae hg hh sg sh l] with k hp h₁ h₂
  unfold modeProduct
  exact (tsum_congr hp).trans (h₁.of_norm.tsum_sub h₂.of_norm)

theorem modeProduct_sub_right_ae {f g h : ℤ → Space3 → ℂ}
    (hf : ∀ m, Integrable (f m) volume) (hg : ∀ m, Integrable (g m) volume)
    (hh : ∀ m, Integrable (h m) volume) (sf : Summable (fun m => ∫ k, ‖f m k‖))
    (sg : Summable (fun m => ∫ k, ‖g m k‖)) (sh : Summable (fun m => ∫ k, ‖h m k‖)) (l : ℤ) :
    modeProduct f (fun m k => g m k - h m k) l =ᵐ[volume]
      fun k => modeProduct f g l k - modeProduct f h l k := by
  have hPair (m : ℤ) : ∀ᵐ k ∂volume, modePair f (fun m k => g m k - h m k) l m k =
      modePair f g l m k - modePair f h l m k := by
    let L := ContinuousLinearMap.mul ℝ ℂ
    filter_upwards [((hf m).convolution_integrand L (hg (l - m))).prod_right_ae,
      ((hf m).convolution_integrand L (hh (l - m))).prod_right_ae] with k hk hk'
    change Integrable (fun y => f m y * g (l - m) (k - y)) volume at hk
    change Integrable (fun y => f m y * h (l - m) (k - y)) volume at hk'
    simp only [modePair, convolution_def, ContinuousLinearMap.mul_apply', mul_sub]
    exact integral_sub hk hk'
  filter_upwards [ae_all_iff.mpr hPair, modePair_summable_ae hf hg sf sg l,
    modePair_summable_ae hf hh sf sh l] with k hp h₁ h₂
  unfold modeProduct
  exact (tsum_congr hp).trans (h₁.of_norm.tsum_sub h₂.of_norm)

private theorem auxFourierMode_modePair {f g : ℤ → Space3 → ℂ} (Q t : ℝ)
    (x : Space3) (l m : ℤ) (hf : Integrable (f m) volume) (hg : Integrable (g (l - m)) volume) :
    auxFourierMode Q (fun p => modePair f g p m) t x l =
      auxFourierMode Q f t x m * auxFourierMode Q g t x (l - m) := by
  let phase (p : ℤ) (k : Space3) := cis ((p : ℝ) * (t + Q * x 2) + ⟪k, x⟫_ℝ)
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hphase (k y : Space3) : phase l k = phase m y * phase (l - m) (k - y) := by
    dsimp only [phase]
    rw [← phase_add, Int.cast_sub, inner_sub_left]
    congr 1
    ring
  let F := fun k => phase m k * f m k
  let G := fun k => phase (l - m) k * g (l - m) k
  calc
    _ = ∫ k, (F ⋆[L, volume] G) k := by
      unfold auxFourierMode
      congr with k
      change phase l k * (∫ y, f m y * g (l - m) (k - y)) = ∫ y, F y * G (k - y)
      rw [← integral_const_mul]
      congr with y
      rw [hphase]
      unfold F G
      ring
    _ = _ := integral_convolution L (twisted_integrable hf _ x) (twisted_integrable hg _ x)

private theorem fourierMode_norm_le (Q t : ℝ) (x : Space3) (f : ℤ → Space3 → ℂ) (l : ℤ) :
    ‖auxFourierMode Q f t x l‖ ≤ ∫ k, ‖f l k‖ := by
  unfold auxFourierMode
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]

private theorem auxFourierMode_modeProduct {f g : ℤ → Space3 → ℂ} (Q t : ℝ) (x : Space3) (l : ℤ)
    (hf : ∀ m, Integrable (f m) volume) (hg : ∀ m, Integrable (g m) volume)
    (hs : Summable (fun m => ∫ k, ‖f m k‖)) (hs' : Summable (fun m => ∫ k, ‖g m k‖)) :
    auxFourierMode Q (modeProduct f g) t x l =
      ∑' m : ℤ, auxFourierMode Q f t x m * auxFourierMode Q g t x (l - m) := by
  let F (m : ℤ) (k : Space3) := cis ((l : ℝ) * (t + Q * x 2) + ⟪k, x⟫_ℝ) * modePair f g l m k
  have hi (m : ℤ) : Integrable (F m) volume :=
    twisted_integrable ((hf m).integrable_convolution _ (hg (l - m))) _ x
  have hsum : Summable (fun m => ∫ k, ‖F m k‖) := by
    have hb (m : ℤ) : (∫ k, ‖F m k‖) ≤ (∫ k, ‖f m k‖) * (∫ k, ‖g (l - m) k‖) := by
      simpa only [F, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul] using
        integral_norm_modePair_le l m (hf m) (hg (l - m))
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hb
      ((hs.mul_of_nonneg hs' (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun _ => integral_nonneg fun _ => norm_nonneg _)).comp_injective
          (i := fun m : ℤ => (m, l - m)) fun _ _ h => congrArg Prod.fst h)
  calc
    _ = ∫ k, ∑' m, F m k := by simp only [auxFourierMode, modeProduct, F, tsum_mul_left]
    _ = ∑' m, ∫ k, F m k := (integral_tsum_of_summable_integral_norm hi hsum).symm
    _ = _ := tsum_congr fun m => auxFourierMode_modePair Q t x l m (hf m) (hg (l - m))

def evalMode (Q : ℝ) (f : ℤ → Space3 → ℂ) (t : ℝ) (x : Space3) : ℂ :=
  (auxFourierNormalization : ℂ) * ∑' l, auxFourierMode Q f t x l

theorem evalMode_modeProduct {f g : ℤ → Space3 → ℂ} (Q t : ℝ) (x : Space3)
    (hf : ∀ m, Integrable (f m) volume) (hg : ∀ m, Integrable (g m) volume)
    (hs : Summable (fun m => ∫ k, ‖f m k‖)) (hs' : Summable (fun m => ∫ k, ‖g m k‖)) :
    (auxFourierNormalization : ℂ) * evalMode Q (modeProduct f g) t x =
      evalMode Q f t x * evalMode Q g t x := by
  let F := auxFourierMode Q f t x
  let G := auxFourierMode Q g t x
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hF : Summable (fun m => ‖F m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fourierMode_norm_le Q t x f) hs
  have hG : Summable (fun m => ‖G m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fourierMode_norm_le Q t x g) hs'
  let h := fun p : ℤ × ℤ => F p.2 * G (p.1 - p.2)
  have hsum : Summable h := e.summable_iff.mp (by
    simpa only [Function.comp_def, h, e, Equiv.coe_fn_mk, add_sub_cancel_left] using
      summable_mul_of_summable_norm hF hG)
  have hprod : (∑' l, auxFourierMode Q (modeProduct f g) t x l) =
      (∑' m, F m) * (∑' m, G m) := by
    simp only [auxFourierMode_modeProduct Q t x _ hf hg hs hs']
    calc
      _ = ∑' p, h p := hsum.tsum_prod.symm
      _ = ∑' p : ℤ × ℤ, F p.1 * G p.2 := by simpa [h, e] using (e.tsum_eq h).symm
      _ = _ := (tsum_mul_tsum_of_summable_norm hF hG).symm
  simp only [evalMode, hprod]
  change (auxFourierNormalization : ℂ) * (auxFourierNormalization * ((∑' m, F m) * ∑' m, G m)) = _
  ring

private theorem modeMass_le_weighted (s : ℕ) {f : ℤ → Space3 → ℂ} {l : ℤ}
    (hf : AEStronglyMeasurable (f l) volume) :
    eLpNorm (f l) 1 volume ≤ eLpNorm (weightedMode s f l) 1 volume := by
  apply eLpNorm_mono hf
  intro k
  have hs (r : ℝ) : 1 ≤ Real.sqrt (1 + r ^ 2) := by
    have h : (1 : ℝ) ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hw : 1 ≤ auxModeWeight s l k :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (hs l) (hs ‖k‖))
  rw [norm_weightedMode]
  exact le_mul_of_one_le_left (norm_nonneg _) hw

theorem modeSourceNorm_L1_integrable {s : ℕ} {f : ℤ → Space3 → ℂ}
    (hf : ∀ l, AEStronglyMeasurable (f l) volume) (h : modeSourceNorm s 1 f < ∞) :
    (∀ l, Integrable (f l) volume) ∧ Summable (fun l => ∫ k, ‖f l k‖) := by
  have hmass : (∑' l, eLpNorm (f l) 1 volume) < ∞ :=
    (ENNReal.tsum_le_tsum fun l => modeMass_le_weighted s (hf l)).trans_lt h
  refine ⟨fun l => memLp_one_iff_integrable.mp ((ENNReal.le_tsum
    (f := fun l => eLpNorm (f l) 1 volume) l).trans_lt hmass), ?_⟩
  have he (l : ℤ) : (eLpNorm (f l) 1 volume).toReal = ∫ k, ‖f l k‖ := by
    rw [eLpNorm_one_eq_lintegral_enorm (hf l), integral_norm_eq_lintegral_enorm (hf l)]
  simpa only [he] using ENNReal.summable_toReal hmass.ne

theorem evalMode_enorm_le {s : ℕ} {f : ℤ → Space3 → ℂ} (Q t : ℝ) (x : Space3)
    (hf : ∀ l, AEStronglyMeasurable (f l) volume) :
    ‖evalMode Q f t x‖ₑ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * modeSourceNorm s 1 f := by
  unfold evalMode modeSourceNorm
  rw [enorm_mul]
  apply mul_le_mul_right _ _
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun l => ?_)
  apply LE.le.trans _ (modeMass_le_weighted s (hf l))
  rw [auxFourierMode, eLpNorm_one_eq_lintegral_enorm (hf l)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono
  intro k
  have hu (a : ℝ) : ‖cis a‖ₑ = 1 := by
    rw [← ofReal_norm, cis, Complex.norm_exp_I_mul_ofReal, ENNReal.ofReal_one]
  change ‖cis ((l : ℝ) * (t + Q * x 2) + ⟪k, x⟫_ℝ) * f l k‖ₑ ≤ ‖f l k‖ₑ
  rw [enorm_mul, hu, one_mul]

theorem modeSourceNorm_L1_const_mul (s : ℕ) (c : ℂ) (f : ℤ → Space3 → ℂ)
    (hf : ∀ l, AEStronglyMeasurable (f l) volume) :
    modeSourceNorm s 1 (fun l k => c * f l k) = ‖c‖ₑ * modeSourceNorm s 1 f := by
  unfold modeSourceNorm
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  rw [eLpNorm_one_eq_lintegral_enorm (weightedMode_measurable (hf l)),
    eLpNorm_one_eq_lintegral_enorm (weightedMode_measurable (aestronglyMeasurable_const.mul (hf l)))]
  have he (k : Space3) : ‖weightedMode s (fun l k => c * f l k) l k‖ₑ = ‖c‖ₑ * ‖weightedMode s f l k‖ₑ := by
    rw [show weightedMode s (fun l k => c * f l k) l k = c * weightedMode s f l k by
      simp only [weightedMode, mul_left_comm], enorm_mul]
  simp_rw [he]
  exact lintegral_const_mul' _ _ (by simp)

theorem modeSourceNorm_congr_ae {s : ℕ} {p : ℝ≥0∞} {f g : ℤ → Space3 → ℂ}
    (h : ∀ l, f l =ᵐ[volume] g l) : modeSourceNorm s p f = modeSourceNorm s p g :=
  tsum_congr fun l => eLpNorm_congr_ae ((h l).mono fun k hk => by simp only [weightedMode, hk])

theorem modeSourceNorm_add_le (s : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ℤ → Space3 → ℂ) :
    modeSourceNorm s p (f + g) ≤ modeSourceNorm s p f + modeSourceNorm s p g := by
  unfold modeSourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro l
  have he : weightedMode s (f + g) l = weightedMode s f l + weightedMode s g l := by
    funext k
    simp only [weightedMode, Pi.add_apply, mul_add]
  rw [he]
  exact eLpNorm_add_le hp

theorem evalMode_const_mul (Q t : ℝ) (x : Space3) (c : ℂ) (f : ℤ → Space3 → ℂ) :
    evalMode Q (fun l k => c * f l k) t x = c * evalMode Q f t x := by
  unfold evalMode auxFourierMode
  simp_rw [mul_left_comm (cis _) c, integral_const_mul, tsum_mul_left]
  ring

theorem modeSourceNorm_tsum_L1 {ι : Type*} [Countable ι] (s : ℕ) (f : ι → ℤ → Space3 → ℂ)
    (hf : ∀ n l, AEStronglyMeasurable (f n l) volume) :
    modeSourceNorm s 1 (fun l k => ∑' n, f n l k) ≤ ∑' n, modeSourceNorm s 1 (f n) := by
  unfold modeSourceNorm
  rw [ENNReal.tsum_comm (f := fun n l => eLpNorm (weightedMode s (f n) l) 1 volume)]
  apply ENNReal.tsum_le_tsum
  intro l
  have hmeasure (n : ι) := weightedMode_measurable (s := s) (hf n l)
  have htsum : AEStronglyMeasurable (fun k => ∑' n, weightedMode s (f n) l k) volume :=
    (AEMeasurable.tsum fun n => (hmeasure n).aemeasurable).aestronglyMeasurable
  have hWeighted : weightedMode s (fun l k => ∑' n, f n l k) l =
      fun k => ∑' n, weightedMode s (f n) l k := by
    funext k
    simp only [weightedMode, tsum_mul_left]
  rw [hWeighted, eLpNorm_one_eq_lintegral_enorm htsum]
  simp only [eLpNorm_one_eq_lintegral_enorm (hmeasure _)]
  exact (lintegral_mono fun k => enorm_tsum_le_tsum_enorm).trans_eq
    (lintegral_tsum fun n => (hmeasure n).enorm)

theorem modeSourceNorm_tsum_sub_le {ι : Type*} [Countable ι] (s : ℕ) (f g : ι → ℤ → Space3 → ℂ)
    (hf : ∀ n l, AEStronglyMeasurable (f n l) volume) (hg : ∀ n l, AEStronglyMeasurable (g n l) volume)
    (hmf : (∑' n, modeSourceNorm s 1 (f n)) < ∞) (hmg : (∑' n, modeSourceNorm s 1 (g n)) < ∞) :
    modeSourceNorm s 1 ((fun l k => ∑' n, f n l k) - (fun l k => ∑' n, g n l k)) ≤
      ∑' n, modeSourceNorm s 1 (f n - g n) := by
  have h (F : ι → ℤ → Space3 → ℂ) (hF : ∀ n l, AEStronglyMeasurable (F n l) volume)
      (hM : (∑' n, modeSourceNorm s 1 (F n)) < ∞) (l : ℤ) :
      ∀ᵐ k ∂volume, Summable (fun n => ‖F n l k‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
    exact ((ENNReal.tsum_le_tsum fun n => (modeMass_le_weighted s (hF n l)).trans
      (ENNReal.le_tsum (f := fun j => eLpNorm (weightedMode s (F n) j) 1 volume) l)).trans_lt hM).ne
  have hs (l : ℤ) : ((fun l k => ∑' n, f n l k) - (fun l k => ∑' n, g n l k)) l =ᵐ[volume]
      fun k => ∑' n, (f n - g n) l k := by
    filter_upwards [h f hf hmf l, h g hg hmg l] with k hk hk'
    exact (hk.of_norm.tsum_sub hk'.of_norm).symm
  rw [modeSourceNorm_congr_ae hs]
  exact modeSourceNorm_tsum_L1 s (fun n => f n - g n) (fun n l => (hf n l).sub (hg n l))

set_option maxHeartbeats 1200000 in
theorem evalMode_tsum {ι : Type*} [Countable ι] (s : ℕ) (Q t : ℝ) (x : Space3)
    (f : ι → ℤ → Space3 → ℂ) (hf : ∀ n l, AEStronglyMeasurable (f n l) volume)
    (hm : (∑' n, modeSourceNorm s 1 (f n)) < ∞) :
    evalMode Q (fun l k => ∑' n, f n l k) t x = ∑' n, evalMode Q (f n) t x := by
  let mass (n : ι) (l : ℤ) := eLpNorm (f n l) 1 volume
  have hmass : (∑' n, ∑' l, mass n l) < ∞ :=
    (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun l => modeMass_le_weighted s (hf n l)).trans_lt hm
  have hi (n : ι) (l : ℤ) : Integrable (f n l) volume :=
    memLp_one_iff_integrable.mp (((ENNReal.le_tsum (f := mass n) l).trans
      (ENNReal.le_tsum (f := fun n => ∑' l, mass n l) n)).trans_lt hmass)
  have hM (n : ι) (l : ℤ) : (mass n l).toReal = ∫ k, ‖f n l k‖ := by
    dsimp only [mass]
    rw [eLpNorm_one_eq_lintegral_enorm (hf n l), integral_norm_eq_lintegral_enorm (hf n l)]
  have hpair : (∑' p : ι × ℤ, mass p.1 p.2) < ∞ := by rwa [ENNReal.tsum_prod']
  have habs : Summable (fun p : ι × ℤ => ∫ k, ‖f p.1 p.2 k‖) :=
    (ENNReal.summable_toReal hpair.ne).congr fun p => hM p.1 p.2
  let modes (p : ι × ℤ) := auxFourierMode Q (f p.1) t x p.2
  have hnorm (p : ι × ℤ) : ‖modes p‖ ≤ ∫ k, ‖f p.1 p.2 k‖ :=
    fourierMode_norm_le Q t x (f p.1) p.2
  have hSwap : Summable modes :=
    (Summable.of_nonneg_of_le (fun p => norm_nonneg (modes p)) hnorm habs).of_norm
  have hMode (l : ℤ) : auxFourierMode Q (fun l k => ∑' n, f n l k) t x l =
      ∑' n, auxFourierMode Q (f n) t x l := by
    let F (n : ι) (k : Space3) := cis ((l : ℝ) * (t + Q * x 2) + ⟪k, x⟫_ℝ) * f n l k
    have hi' (n : ι) : Integrable (F n) volume :=
      twisted_integrable (hi n l) ((l : ℝ) * (t + Q * x 2)) x
    have hs : Summable (fun n => ∫ k, ‖F n k‖) := by
      simpa only [F, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, Function.comp_def] using
        habs.comp_injective (i := fun n => (n, l)) fun _ _ h => congrArg Prod.fst h
    calc
      _ = ∫ k, ∑' n, F n k := by simp only [auxFourierMode, F, tsum_mul_left]
      _ = _ := (integral_tsum_of_summable_integral_norm hi' hs).symm
  simp only [evalMode, hMode, tsum_mul_left]
  exact congrArg ((auxFourierNormalization : ℂ) * ·) hSwap.tsum_comm

end QG.Scalar.Geometry.AuxiliaryPrice
