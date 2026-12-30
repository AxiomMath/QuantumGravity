import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxConvolution
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Weighted convolution over harmonics and spatial frequencies.
The convolution below omits the fixed spatial Fourier normalization. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

def modePair (f g : ℤ → Space3 → ℂ) (l m : ℤ) : Space3 → ℂ :=
  f m ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g (l-m)

def modeProduct (f g : ℤ → Space3 → ℂ) (l : ℤ) (k : Space3) : ℂ :=
  ∑' m : ℤ, modePair f g l m k

private theorem modePair_measurable {f g : ℤ → Space3 → ℂ}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) (l m : ℤ) :
    Measurable (modePair f g l m) := by
  change Measurable (fun k : Space3 => ∫ x : Space3, f m x * g (l-m) (k-x))
  exact (show Measurable (fun (k x : Space3) => f m x * g (l-m) (k-x)).uncurry by
    fun_prop).stronglyMeasurable.integral_prod_right.measurable

theorem modeProduct_measurable {f g : ℤ → Space3 → ℂ}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) (l : ℤ) :
    Measurable (modeProduct f g l) :=
  Measurable.tsum fun m => modePair_measurable hf hg l m

private theorem weightedMode_measurable' {s : ℕ} {f : ℤ → Space3 → ℂ} {l : ℤ}
    (hf : Measurable (f l)) : Measurable (weightedMode s f l) :=
  (Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.mul hf

private theorem modePair_bound (s : ℕ) (f g : ℤ → Space3 → ℂ) (l m : ℤ) (k : Space3) :
    ‖weightedMode s (fun z => modePair f g z m) l k‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ)^s) *
        ((fun x => ‖weightedMode s f m x‖ₑ) ⋆ₗ (fun x => ‖weightedMode s g (l-m) x‖ₑ)) k := by
  change ‖(auxModeWeight s l k : ℂ) * (∫ x : Space3, f m x * g (l-m) (k-x))‖ₑ ≤ _
  rw [← integral_const_mul]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp only [lconvolution_def, neg_add_eq_sub]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  have hw : auxModeWeight s l k ≤ (2 : ℝ)^s *
      (auxModeWeight s m x * auxModeWeight s (l-m) (k-x)) := by
    simpa only [add_sub_cancel, add_sub_cancel_left] using
      auxModeWeight_add_le s m (l-m) x (k-x)
  change ‖(auxModeWeight s l k : ℂ) * (f m x * g (l-m) (k-x))‖ₑ ≤
    ENNReal.ofReal ((2 : ℝ)^s) *
      (‖weightedMode s f m x‖ₑ * ‖weightedMode s g (l-m) (k-x)‖ₑ)
  rw [← ofReal_norm, ← ofReal_norm (weightedMode s f m x),
    ← ofReal_norm (weightedMode s g (l-m) (k-x)),
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (auxModeWeight_nonneg s l k),
    norm_weightedMode]
  calc
    _ ≤ ((2 : ℝ)^s * (auxModeWeight s m x * auxModeWeight s (l-m) (k-x))) *
        (‖f m x‖ * ‖g (l-m) (k-x)‖) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
private theorem eLpNorm_modePair {s : ℕ} {p q r : ℝ≥0∞} {f g : ℤ → Space3 → ℂ}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hYoung : ∀ {F G : Space3 → ℝ≥0∞}, Measurable F → Measurable G →
      eLpNorm (F ⋆ₗ G) r volume ≤ eLpNorm F p volume * eLpNorm G q volume)
    (l m : ℤ) :
    eLpNorm (weightedMode s (fun z => modePair f g z m) l) r volume ≤
      ENNReal.ofReal ((2 : ℝ)^s) * (eLpNorm (weightedMode s f m) p volume *
        eLpNorm (weightedMode s g (l-m)) q volume) := by
  let K : Space3 → ℝ≥0∞ := (fun x => ‖weightedMode s f m x‖ₑ) ⋆ₗ
    (fun x => ‖weightedMode s g (l-m) x‖ₑ)
  have hf' := (weightedMode_measurable' (s := s) (hf m)).enorm
  have hg' := (weightedMode_measurable' (s := s) (hg (l-m))).enorm
  have hk : ∀ᵐ k ∂volume, ‖weightedMode s (fun z => modePair f g z m) l k‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ)^s) * ‖K k‖ₑ :=
    Eventually.of_forall fun k => by simpa only [enorm_eq_self] using modePair_bound s f g l m k
  have hv : eLpNorm K r volume ≤ eLpNorm (weightedMode s f m) p volume *
      eLpNorm (weightedMode s g (l-m)) q volume := by
    simpa only [K, eLpNorm_enorm _ (weightedMode_measurable (s := s) (hf m).aestronglyMeasurable),
      eLpNorm_enorm _ (weightedMode_measurable (s := s) (hg (l-m)).aestronglyMeasurable)] using hYoung hf' hg'
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r
    (weightedMode_measurable (s := s) (l := l)
      (f := fun z => modePair f g z m) (modePair_measurable hf hg l m).aestronglyMeasurable) hk).trans
    (mul_le_mul_right hv _)

private theorem eLpNorm_tsum_le {h : ℤ → Space3 → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hh : ∀ m, AEStronglyMeasurable (h m) volume) :
    eLpNorm (fun k => ∑' m, h m k) p volume ≤ ∑' m, eLpNorm (h m) p volume := by
  by_cases htop : (∑' m, eLpNorm (h m) p volume) = ∞
  · rw [htop]
    exact le_top
  have hmeas : AEStronglyMeasurable (fun k => ∑' m, h m k) volume :=
    (AEMeasurable.tsum fun m => (hh m).aemeasurable).aestronglyMeasurable
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := Finset ℤ))
    (f := fun a => ∑ m ∈ a, h m) (Eventually.of_forall fun a => ?_)
    (fun a => Finset.aestronglyMeasurable_sum a (fun m _ => hh m)) hmeas ?_
  · exact (eLpNorm_sum_le (s := a) (f := h) hp).trans (ENNReal.sum_le_tsum a)
  · filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp htop] with k hk
    simpa only [HasSum, SummationFilter.unconditional_filter, Finset.sum_apply] using hk.of_norm.hasSum

private theorem tsum_modePairs {c : ℝ≥0∞} (P R : ℤ → ℝ≥0∞) :
    (∑' l : ℤ, ∑' m : ℤ, c * (P m * R (l-m))) = c * ((∑' m, P m) * ∑' l, R l) := by
  have he (m : ℤ) : (∑' l, R (l-m)) = ∑' l, R l :=
    (Equiv.addRight (-m)).tsum_eq R
  calc
    _ = ∑' m, ∑' l, c * (P m * R (l-m)) := ENNReal.tsum_comm
    _ = ∑' m, c * (P m * ∑' l, R l) := by
      apply tsum_congr
      intro m
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, he]
    _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

set_option maxHeartbeats 800000 in
private theorem modeProduct_young {s : ℕ} {p q r : ℝ≥0∞} {f g : ℤ → Space3 → ℂ}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) (hr : 1 ≤ r)
    (hYoung : ∀ {F G : Space3 → ℝ≥0∞}, Measurable F → Measurable G →
      eLpNorm (F ⋆ₗ G) r volume ≤ eLpNorm F p volume * eLpNorm G q volume) :
    modeSourceNorm s r (modeProduct f g) ≤ ENNReal.ofReal ((2 : ℝ)^s) *
      (modeSourceNorm s p f * modeSourceNorm s q g) := by
  unfold modeSourceNorm
  rw [← tsum_modePairs]
  apply ENNReal.tsum_le_tsum
  intro l
  have he : weightedMode s (modeProduct f g) l =
      fun k => ∑' m, weightedMode s (fun z => modePair f g z m) l k := by
    funext k
    simp only [weightedMode, modeProduct, tsum_mul_left]
  rw [he]
  have hm (m : ℤ) : AEStronglyMeasurable (weightedMode s (fun z => modePair f g z m) l) volume :=
    weightedMode_measurable (modePair_measurable hf hg l m).aestronglyMeasurable
  exact (eLpNorm_tsum_le hr hm).trans (ENNReal.tsum_le_tsum (eLpNorm_modePair hf hg hYoung l))

theorem modeProduct_L1 {s : ℕ} {f g : ℤ → Space3 → ℂ}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) :
    modeSourceNorm s 1 (modeProduct f g) ≤ ENNReal.ofReal ((2 : ℝ)^s) *
      (modeSourceNorm s 1 f * modeSourceNorm s 1 g) :=
  modeProduct_young hf hg le_rfl (fun hF hG => (spatialConv_L1 hF hG).le)

theorem modeProduct_L2 {s : ℕ} {f g : ℤ → Space3 → ℂ}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) :
    modeSourceNorm s 2 (modeProduct f g) ≤ ENNReal.ofReal ((2 : ℝ)^s) *
      (modeSourceNorm s 1 f * modeSourceNorm s 2 g) :=
  modeProduct_young hf hg (by norm_num) spatialConv_L2

theorem modeProduct_Linfty {s : ℕ} {f g : ℤ → Space3 → ℂ}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) :
    modeSourceNorm s ∞ (modeProduct f g) ≤ ENNReal.ofReal ((2 : ℝ)^s) *
      (modeSourceNorm s 2 f * modeSourceNorm s 2 g) :=
  modeProduct_young hf hg le_top spatialConv_Linfty

theorem modeProduct_L1_Linfty {s : ℕ} {f g : ℤ → Space3 → ℂ}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) :
    modeSourceNorm s ∞ (modeProduct f g) ≤ ENNReal.ofReal ((2 : ℝ)^s) *
      (modeSourceNorm s 1 f * modeSourceNorm s ∞ g) :=
  modeProduct_young hf hg le_top spatialConv_L1_Linfty

end QG.Scalar.Geometry.AuxiliaryPrice
