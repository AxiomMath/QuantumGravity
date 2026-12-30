import QG.Canonical.HardShift

/-! The lower-clock mask and the physical timelike margins it gives for
both choices of the emitting leg. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem hardShift_mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)

def boostPrice (c : Constants) (v : Window) : ℝ :=
  (v.1 / v.2.1)^4 * (v.1 / c.mass)

def radiusLowerPrice (c : Constants) (v : Window) : ℝ :=
  (v.1 / c.mass)^6 / (v.2.2 / v.1)

def radiusUpperPrice (c : Constants) (v : Window) : ℝ :=
  (v.2.2 / v.1) / (v.1 / c.mass)^4

/-- The canonical window, with the energy cutoff supported below three eighths of B. -/
def hardShiftMask (c : Constants) (B : ℝ) (v : Window) : ℝ :=
  Real.smoothTransition (3 - 8 * v.1 / B) *
  Real.smoothTransition ((16/15) * (1 - boostPrice c v)) *
  Real.smoothTransition (2 * (1 - radiusLowerPrice c v)) *
  Real.smoothTransition (2 * (1 - radiusUpperPrice c v))

private theorem price_contDiff (c : Constants) (n : ℕ) :
    ContDiffOn ℝ n (boostPrice c) positiveWindow ∧
    ContDiffOn ℝ n (radiusLowerPrice c) positiveWindow ∧
    ContDiffOn ℝ n (radiusUpperPrice c) positiveWindow := by
  have he : ContDiffOn ℝ n (fun v : Window => v.1) positiveWindow := contDiff_fst.contDiffOn
  have hm : ContDiffOn ℝ n (fun v : Window => v.2.1) positiveWindow :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hr : ContDiffOn ℝ n (fun v : Window => v.2.2) positiveWindow :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hs := he.div (contDiffOn_const (c := c.mass)) (fun _ _ => (hardShift_mass_pos c).ne')
  have hratio := hr.div he (fun _ hv => hv.1.ne')
  exact ⟨((he.div hm (fun _ hv => hv.2.1.ne')).pow 4).mul hs,
    (hs.pow 6).div hratio (fun _ hv => (div_pos hv.2.2 hv.1).ne'),
    hratio.div (hs.pow 4) (fun _ hv => (pow_pos (div_pos hv.1 (hardShift_mass_pos c)) 4).ne')⟩

theorem hardShiftMask_smooth (c : Constants) (B : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (hardShiftMask c B) positiveWindow := by
  obtain ⟨hboost, hlower, hupper⟩ := price_contDiff c n
  have henergy : ContDiff ℝ n (fun v : Window => 3 - 8 * v.1 / B) := by fun_prop
  have hstep := Real.smoothTransition.contDiff (n := n)
  exact (((hstep.comp henergy).contDiffOn.mul (hstep.comp_contDiffOn
    (contDiffOn_const.mul (contDiffOn_const.sub hboost)))).mul (hstep.comp_contDiffOn
    (contDiffOn_const.mul (contDiffOn_const.sub hlower)))).mul (hstep.comp_contDiffOn
    (contDiffOn_const.mul (contDiffOn_const.sub hupper)))

theorem hardShiftMask_bounds (c : Constants) (B : ℝ) (v : Window) :
    hardShiftMask c B v ∈ Icc (0 : ℝ) 1 := by
  have h (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hm {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      a * b ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩
  exact hm (hm (hm (h _) (h _)) (h _)) (h _)

private theorem rpow_boost_boundary {s : ℝ} (hs : 0 < s) :
    (s ^ (-1 / 4 : ℝ)) ^ (4 : ℕ) * s = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ hs.ne']

theorem hardShiftMask_closedBounds (c : Constants) {B : ℝ} (hB : 0 < B)
    {v : Window} (hv : v ∈ positiveWindow) (ht : v ∈ tsupport (hardShiftMask c B)) :
    v.1 ≤ 3 * B / 8 ∧ boostPrice c v ≤ 1 ∧
      radiusLowerPrice c v ≤ 1 ∧ radiusUpperPrice c v ≤ 1 := by
  let C : Set Window := {v | v.1 ≤ 3 * B / 8 ∧ boostPrice c v ≤ 1 ∧
      radiusLowerPrice c v ≤ 1 ∧ radiusUpperPrice c v ≤ 1}
  obtain ⟨hboost, hlower, hupper⟩ := price_contDiff c 0
  have hclosed : IsClosed ((↑) ⁻¹' C : Set positiveWindow) := by
    exact (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const).inter
      ((isClosed_le hboost.continuousOn.domRestrict continuous_const).inter
        ((isClosed_le hlower.continuousOn.domRestrict continuous_const).inter
          (isClosed_le hupper.continuousOn.domRestrict continuous_const)))
  have hopen : IsOpen positiveWindow :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)))
  have hs : ∀ w ∈ Function.support (hardShiftMask c B), w ∈ C := by
    intro w hw
    have hne : hardShiftMask c B w ≠ 0 := hw
    unfold hardShiftMask at hne
    rcases mul_ne_zero_iff.mp hne with ⟨hleft, hupper⟩
    rcases mul_ne_zero_iff.mp hleft with ⟨hleft, hlower⟩
    rcases mul_ne_zero_iff.mp hleft with ⟨he, hboost⟩
    have hpos {t : ℝ} (h : Real.smoothTransition t ≠ 0) : 0 < t :=
      lt_of_not_ge (fun ht => h (Real.smoothTransition.zero_of_nonpos ht))
    change w.1 ≤ 3 * B / 8 ∧ boostPrice c w ≤ 1 ∧
      radiusLowerPrice c w ≤ 1 ∧ radiusUpperPrice c w ≤ 1
    have he' := (div_lt_iff₀ hB).mp (show 8 * w.1 / B < 3 by linarith [hpos he])
    exact ⟨by linarith, by linarith [hpos hboost], by linarith [hpos hlower],
      by linarith [hpos hupper]⟩
  have hv' : (⟨v, hv⟩ : positiveWindow) ∈
      closure ((↑) ⁻¹' Function.support (hardShiftMask c B) : Set positiveWindow) := by
    rw [closure_subtype]
    apply closure_mono _ (hopen.inter_closure ⟨hv, ht⟩)
    rintro w ⟨hw, hws⟩
    exact ⟨⟨w, hw⟩, hws, rfl⟩
  exact closure_minimal (show ((↑) ⁻¹' Function.support (hardShiftMask c B) : Set positiveWindow) ⊆
    (↑) ⁻¹' C from fun w hw => hs w hw) hclosed hv'

theorem hardShiftMask_support (c : Constants) {B : ℝ} (hB : 0 < B) :
    tsupport (hardShiftMask c B) ∩ positiveWindow ⊆ outer c B := by
  rintro v ⟨ht, hv⟩
  obtain ⟨he, hb, hl, hu⟩ := hardShiftMask_closedBounds c hB hv ht
  have hs := div_pos hv.1 (hardShift_mass_pos c)
  have hr := div_pos hv.2.2 hv.1
  refine ⟨by linarith, ?_, (div_le_iff₀ hr).mp hl |>.trans_eq (one_mul _),
    (div_le_iff₀ (pow_pos hs 4)).mp hu |>.trans_eq (one_mul _)⟩
  apply (pow_le_pow_iff_left₀ (div_nonneg hv.1.le hv.2.1.le)
    (Real.rpow_nonneg hs.le _) (by decide : (4 : ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_right _ hs
  rw [rpow_boost_boundary hs]
  exact hb

theorem hardShiftMask_interior (c : Constants) {B : ℝ} (hB : 0 < B) :
    ∀ v ∈ positiveWindow ∩ innerWindow c B, hardShiftMask c B v = 1 := by
  rintro v ⟨hv, he, hb, hl, hu⟩
  have hs := div_pos hv.1 (hardShift_mass_pos c)
  have hr := div_pos hv.2.2 hv.1
  have hb' : boostPrice c v ≤ 1/16 := by
    have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg hv.1.le hv.2.1.le) hb 4) hs.le
    refine hp.trans_eq ?_
    change (((v.1 / c.mass) ^ (-1 / 4 : ℝ)) / 2)^4 * (v.1 / c.mass) = 1/16
    rw [show ∀ x s : ℝ, (x / 2)^4 * s = (x^4 * s) / 16 by intros; ring,
      rpow_boost_boundary hs]
  have hl' : radiusLowerPrice c v ≤ 1/2 := by
    apply (div_le_iff₀ hr).mpr
    linarith
  have hu' : radiusUpperPrice c v ≤ 1/2 := by
    apply (div_le_iff₀ (pow_pos hs 4)).mpr
    linarith
  unfold hardShiftMask
  rw [Real.smoothTransition.one_of_one_le (by
        have h := (div_le_iff₀ hB).mpr (show 8 * v.1 ≤ 2 * B by linarith)
        linarith : 1 ≤ 3 - 8 * v.1 / B),
    Real.smoothTransition.one_of_one_le (by linarith [hb'] : 1 ≤ (16/15) * (1 - boostPrice c v)),
    Real.smoothTransition.one_of_one_le (by linarith [hl'] : 1 ≤ 2 * (1 - radiusLowerPrice c v)),
    Real.smoothTransition.one_of_one_le (by linarith [hu'] : 1 ≤ 2 * (1 - radiusUpperPrice c v))]
  norm_num

end QG.Scalar.Scattering
