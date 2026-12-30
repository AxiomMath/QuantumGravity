import QG.Boson.White
import QG.Boson.WeightedPair.Radial

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Boson.Removal
open ScalarModel

abbrev MomentumPair := Space3 × Space3

def reflectLeg (r : Bool) : Space3 ≃ᵐ Space3 :=
  if r then
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg
      measurable_toFun := measurable_neg
      measurable_invFun := measurable_neg }
  else MeasurableEquiv.refl _

theorem reflectLeg_preserving (r : Bool) :
    MeasurePreserving (reflectLeg r) (volume : Measure Space3) volume := by
  cases r
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_neg _

@[simp] theorem reflectLeg_involutive (r : Bool) (k : Space3) :
    reflectLeg r (reflectLeg r k) = k := by
  cases r <;> simp [reflectLeg]

@[simp] theorem norm_reflectLeg (r : Bool) (k : Space3) : ‖reflectLeg r k‖ = ‖k‖ := by
  cases r <;> simp [reflectLeg]

@[simp] theorem removalWeight_reflectLeg (r : Bool) (k : Space3) :
    removalWeight (reflectLeg r k) = removalWeight k := by
  simp [removalWeight]

def reflectPair (r s : Bool) : MomentumPair ≃ᵐ MomentumPair :=
  (reflectLeg r).prodCongr (reflectLeg s)

@[simp] theorem reflectPair_apply (r s : Bool) (p : MomentumPair) :
    reflectPair r s p = (reflectLeg r p.1, reflectLeg s p.2) := rfl

theorem reflectPair_preserving (r s : Bool) :
    MeasurePreserving (reflectPair r s) (volume : Measure MomentumPair) volume :=
  (reflectLeg_preserving r).prod (reflectLeg_preserving s)

def weightedPlane (L : MomentumPair → ℂ) (p : MomentumPair) : ℂ :=
  L p * (removalWeight p.1 : ℂ) * (removalWeight p.2 : ℂ)

def costPlane (m : ℕ) (L : MomentumPair → ℂ) (p : MomentumPair) : ℂ :=
  L p * (((1 + ‖p.1‖)^m * removalWeight p.1 : ℝ) : ℂ) *
    (((1 + ‖p.2‖)^m * removalWeight p.2 : ℝ) : ℂ)

def realPlane (L : MomentumPair → ℂ) (p : MomentumPair) : ℂ :=
  (L p + conj (L (reflectPair true true p))) / 2

private theorem realPlane_memLp {L : MomentumPair → ℂ}
    (hL : MemLp L 2 volume) : MemLp (realPlane L) 2 volume := by
  refine ((hL.add ((hL.comp_measurePreserving (reflectPair_preserving true true)).star)).const_mul
    ((2 : ℂ)⁻¹)).ae_eq (ae_of_all _ fun p => ?_)
  change (2 : ℂ)⁻¹ * (L p + conj (L (reflectPair true true p))) = _
  rw [realPlane, div_eq_mul_inv, mul_comm]

private theorem realPlane_square_le {L : MomentumPair → ℂ} (hL : MemLp L 2 volume) :
    (∫ p, ‖realPlane L p‖ ^ 2) ≤ ∫ p, ‖L p‖ ^ 2 := by
  let q := reflectPair true true
  have hq := (reflectPair_preserving true true).integral_comp' (fun p => ‖L p‖ ^ 2)
  have h₁ : Integrable (fun p => ‖L p‖ ^ 2) volume := hL.integrable_norm_pow (by decide)
  have h₂ : Integrable (fun p => ‖L (q p)‖ ^ 2) volume :=
    (hL.comp_measurePreserving (reflectPair_preserving true true)).integrable_norm_pow (by decide)
  calc
    _ ≤ ∫ p, (‖L p‖ ^ 2 + ‖L (q p)‖ ^ 2) / 2 := by
      apply integral_mono (realPlane_memLp hL |>.integrable_norm_pow (by decide))
        ((h₁.add h₂).div_const 2)
      intro p
      have h : ‖realPlane L p‖ ≤ (‖L p‖ + ‖L (q p)‖) / 2 := by
        simpa [realPlane, q, Complex.norm_div] using
          (div_le_div_of_nonneg_right (norm_add_le (L p) (conj (L (q p))))
            (by norm_num : (0 : ℝ) ≤ 2))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      change ‖realPlane L p‖ ^ 2 ≤ (‖L p‖ ^ 2 + ‖L (q p)‖ ^ 2) / 2
      nlinarith [sq_nonneg (‖L p‖ - ‖L (q p)‖)]
    _ = _ := by
      rw [integral_div, integral_add h₁ h₂, hq]
      ring

private theorem weighted_realPlane (L : MomentumPair → ℂ) :
    weightedPlane (realPlane L) = realPlane (weightedPlane L) := by
  funext p
  simp only [weightedPlane, realPlane, map_mul, Complex.conj_ofReal, reflectPair_apply,
    removalWeight_reflectLeg]
  ring

private theorem realPlane_support {L : MomentumPair → ℂ}
    (hL : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → L p = 0)
    (p : MomentumPair) (hp : 2 < ‖p.1‖ ∨ 2 < ‖p.2‖) : realPlane L p = 0 := by
  have hq : 2 < ‖(reflectPair true true p).1‖ ∨ 2 < ‖(reflectPair true true p).2‖ := by
    simpa only [reflectPair_apply, norm_reflectLeg] using hp
  rw [realPlane, hL p hp, hL _ hq]
  simp

private theorem costPlane_norm_le (m : ℕ) {L : MomentumPair → ℂ}
    (hL : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → L p = 0) (p : MomentumPair) :
    ‖costPlane m L p‖ ≤ (3 : ℝ) ^ (2 * m) * ‖weightedPlane L p‖ := by
  by_cases hp : 2 < ‖p.1‖ ∨ 2 < ‖p.2‖
  · simp [costPlane, weightedPlane, hL p hp]
  · push Not at hp
    have h₁ : (1 + ‖p.1‖)^m ≤ (3 : ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith [hp.1]) _
    have h₂ : (1 + ‖p.2‖)^m ≤ (3 : ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith [hp.2]) _
    have he : ‖costPlane m L p‖ = ((1 + ‖p.1‖)^m * (1 + ‖p.2‖)^m) * ‖weightedPlane L p‖ := by
      simp only [costPlane, weightedPlane, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ (1 + ‖p.1‖)^m from by positivity),
        abs_of_nonneg (show 0 ≤ (1 + ‖p.2‖)^m from by positivity),
        abs_of_nonneg (removalWeight_nonneg _)]
      ring
    rw [he, two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (norm_nonneg _)

theorem realPlane_bounds (m : ℕ) {L : MomentumPair → ℂ} (hL : MemLp L 2 volume)
    (hw : MemLp (weightedPlane L) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → L p = 0) :
    MemLp (realPlane L) 2 volume ∧ MemLp (costPlane m (realPlane L)) 2 volume ∧
      (∫ p, ‖costPlane m (realPlane L) p‖ ^ 2) ≤ (3 ^ (2 * m) : ℝ)^2 *
        ∫ p, ‖weightedPlane L p‖ ^ 2 := by
  have hr := realPlane_memLp hL
  have hw' : MemLp (weightedPlane (realPlane L)) 2 volume := by
    rw [weighted_realPlane]
    exact realPlane_memLp hw
  have hc : MemLp (costPlane m (realPlane L)) 2 volume := by
    apply ((hw'.norm).const_mul ((3 : ℝ) ^ (2 * m))).mono'
    · unfold costPlane
      refine (hr.aestronglyMeasurable.mul ?_).mul ?_
      · exact ((measurable_const.add measurable_fst.norm).pow_const m |>.mul
          (measurable_removalWeight.comp measurable_fst) |>.complex_ofReal).aestronglyMeasurable
      · exact ((measurable_const.add measurable_snd.norm).pow_const m |>.mul
          (measurable_removalWeight.comp measurable_snd) |>.complex_ofReal).aestronglyMeasurable
    · exact ae_of_all _ (costPlane_norm_le m (realPlane_support hs))
  refine ⟨hr, hc, ?_⟩
  calc
    _ ≤ ∫ p, (3 ^ (2 * m) : ℝ)^2 * ‖weightedPlane (realPlane L) p‖ ^ 2 := by
      apply integral_mono (hc.integrable_norm_pow (by decide))
        ((hw'.integrable_norm_pow (by decide)).const_mul _)
      intro p
      change ‖costPlane m (realPlane L) p‖ ^ 2 ≤
        (3 ^ (2 * m) : ℝ)^2 * ‖weightedPlane (realPlane L) p‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (costPlane_norm_le m (realPlane_support hs) p) _
    _ ≤ _ := by
      rw [integral_const_mul, weighted_realPlane]
      exact mul_le_mul_of_nonneg_left (realPlane_square_le hw) (by positivity)

private theorem reflection_frame (u : realFrameSpace) (a : Component) :
    ∀ᵐ k ∂volume, conj (frameRep u (-k) a) = frameRep u k a :=
  (frameRep_real u).2.mono fun _ h => congrFun h a

theorem realPlane_eval {L : MomentumPair → ℂ} (hL : MemLp L 2 volume)
    (u v : realFrameSpace) (a b : Component) :
    (∫ p, realPlane L p * frameRep u p.1 a * frameRep v p.2 b) =
      (((∫ p, L p * frameRep u p.1 a * frameRep v p.2 b).re : ℝ) : ℂ) := by
  let P (p : MomentumPair) := frameRep u p.1 a * frameRep v p.2 b
  have hu := (frameRep_real u).1.1 a
  have hv := (frameRep_real v).1.1 b
  have hP : MemLp P 2 volume := by
    have hmeas : AEStronglyMeasurable P volume :=
      hu.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    rw [Measure.volume_eq_prod]
    simpa only [P, Complex.norm_mul, mul_pow] using
      (hu.integrable_norm_pow (by decide)).mul_prod (hv.integrable_norm_pow (by decide))
  let Q (p : MomentumPair) := L p * P p
  let R (p : MomentumPair) := conj (L (reflectPair true true p)) * P p
  have hQ : Integrable Q volume := hL.integrable_mul hP
  have hR : Integrable R volume :=
    ((hL.comp_measurePreserving (reflectPair_preserving true true)).star).integrable_mul hP
  have hrefl : ∀ᵐ p ∂(volume : Measure MomentumPair),
      conj (P (reflectPair true true p)) = P p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (reflection_frame u a),
      Measure.quasiMeasurePreserving_snd.ae (reflection_frame v b)] with p hp hq
    change conj (frameRep u (-p.1) a * frameRep v (-p.2) b) = _
    rw [map_mul, hp, hq]
  have hri : (∫ p, R p) = conj (∫ p, Q p) := by
    rw [← integral_conj]
    calc
      _ = ∫ p, conj (Q (reflectPair true true p)) := by
        apply integral_congr_ae
        filter_upwards [hrefl] with p hp
        simp only [R, Q, map_mul, hp]
      _ = _ := (reflectPair_preserving true true).integral_comp' (fun p => conj (Q p))
  have he (p : MomentumPair) :
      realPlane L p * frameRep u p.1 a * frameRep v p.2 b = (Q p + R p) / 2 := by
    simp only [Q, R, P, realPlane]
    ring
  have hq (p : MomentumPair) : L p * frameRep u p.1 a * frameRep v p.2 b = Q p := mul_assoc _ _ _
  simp_rw [he, hq]
  rw [integral_div, integral_add hQ hR, hri]
  apply Complex.ext <;> simp

def legPhase (r : Bool) (a : Component) : ℂ :=
  if a = sc then if r then -Complex.I else Complex.I else 1

@[simp] theorem norm_legPhase (r : Bool) (a : Component) : ‖legPhase r a‖ = 1 := by
  by_cases ha : a = sc <;> cases r <;> simp [legPhase, ha]

theorem legPhase_config (r : Bool) (u : realFrameSpace) (a : Component) :
    ∀ᵐ k ∂volume, legPhase r a *
      (if r then conj (configuration u (reflectLeg r k) a) else configuration u (reflectLeg r k) a) =
        frameRep u k a := by
  cases r
  · apply ae_of_all
    intro k
    by_cases ha : a = sc <;>
      simp [legPhase, ha, configuration, undoScalar, reflectLeg, ← mul_assoc]
  · filter_upwards [reflection_frame u a] with k hk
    by_cases ha : a = sc
    · subst a
      simp [legPhase, configuration, undoScalar, reflectLeg, map_mul, Complex.conj_I, hk,
        ← mul_assoc]
    · simp [legPhase, ha, configuration, undoScalar, reflectLeg, hk]

end QG.Boson.Removal
