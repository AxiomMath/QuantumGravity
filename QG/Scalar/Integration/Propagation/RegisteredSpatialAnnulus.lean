import QG.ScalarModel.Observables
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The translation cost of a bounded annular amplitude with an interior Lipschitz bound. -/

noncomputable section

open Filter MeasureTheory Metric Set

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel

set_option autoImplicit false

private def annulusLayer (r δ : ℝ) : Set Space3 :=
  closedBall 0 (r + δ) \ ball 0 (max 0 (r - δ))

private theorem annulusLayer_measure {r δ R : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hR : r + δ ≤ R) :
    (volume : Measure Space3).real (annulusLayer r δ) ≤
      6 * R^2 * δ * (Real.pi * 4 / 3) := by
  let u := r + δ
  let l := max 0 (r - δ)
  have hu : 0 ≤ u := add_nonneg hr hδ
  have hl : 0 ≤ l := le_max_left _ _
  have hlu : l ≤ u := max_le hu (by dsimp only [u]; linarith)
  have hsub : ball (0 : Space3) l ⊆ closedBall 0 u :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hlu)
  have hπ : 0 ≤ Real.pi * 4 / 3 := by positivity
  change (volume : Measure Space3).real (closedBall 0 u \ ball 0 l) ≤ _
  rw [measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne,
    measureReal_def, measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hl,
    ENNReal.toReal_ofReal hπ, ← sub_mul]
  have hwidth : u - l ≤ 2 * δ := by
    have h := le_max_right 0 (r - δ)
    dsimp only [u, l]
    linarith
  have hSize : u^2 + u*l + l^2 ≤ 3 * R^2 := by
    calc
      _ ≤ R^2 + R*R + R^2 := by
        exact add_le_add
          (add_le_add (pow_le_pow_left₀ hu hR 2) (mul_le_mul hR (hlu.trans hR) hl (hu.trans hR)))
          (pow_le_pow_left₀ hl (hlu.trans hR) 2)
      _ = _ := by ring
  apply mul_le_mul_of_nonneg_right _ hπ
  calc
    u^3 - l^3 = (u-l)*(u^2 + u*l + l^2) := by ring
    _ ≤ (2*δ)*(3*R^2) := mul_le_mul hwidth hSize (by positivity) (by positivity)
    _ = _ := by ring

private theorem annulus_crossing {a b δ x y : ℝ} (hx : x ∈ Ioc a b)
    (hy : y ∉ Ioc a b) (hxy : x ≤ y + δ) (hyx : y ≤ x + δ) :
    (x ∈ Icc (a-δ) (a+δ) ∧ y ∈ Icc (a-δ) (a+δ)) ∨
      (x ∈ Icc (b-δ) (b+δ) ∧ y ∈ Icc (b-δ) (b+δ)) := by
  obtain ⟨hax, hxb⟩ := hx
  by_cases hay : y ≤ a
  · left
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · right
    have hyb : b < y := lt_of_not_ge fun h => hy ⟨lt_of_not_ge hay, h⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The squared `L²` translation cost is uniform over the two annulus radii
and all admissible amplitudes at scale `t`. -/
theorem spatial_annulus_shift {H : ℝ} (hH : 0 < H) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ (1 : ℝ), ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ H*t →
      ∀ f : Space3 → ℂ, MemLp f 2 volume →
        (∀ᵐ k ∂volume, (‖k‖ ∈ Ioc a b → ‖f k‖ ≤ H*t) ∧
          (‖k‖ ∉ Ioc a b → f k = 0)) →
        (∀ v : Space3, ∀ᵐ k ∂volume, ‖k‖ ∈ Ioc a b → ‖k+v‖ ∈ Ioc a b →
          ‖f (k+v) - f k‖ ≤ H*t^2*‖v‖) →
        ∀ v : Space3, ‖v‖ ≤ H/t^25 →
          (∫ k, ‖f (k+v) - f k‖^2) ≤ C/t^21 := by
  let γ := Real.pi * 4 / 3
  let C := γ * (H^7 + 48*H^5)
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro t ht a b ha hab hb f hf hSupport hLip v hv
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hb₀ : 0 ≤ b := ha.trans hab
  let δ := H/t^25
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδH : δ ≤ H := div_le_self hH.le (one_le_pow₀ ht)
  have hδt : δ ≤ H*t := hδH.trans (le_mul_of_one_le_right hH.le ht)
  have hbδ : b + δ ≤ 2*H*t := by linarith only [hb, hδt]
  let S := closedBall (0 : Space3) b
  let A := annulusLayer a δ
  let B := annulusLayer b δ
  let inside := S.indicator (fun _ => (H*t^2*δ)^2)
  let lower := A.indicator (fun _ => (H*t)^2)
  let upper := B.indicator (fun _ => (H*t)^2)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hA : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
  have hB : MeasurableSet B := measurableSet_closedBall.diff measurableSet_ball
  have hfIn {s : Set Space3} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) (c : ℝ) :
      Integrable (s.indicator (fun _ => c)) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hfin)
  have hi : Integrable inside := hfIn hS measure_closedBall_lt_top.ne _
  have hl : Integrable lower := hfIn hA
    ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne _
  have hu : Integrable upper := hfIn hB
    ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne _
  have hTranslate : MeasurePreserving (fun k : Space3 => k+v) volume volume :=
    measurePreserving_add_right volume v
  have hNormInt : Integrable (fun k => ‖f (k+v) - f k‖^2) :=
    ((hf.comp_measurePreserving hTranslate).sub hf).integrable_norm_pow (by decide)
  have hLayer {r : ℝ} {k : Space3} (hk : ‖k‖ ∈ Icc (r-δ) (r+δ)) :
      k ∈ annulusLayer r δ := by
    refine ⟨mem_closedBall_zero_iff.mpr hk.2, ?_⟩
    rw [mem_ball, dist_zero_right, not_lt]
    exact max_le (norm_nonneg _) hk.1
  have hNonneg (k : Space3) : 0 ≤ inside k ∧ 0 ≤ lower k ∧ 0 ≤ upper k := by
    exact ⟨indicator_nonneg (fun _ _ => sq_nonneg _) _,
      indicator_nonneg (fun _ _ => sq_nonneg _) _, indicator_nonneg (fun _ _ => sq_nonneg _) _⟩
  have hBoundary {k : Space3} (hk : k ∈ A ∨ k ∈ B) :
      (H*t)^2 ≤ inside k + lower k + upper k := by
    obtain ⟨hi₀, hl₀, hu₀⟩ := hNonneg k
    rcases hk with h | h
    · rw [show lower k = (H*t)^2 from indicator_of_mem h _]
      linarith
    · rw [show upper k = (H*t)^2 from indicator_of_mem h _]
      linarith
  have hDom : ∀ᵐ k ∂volume, ‖f (k+v) - f k‖^2 ≤ inside k + lower k + upper k := by
    filter_upwards [hSupport, hTranslate.quasiMeasurePreserving.ae hSupport, hLip v] with k hk hkv hL
    have hForward : ‖k+v‖ ≤ ‖k‖ + δ :=
      (norm_add_le k v).trans (add_le_add le_rfl hv)
    have hBackward : ‖k‖ ≤ ‖k+v‖ + δ := by
      calc
        ‖k‖ = ‖k+v-v‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖k+v‖ + ‖v‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add le_rfl hv
    obtain ⟨hi₀, hl₀, hu₀⟩ := hNonneg k
    by_cases hIn : ‖k‖ ∈ Ioc a b
    · by_cases hIn' : ‖k+v‖ ∈ Ioc a b
      · have hBall : k ∈ S := mem_closedBall_zero_iff.mpr hIn.2
        have hs : ‖f (k+v) - f k‖ ≤ H*t^2*δ :=
          (hL hIn hIn').trans (mul_le_mul_of_nonneg_left hv (by positivity))
        calc
          _ ≤ (H*t^2*δ)^2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
          _ ≤ _ := by
            rw [show inside k = (H*t^2*δ)^2 from indicator_of_mem hBall _]
            linarith
      · have hEdge := annulus_crossing hIn hIn' hBackward hForward
        have hbound : ‖f (k+v) - f k‖ ≤ H*t := by
          rw [hkv.2 hIn', zero_sub, norm_neg]
          exact hk.1 hIn
        exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans
          (hBoundary (hEdge.imp (fun h => hLayer h.1) (fun h => hLayer h.1)))
    · by_cases hIn' : ‖k+v‖ ∈ Ioc a b
      · have hEdge := annulus_crossing hIn' hIn hForward hBackward
        have hbound : ‖f (k+v) - f k‖ ≤ H*t := by
          rw [hk.2 hIn, sub_zero]
          exact hkv.1 hIn'
        exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans
          (hBoundary (hEdge.imp (fun h => hLayer h.2) (fun h => hLayer h.2)))
      · rw [hk.2 hIn, hkv.2 hIn', sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact add_nonneg (add_nonneg hi₀ hl₀) hu₀
  have hVolS : volume.real S ≤ (H*t)^3 * γ := by
    change (volume : Measure Space3).real (closedBall 0 b) ≤ _
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hb₀, ENNReal.toReal_ofReal hγ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb₀ hb 3) hγ
  have hVolA := annulusLayer_measure ha hδ ((add_le_add hab le_rfl).trans hbδ)
  have hVolB := annulusLayer_measure hb₀ hδ hbδ
  have hPower : t^21 ≤ t^43 := pow_le_pow_right₀ ht (by decide)
  have hInsideBound : γ*H^7/t^43 ≤ γ*H^7/t^21 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos ht₀ _) hPower
  calc
    _ ≤ ∫ k, inside k + lower k + upper k := integral_mono_ae hNormInt ((hi.add hl).add hu) hDom
    _ = volume.real S * (H*t^2*δ)^2 + volume.real A * (H*t)^2 + volume.real B * (H*t)^2 := by
      change (∫ k, (inside + lower) k + upper k) = _
      rw [integral_add (hi.add hl) hu]
      simp only [Pi.add_apply]
      rw [integral_add hi hl]
      simp only [inside, lower, upper, integral_indicator_const _ hS, integral_indicator_const _ hA,
        integral_indicator_const _ hB, smul_eq_mul]
    _ ≤ (H*t)^3 * γ * (H*t^2*δ)^2 +
        (6*(2*H*t)^2*δ*γ)*(H*t)^2 + (6*(2*H*t)^2*δ*γ)*(H*t)^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hVolS (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hVolA (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right hVolB (sq_nonneg _))
    _ = γ*H^7/t^43 + 48*γ*H^5/t^21 := by
      dsimp only [δ]
      field_simp
      ring
    _ ≤ C/t^21 := by
      have hSum : γ*H^7/t^43 + 48*γ*H^5/t^21 ≤ γ*H^7/t^21 + 48*γ*H^5/t^21 :=
        add_le_add hInsideBound le_rfl
      refine hSum.trans_eq ?_
      dsimp only [C]
      ring

end QG.Scalar.Integration.RegisteredQuiet
