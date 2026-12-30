import QG.Scalar.Scattering.SoftLimits.Packets.SoftSamplePrice
import QG.Scalar.Scattering.Shifts.HardShiftIncomingDerivative

/-! A uniform half-period bound for the exact hard-shift sample. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cis_add hardShift_cis_norm hardShiftSamplePhaseFinite
  from QG.Scalar.Scattering.Shifts.HardShiftFreeSample
open private hardShiftJitter_smooth from QG.Scalar.Scattering.Shifts.HardShiftIncomingDerivative
open private hardShiftRowMeasure_eq_withDensity from QG.Scalar.Scattering.Shifts.HardShiftSampleBound

private theorem lateJitter_window {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hj : ∀ b b', |jitter b - jitter b'| ≤ K * |b-b'|)
    (f g : ℝ → ℂ) (hg : ∀ b, g b =
      if |b| < 1/2 then (jitter b : ℂ) * f b else 0)
    (hf : ∀ b b', |b| < 1/2 → |b'| < 1/2 →
      ‖f b‖ ≤ D ∧ ‖f b - f b'‖ ≤ D * |b-b'|) :
    ∀ b b', ‖g b - g b'‖ ≤ (K + hardShiftJitterBound) * D * |b-b'| := by
  have hM : 0 ≤ hardShiftJitterBound := hardShiftJitterBound_nonneg
  have hcast (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = |x-y| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hcross (x y : ℝ) (hx : |x| < 1/2) (hy : ¬ |y| < 1/2) :
      ‖g x - g y‖ ≤ (K + hardShiftJitterBound) * D * |x-y| := by
    rw [hg x, hg y, ite_eq_left hx, ite_eq_right hy, sub_zero, norm_mul,
      ← sub_zero ((jitter x : ℝ) : ℂ), ← Complex.ofReal_zero,
      ← hardShift_jitter_eq_zero (le_of_not_gt hy), hcast]
    calc
      _ ≤ (K * |x-y|) * D :=
        mul_le_mul (hj x y) (hf x x hx hx).1 (norm_nonneg _) (mul_nonneg hK (abs_nonneg _))
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hM hD) (abs_nonneg (x-y))]
  intro b b'
  by_cases hb : |b| < 1/2
  · by_cases hb' : |b'| < 1/2
    · rw [hg b, hg b', ite_eq_left hb, ite_eq_left hb']
      have he :
          (jitter b : ℂ) * f b - (jitter b' : ℂ) * f b' =
          ((jitter b : ℂ) - (jitter b' : ℂ)) * f b +
            (jitter b' : ℂ) * (f b - f b') := by ring
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hcast, Complex.norm_real,
        Real.norm_of_nonneg (hardShift_jitter_nonneg _)]
      refine (add_le_add
        (mul_le_mul (hj b b') (hf b b' hb hb').1 (norm_nonneg _)
          (mul_nonneg hK (abs_nonneg _)))
        (mul_le_mul (hardShift_jitter_le _) (hf b b' hb hb').2 (norm_nonneg _) hM)).trans_eq ?_
      ring
    · exact hcross b b' hb hb'
  · by_cases hb' : |b'| < 1/2
    · rw [norm_sub_rev, abs_sub_comm]
      exact hcross b' b hb' hb
    · rw [hg b, hg b', ite_eq_right hb, ite_eq_right hb', sub_self, norm_zero]
      positivity

private theorem lateJitter_half_period (g : ℝ → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hzero : ∀ b, 1/2 ≤ |b| → g b = 0)
    (hLip : ∀ b b', ‖g b - g b'‖ ≤ L * |b-b'|) (A ω : ℝ) :
    ‖∫ b : ℝ, cis (A + ω*b) * g b‖ * |ω| ≤ Real.pi * L := by
  by_cases hω : ω = 0
  · simp [hω, mul_nonneg Real.pi_pos.le hL]
  let d := Real.pi / ω
  have hd : ω * d = Real.pi := mul_div_cancel₀ _ hω
  let F : ℝ → ℂ := fun b => cis (A + ω*b) * g b
  let H : ℝ → ℂ := fun b => cis (A + ω*b) * (g b - g (b+d))
  let I : Set ℝ := Icc (-1/2) (1/2)
  let I' : Set ℝ := Icc (-1/2-d) (1/2-d)
  have hsupport (b : ℝ) (hb : b ∉ I) : g b = 0 := by
    apply hzero
    exact le_of_not_gt (fun ha => hb ⟨by linarith [(abs_lt.mp ha).1], (abs_lt.mp ha).2.le⟩)
  have hfC : Continuous F := by
    have hc : Continuous (fun b : ℝ => cis (A+ω*b)) := by unfold cis; fun_prop
    have hLc : LipschitzWith L.toNNReal g := by
      refine lipschitzWith_iff_norm_sub_le.mpr fun b b' => ?_
      simpa only [Real.coe_toNNReal _ hL, Real.norm_eq_abs] using hLip b b'
    exact hc.mul hLc.continuous
  have hfI : Integrable F := hfC.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun b hb => by
      change b ∉ I at hb
      simp [F, hsupport b hb])
  have hπ : cis Real.pi = -1 := by
    rw [cis, mul_comm, Complex.exp_pi_mul_I]
  have hphase (b : ℝ) : cis (A + ω*(b+d)) = -cis (A + ω*b) := by
    rw [show A + ω*(b+d) = (A+ω*b) + Real.pi by rw [mul_add, ← add_assoc, hd],
      hardShift_cis_add, hπ, mul_neg_one]
  have hH : H = fun b => F b + F (b+d) := by
    funext b
    dsimp only [H,F]
    rw [hphase]
    ring
  have hJ : (∫ b, H b) = (∫ b, F b) + ∫ b, F b := by
    rw [hH, integral_add hfI (hfI.comp_add_right d), integral_add_right_eq_self]
  have hmeasureI : volume.real I = 1 := by
    rw [Real.volume_real_Icc]
    norm_num
  have hmeasureI' : volume.real I' = 1 := by
    rw [Real.volume_real_Icc, show (1/2-d) - (-1/2-d) = (1:ℝ) by ring]
    norm_num
  have hmeasure : volume.real (I ∪ I') ≤ 2 := by
    simpa only [hmeasureI,hmeasureI', one_add_one_eq_two] using (measureReal_union_le (μ := volume) I I')
  have hfinite : volume (I ∪ I') < ∞ :=
    (measure_union_le I I').trans_lt (ENNReal.add_lt_top.mpr
      ⟨isCompact_Icc.measure_lt_top, isCompact_Icc.measure_lt_top⟩)
  have hset : (∫ b in I ∪ I', H b) = ∫ b, H b := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro b hb
    have hb' : b+d ∉ I := by
      intro h
      apply hb
      apply Or.inr
      change -1/2-d ≤ b ∧ b ≤ 1/2-d
      exact ⟨sub_le_iff_le_add.mpr h.1, le_sub_iff_add_le.mpr h.2⟩
    simp [H, hsupport b (fun h => hb (Or.inl h)), hsupport _ hb']
  have hHbound : ‖∫ b, H b‖ ≤ L * |d| * 2 := by
    rw [← hset]
    refine (norm_setIntegral_le_of_norm_le_const hfinite (fun b _ => ?_)).trans
      (mul_le_mul_of_nonneg_left hmeasure (mul_nonneg hL (abs_nonneg _)))
    dsimp only [H]
    rw [norm_mul, hardShift_cis_norm, one_mul]
    have h := hLip b (b+d)
    simpa only [sub_add_cancel_left, abs_neg] using h
  have hbound : ‖∫ b, F b‖ ≤ L * |d| := by
    rw [hJ, ← two_mul, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num] at hHbound
    linarith
  change ‖∫ b, F b‖ * |ω| ≤ _
  calc
    _ ≤ (L * |d|) * |ω| := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← abs_mul, mul_comm d ω, hd, abs_of_pos Real.pi_pos, mul_comm]

set_option maxHeartbeats 520000 in
/-- The exact free-phase sample decays at inverse absolute jitter frequency
under uniform size and Lipschitz bounds on each active angular slice. -/
theorem late_jitter_sample :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Constants) (t : ℝ) (k : Shell 3)
      (i : Fin 2) (j : Spins 2) (u : Sector 2),
      (∀ s, Measurable (fun p => u p s)) → Canonical.HardShift.ratio k ≠ 0 → ‖direction k‖ = 1 →
      (∀ b : ℝ, |b| < 1/2 → future (shifted c k i b)) →
      ∀ D ≥ (0:ℝ),
        (let f (b : ℝ) (n : Angle) := ∑ s : Spins 2,
          ((∏ m : Fin 2, spinEntry c k i m b n (s m) (j m) : ℝ) : ℂ) *
            u (incoming c k i b n) s
         ∀ n b b', activeSample k (b,n) → activeSample k (b',n) →
           ‖f b n‖ ≤ D ∧ ‖f b n - f b' n‖ ≤ D * |b-b'|) →
        ‖∫ z, hardShiftFreePhase c t k i z * sample c k i j u z ∂sampleMeasure‖ *
          |t/c.hbar * hardShiftJitterSlope c k| ≤ C*D := by
  obtain ⟨K,hK,hder⟩ := hardShiftJitter_deriv_bounded
  have hM : 0 ≤ hardShiftJitterBound := hardShiftJitterBound_nonneg
  refine ⟨Real.pi * (K + hardShiftJitterBound), mul_nonneg Real.pi_pos.le (add_nonneg hK hM), ?_⟩
  intro c t k i j u hu hcap hdir hfuture D hD h
  have hJ (b b' : ℝ) : |jitter b - jitter b'| ≤ K * |b-b'| := by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_deriv_le
        (f := jitter) (s := univ)
        (fun b _ => (hardShiftJitter_smooth 1).differentiable (by norm_num) b)
        (fun b _ => by simpa only [Real.norm_eq_abs] using hder b)
        (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ b') (mem_univ b))
  let f (b : ℝ) (n : Angle) := ∑ s : Spins 2,
    ((∏ m : Fin 2, spinEntry c k i m b n (s m) (j m) : ℝ) : ℂ) *
      u (incoming c k i b n) s
  have hf (n b b') (hb : activeSample k (b,n)) (hb' : activeSample k (b',n)) :
      ‖f b n‖ ≤ D ∧ ‖f b n - f b' n‖ ≤ D * |b-b'| := by
    simpa only [f] using (h n b b' hb hb')
  let phase := hardShiftFreePhase c t k i
  let B := hardShiftBareSample c k i j u
  let P : Sample → ℂ := fun z => phase z * B z
  let F : Sample → ℂ := fun z => phase z * sample c k i j u z
  let μ := hardShiftRowMeasure k
  let : IsProbabilityMeasure μ := hardShiftRowMeasure_probability k hdir
  let : IsFiniteMeasure phaseTwo := hardShiftSamplePhaseFinite
  have hmap : Measurable (fun z : Sample => (k,z)) := measurable_const.prodMk measurable_id
  have hphase : Measurable phase := by
    simpa only [phase, Function.comp_def] using (measurable_hardShiftFreePhase c t i).comp hmap
  have hP : Measurable P := hphase.mul (measurable_hardShiftBareSample c k i j hu)
  have hPbound (z : Sample) : ‖P z‖ ≤ D := by
    rcases z with ⟨b,n⟩
    change ‖phase (b,n) * B (b,n)‖ ≤ D
    rw [norm_mul, show ‖phase (b,n)‖ = 1 from hardShift_cis_norm _, one_mul]
    by_cases hb : activeSample k (b,n)
    · have hguard : activeSample k (b,n) ∧ future (shifted c k i b) :=
        ⟨hb, hfuture b hb.1⟩
      simpa only [B, hardShiftBareSample, ite_eq_left hguard, f] using (hf n b b hb hb).1
    · simpa only [B, hardShiftBareSample,
        ite_eq_right (fun hz : activeSample k (b,n) ∧ future (shifted c k i (b,n).1) => hb hz.1),
        norm_zero] using hD
  have hPint : Integrable P μ :=
    (integrable_const D).mono' hP.aestronglyMeasurable (ae_of_all _ hPbound)
  have hW : Measurable (fun z => (hardShiftRowWeight k z).toNNReal) :=
    (measurable_hardShiftRowWeight k).real_toNNReal
  have hFint : Integrable F sampleMeasure := by
    change Integrable P (hardShiftRowMeasure k) at hPint
    rw [hardShiftRowMeasure_eq_withDensity, integrable_withDensity_iff_integrable_smul hW] at hPint
    refine hPint.congr (ae_of_all _ (fun z => ?_))
    change (hardShiftRowWeight k z).toNNReal • P z = F z
    rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ (hardShiftRowWeight_nonneg k z)]
    simp only [P,F,B,hardShiftSample_eq_bare]
    ring
  let w : Angle → ℝ := fun n => angular (Canonical.HardShift.ratio k) (direction k) n
  let g (n : Angle) (b : ℝ) := (jitter b : ℂ) * B (b,n)
  let A := t * (energy k - hardShiftBaseEnergy k i) / c.hbar
  let ω := t/c.hbar * hardShiftJitterSlope c k
  let C := Real.pi * (K + hardShiftJitterBound) * D
  have hfactor (b : ℝ) (n : Angle) :
      F (b,n) = (w n : ℂ) * (cis (A + (-ω)*b) * g n b) := by
    have he : t * (energy k - (shifted c k i b).1) / c.hbar = A + (-ω)*b := by
      rw [hardShift_shiftedEnergy_affine]
      dsimp only [A,ω]
      ring
    simp only [F, phase, hardShiftFreePhase, hardShiftSample_eq_bare,
      hardShiftRowWeight, Complex.ofReal_mul, he, g, w]
    ring
  let inner (n : Angle) := ∫ b, F (b,n)
  have hslice (n : Angle) : ‖inner n‖ * |ω| ≤ C * w n := by
    have hint : inner n = (w n : ℂ) * ∫ b : ℝ, cis (A + (-ω)*b) * g n b := by
      simp only [inner, hfactor, integral_const_mul]
    by_cases hn : 1 - ⟪direction k,n.val⟫_ℝ < Canonical.HardShift.ratio k ^ 2
    · have hg (b : ℝ) : g n b =
          if |b| < 1/2 then (jitter b : ℂ) * f b n else 0 := by
        by_cases hb : |b| < 1/2
        · have hguard : activeSample k (b,n) ∧ future (shifted c k i b) :=
            ⟨⟨hb, hn⟩, hfuture b hb⟩
          simp only [g, B, hardShiftBareSample, ite_eq_left hguard, ite_eq_left hb, f]
        · simp only [g, hardShift_jitter_eq_zero (le_of_not_gt hb), Complex.ofReal_zero,
            zero_mul, ite_eq_right hb]
      have hzero (b : ℝ) (hb : 1/2 ≤ |b|) : g n b = 0 :=
        (hg b).trans (ite_eq_right (not_lt_of_ge hb))
      have hlip := lateJitter_window hK hD hJ (fun b => f b n) (g n) hg
        (fun b b' hb hb' => hf n b b' ⟨hb,hn⟩ ⟨hb',hn⟩)
      have hs := lateJitter_half_period (g n) (mul_nonneg (add_nonneg hK hM) hD) hzero hlip A (-ω)
      rw [abs_neg] at hs
      have hw : 0 ≤ w n := hardShift_angular_nonneg _ _ _
      rw [hint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, mul_assoc]
      calc
        _ ≤ w n * (Real.pi * ((K + hardShiftJitterBound) * D)) :=
          mul_le_mul_of_nonneg_left hs hw
        _ = _ := by dsimp only [C]; ring
    · have hw : w n = 0 := hardShift_angular_eq_zero _ _ _ hcap (le_of_not_gt hn)
      simp [hint, hw]
  have hwnorm : (∫ n, w n ∂phaseTwo) = 1 := angular_normalized _ _ hdir
  have hwInt : Integrable w phaseTwo := by
    by_contra hbad
    rw [integral_undef hbad] at hwnorm
    exact zero_ne_one hwnorm
  change ‖∫ z, F z ∂sampleMeasure‖ * |ω| ≤ C
  rw [sampleMeasure, integral_prod_symm F hFint]
  change ‖∫ n, inner n ∂phaseTwo‖ * |ω| ≤ C
  calc
    _ ≤ (∫ n, ‖inner n‖ ∂phaseTwo) * |ω| :=
      mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (abs_nonneg _)
    _ = ∫ n, ‖inner n‖ * |ω| ∂phaseTwo := by rw [integral_mul_const]
    _ ≤ ∫ n, C * w n ∂phaseTwo :=
      integral_mono_of_nonneg (ae_of_all _ (fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)))
        (hwInt.const_mul _) (ae_of_all _ hslice)
    _ = C := by rw [integral_const_mul, hwnorm, mul_one]

end QG.Scalar.Scattering
