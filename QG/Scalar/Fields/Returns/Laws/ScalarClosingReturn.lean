import QG.Scalar.Fields.Returns.Laws.TensorReturn
import QG.Canonical.BlackHoles.FractionSymbol
import QG.Scalar.Fields.Returns.Laws.ClosingReturnWave

/-! Tensor-polarized return and cubic scalar exit for closing scalar histories. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields.ScalarParity

open ScalarModel Boson Canonical.BH.FractionSymbol

private theorem amplitude_scalar {y : Amp} (hy : Amplitude y) : Amplitude (scalar y) := by
  constructor
  · intro a
    rcases a with ⟨i, j⟩ | ⟨⟩
    · exact zero_amplitude.1 (tt i j)
    · exact hy.1 sc
  · exact ae_of_all _ fun k => by simp [Screen, scalar, tt]

private theorem normAmp_scalar_le {y : Amp} (hy : Amplitude y) :
    normAmp (scalar y) ≤ normAmp y := by
  have hs := amplitude_integrable (amplitude_scalar hy) (amplitude_scalar hy)
  have h := amplitude_integrable hy hy
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re, ← integral_re hs, ← integral_re h]
  apply Real.sqrt_le_sqrt
  apply integral_mono hs.re h.re
  intro k
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  apply Finset.sum_le_sum
  intro a _
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change (conj (0 : ℂ) * 0).re ≤ (conj (y k (tt i j)) * y k (tt i j)).re
    rw [map_zero, zero_mul, Complex.zero_re, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · exact le_rfl

private theorem scalar_weightedAmp (y : Amp) (w : Space3 → ℝ) :
    scalar (weightedAmp y w) = weightedAmp (scalar y) w := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change (0 : ℂ) = w k • (0 : ℂ)
    exact (smul_zero (w k)).symm
  · rfl

private theorem weightedAmp_zero (w : Space3 → ℝ) : weightedAmp 0 w = 0 := by
  funext k
  exact smul_zero (w k)

private theorem amplitude_of_ae {y z : Amp} (hy : Amplitude y) (he : y =ᵐ[volume] z) :
    Amplitude z := by
  refine ⟨fun a => (hy.1 a).ae_eq (he.fun_comp fun u => u a), ?_⟩
  filter_upwards [hy.2, he] with k hk he using he ▸ hk

private theorem normAmp_of_ae {y z : Amp} (he : y =ᵐ[volume] z) :
    normAmp y = normAmp z := by
  rw [normAmp, normAmp, realFrame_pair_congr he he]

private theorem weightedAmp_of_ae {y z : Amp} (he : y =ᵐ[volume] z) (w : Space3 → ℝ) :
    weightedAmp y w =ᵐ[volume] weightedAmp z w := by
  filter_upwards [he] with k hk
  exact congrArg (w k • ·) hk

private theorem return_wave_of_ae {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {d : History} {r s : Amp} (hr : Canonical.ReturnWave e d r) (he : r =ᵐ[volume] s) :
    Canonical.ReturnWave e d s := by
  have hE : toEnergy c r =ᵐ[volume] toEnergy c s := weightedAmp_of_ae he _
  refine ⟨amplitude_of_ae hr.1 he, fun n => amplitude_of_ae (hr.2.1 n) (weightedAmp_of_ae hE _),
    fun n => ?_⟩
  obtain ⟨B, hB⟩ := hr.2.2 n
  refine ⟨B, ?_⟩
  filter_upwards [hB] with b hb
  let y := Canonical.follow e (scaled b d)
  let u := y - b ^ 2 • toEnergy c r
  let v := y - b ^ 2 • toEnergy c s
  have huv : u =ᵐ[volume] v := EventuallyEq.rfl.sub (hE.const_smul (b ^ 2))
  have ho : toAmp c u =ᵐ[volume] toAmp c v := weightedAmp_of_ae huv _
  have hw : xWeight n u =ᵐ[volume] xWeight n v := weightedAmp_of_ae huv _
  refine ⟨hb.1, amplitude_of_ae hb.2.1 ho, amplitude_of_ae hb.2.2.1 hw, ?_⟩
  change normAmp (toAmp c v) + xNorm n v ≤ B * |b| ^ 3
  rw [xNorm, ← normAmp_of_ae ho, ← normAmp_of_ae hw]
  exact hb.2.2.2

/-- A closing scalar history has a canonical return with a representative
whose scalar slot vanishes at every momentum. The return is unique a.e. -/
theorem closing_scalar_return {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} (hc : closing c d) (hd : scalarList c d) :
    ∃ r, Canonical.ReturnWave e d r ∧ (∀ k, r k sc = 0) ∧
      ∀ s, Canonical.ReturnWave e d s → s =ᵐ[volume] r := by
  obtain ⟨r, hr⟩ := Fields.returnWave_of_closing e d hc
  have ht := return_wave_tensorOnly hd hr
  let t := r - scalar r
  have he : r =ᵐ[volume] t := by
    filter_upwards [ht] with k hk
    funext a
    rcases a with ⟨i, j⟩ | ⟨⟩
    · exact (sub_zero _).symm
    · change r k sc = r k sc - r k sc
      rw [hk, sub_zero]
  have ht' := return_wave_of_ae hr he
  exact ⟨t, ht', fun k => sub_self (r k sc), fun s hs => Fields.return_wave_unique hs ht'⟩

/-- The scalar part of the exact exit equals the scalar part of its
quadratic return remainder wherever the return has zero scalar slot. -/
theorem scalar_exit_eq_remainder {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (d : History) {r : Amp} (hr : TensorOnly r) (b : ℝ) :
    scalar (Canonical.follow e (scaled b d)) =ᵐ[volume]
      scalar (Canonical.follow e (scaled b d) - b ^ 2 • toEnergy c r) := by
  filter_upwards [hr] with k hk
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rfl
  · have hz : toEnergy c r k sc = 0 := by
      change Real.sqrt (c.hbar * ‖k‖) • r k sc = 0
      rw [hk, smul_zero]
    change Canonical.follow e (scaled b d) 0 k sc =
      Canonical.follow e (scaled b d) 0 k sc - b ^ 2 • (toEnergy c r k sc)
    rw [hz, smul_zero, sub_zero]

/-- The scalar exit has a cubic bound simultaneously in ordinary amplitude
and in any fixed weighted energy norm, including scale zero. -/
theorem scalar_exit_cubic_of_return {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {d : History} {r : Amp} (hr : Canonical.ReturnWave e d r) (ht : TensorOnly r) (n : ℕ) :
    ∃ B ≥ 0, ∀ᶠ b in 𝓝 (0 : ℝ),
      let v := scalar (Canonical.follow e (scaled b d))
      Amplitude (toAmp c v) ∧ X n v ∧ normAmp (toAmp c v) + xNorm n v ≤ B * |b| ^ 3 := by
  obtain ⟨D, hD⟩ := hr.2.2 n
  let B := max D 0
  refine ⟨B, le_max_right _ _, ?_⟩
  have hpunct : ∀ᶠ b in 𝓝[≠] (0 : ℝ),
      let v := scalar (Canonical.follow e (scaled b d))
      Amplitude (toAmp c v) ∧ X n v ∧ normAmp (toAmp c v) + xNorm n v ≤ B * |b| ^ 3 := by
    filter_upwards [hD] with b hb
    let y := Canonical.follow e (scaled b d)
    let u := y - b ^ 2 • toEnergy c r
    have he : scalar y =ᵐ[volume] scalar u := scalar_exit_eq_remainder e d ht b
    have ho : toAmp c (scalar y) =ᵐ[volume] scalar (toAmp c u) := by
      change weightedAmp (scalar y) _ =ᵐ[volume] scalar (weightedAmp u _)
      rw [scalar_weightedAmp]
      exact weightedAmp_of_ae he _
    have hw : xWeight n (scalar y) =ᵐ[volume] scalar (xWeight n u) := by
      change weightedAmp (scalar y) _ =ᵐ[volume] scalar (weightedAmp u _)
      rw [scalar_weightedAmp]
      exact weightedAmp_of_ae he _
    refine ⟨amplitude_of_ae (amplitude_scalar hb.2.1) ho.symm,
      amplitude_of_ae (amplitude_scalar hb.2.2.1) hw.symm, ?_⟩
    change normAmp (toAmp c (scalar y)) + xNorm n (scalar y) ≤ B * |b| ^ 3
    rw [xNorm, normAmp_of_ae ho, normAmp_of_ae hw]
    exact ((add_le_add (normAmp_scalar_le hb.2.1) (normAmp_scalar_le hb.2.2.1)).trans
      hb.2.2.2).trans (mul_le_mul_of_nonneg_right (le_max_left D 0) (by positivity))
  obtain ⟨_, _, _, _, hzero⟩ := Fields.scaled_history_smooth e d
  have hs0 : scalar (Canonical.follow e (scaled 0 d)) =ᵐ[volume] 0 := by
    filter_upwards [hzero] with k hk
    funext a
    rcases a with ⟨i, j⟩ | ⟨⟩
    · rfl
    · exact congrFun hk sc
  have ho0 : toAmp c (scalar (Canonical.follow e (scaled 0 d))) =ᵐ[volume] 0 := by
    simpa only [toAmp, weightedAmp_zero] using
      (weightedAmp_of_ae hs0 fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹)
  have hw0 : xWeight n (scalar (Canonical.follow e (scaled 0 d))) =ᵐ[volume] 0 := by
    simpa only [xWeight, weightedAmp_zero] using
      (weightedAmp_of_ae hs0 fun k => bracket k ^ n)
  filter_upwards [eventually_nhdsWithin_iff.mp hpunct] with b hb
  by_cases hn : b = 0
  · subst b
    refine ⟨amplitude_of_ae zero_amplitude ho0.symm, amplitude_of_ae zero_amplitude hw0.symm, ?_⟩
    simp only [xNorm, normAmp_of_ae ho0, normAmp_of_ae hw0, normAmp_zero, add_zero,
      abs_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, le_rfl]
  · exact hb hn

/-- The actual exit of a closing scalar history is cubic in its scalar slot
for every weighted energy order and in ordinary amplitude. -/
theorem closing_scalar_exit_cubic {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} (hc : closing c d) (hd : scalarList c d)
    (n : ℕ) :
    ∃ B ≥ 0, ∀ᶠ b in 𝓝 (0 : ℝ),
      let v := scalar (Canonical.follow e (scaled b d))
      Amplitude (toAmp c v) ∧ X n v ∧ normAmp (toAmp c v) + xNorm n v ≤ B * |b| ^ 3 := by
  obtain ⟨r, hr, ht, _⟩ := closing_scalar_return e hc hd
  exact scalar_exit_cubic_of_return hr (ae_of_all _ ht) n

end QG.Scalar.Fields.ScalarParity
