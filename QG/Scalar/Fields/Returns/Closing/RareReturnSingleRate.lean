import QG.Scalar.Fields.Returns.Laws.RareFilteredExpansion
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Geometry.Flow.WordNorm

/-! The comoving one-particle term of the rare-return expansion. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

private theorem amp_density_integral {a : Amp} (ha : Amplitude a) :
    (∫ k, sq a k) = normAmp a ^ 2 := by
  have h := congrArg Complex.re (pair_norm_sq ha)
  simpa only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal, Complex.ofReal_re] using h

private theorem amp_energy_density (c : Constants) (a : Amp) (k : Space3) :
    sq (toEnergy c a) k = (c.hbar * ‖k‖) * sq a k := by
  simp only [ScalarModel.sq, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)), Finset.mul_sum]

/-- On the one-particle sector the squared half-order energy norm is the
sum of the two squared amplitude norms that occur in `Canonical.ReturnWave`. -/
theorem rareSingle_halfGraph {H : Hilbert} (S : Sectors H) (c : Constants)
    {a : Amp} (ha : Amplitude a) (hE : Amplitude (toEnergy c a)) {v : H.E}
    (hv : S.wave 1 v =ᵐ[volume] rareSingleSector a)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0) :
    ∃ y, Graph ((S.fock c.hbar).energy.power (1 / 2)) v y ∧
      ‖y‖ ^ 2 = normAmp a ^ 2 + normAmp (toEnergy c a) ^ 2 := by
  let F := S.fock c.hbar
  let g : Four → ℂ := powerSymbol (1 / 2) ∘ Prod.fst
  let f : Four → ℂ := fun p => (↑(‖g p‖ ^ 2) : ℂ)
  let momentum : Shell 1 ≃ᵐ Space3 := MeasurableEquiv.funUnique (Fin 1) Space3
  have hmomentum : MeasurePreserving momentum (volume : Measure (Shell 1)) volume :=
    volume_preserving_funUnique (Fin 1) Space3
  have hg : Measurable g := (powerMeas _).comp measurable_fst
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp (hg.norm.pow_const 2)
  have htest (k : Shell 1) :
      f (freeTotal c.hbar k) * (↑(∑ s, ‖rareSingleSector a k s‖ ^ 2) : ℂ) =
        (↑(sq a (momentum k) + sq (toEnergy c a) (momentum k)) : ℂ) := by
    have hp : 0 < 1 + c.hbar * ‖k 0‖ := by positivity [c.quantum]
    have hpow : ‖g (freeTotal c.hbar k)‖ ^ 2 = 1 + c.hbar * ‖k 0‖ := by
      simp only [g, Function.comp_apply, powerSymbol, freeTotal_time, Fin.sum_univ_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hp.le]
    simp only [f, hpow, rareSingleSector_density, show momentum k = k 0 from rfl,
      amp_energy_density, ← Complex.ofReal_mul]
    push_cast
    ring
  have hInt {u : Amp} (hu : Amplitude u) : Integrable (sq u) volume :=
    integrable_finsetSum _ fun i _ => sqInt (hu.1 i)
  have hCombined : Integrable (fun k : Space3 => (↑(sq a k + sq (toEnergy c a) k) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp ((hInt ha).add (hInt hE))
  have hfi : Integrable f (F.charge.law v) := by
    apply (single_sector_charge_integrable_iff S (hbar := c.hbar) hv hv₀ hf).mpr
    simp_rw [htest]
    exact (hmomentum.integrable_comp_emb momentum.measurableEmbedding).mpr hCombined
  have hm : Integrable (fun p => ‖g p‖ ^ 2) (F.charge.law v) := by
    simpa only [f, RCLike.re_to_complex, Complex.ofReal_re] using hfi.re
  obtain ⟨y, hy⟩ := graphExists.mp ((F.charge.domain g hg v).mpr hm)
  refine ⟨y, (charge_power F _ _ _).mpr hy, ?_⟩
  have hCharge := single_sector_charge_integral S (hbar := c.hbar) hv hv₀ hf
  simp_rw [htest] at hCharge
  rw [hmomentum.integral_comp' (fun k : Space3 => (↑(sq a k + sq (toEnergy c a) k) : ℂ))] at hCharge
  rw [graphNorm F.charge hg hy]
  have hReal := congrArg Complex.re hCharge
  simpa only [f, integral_complex_ofReal, Complex.ofReal_re, integral_add (hInt ha) (hInt hE),
    amp_density_integral ha, amp_density_integral hE] using hReal

variable {c : Constants} {x : Realized c}

/-- The one-particle vector with amplitude `L * toAmp (follow (scaled b d))`
has a uniform `O(|b| |L b²|)` error from the leading classical return in all
charge graphs of order `j/2`, `0 ≤ j ≤ 1`. The coefficient is the one fixed by
the same signed history through `Canonical.ReturnWave`. -/
theorem rareReturnSingle_of_returnWave (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (e : Canonical.Background x) (d : History) {r : Amp} (hr : Canonical.ReturnWave e d r)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) {v : x.H.E}
    (hv : S.wave 1 v =ᵐ[volume] rareSingleSector r)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0) :
    ∃ (A : ℕ → x.H.E) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ n in atTop, S.wave 1 (A n) =ᵐ[volume]
        rareSingleSector (L n • toAmp c (Canonical.follow e (scaled (b n) d)))) ∧
      (∀ n m, m ≠ 1 → S.wave m (A n) =ᵐ[volume] 0) ∧
      ∀ j ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ n in atTop, ∃ y,
        Graph (x.F.energy.power (j / 2)) (A n - (countScale L b n : ℂ) • v) y ∧
          ‖y‖ ≤ C * |b n| * |countScale L b n| := by
  let w (n : ℕ) := Canonical.follow e (scaled (b n) d)
  let err (n : ℕ) := w n - b n ^ 2 • toEnergy c r
  let a (n : ℕ) := toAmp c (err n)
  have hE (n : ℕ) : toEnergy c (a n) =ᵐ[volume] err n := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hp : 0 < Real.sqrt (c.hbar * ‖k‖) :=
      Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.mpr hk))
    simp only [a, toEnergy, toAmp, weightedAmp, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  obtain ⟨C, hC⟩ := hr.2.2 0
  have hControls : ∀ᶠ n in atTop, Amplitude (a n) ∧ Amplitude (toEnergy c (a n)) ∧
      normAmp (a n) + normAmp (toEnergy c (a n)) ≤ max 0 C * |b n| ^ 3 := by
    filter_upwards [hsmall.2.eventually hC] with n hn
    obtain ⟨_, ha, hX, hbound⟩ := hn
    change Amplitude (a n) at ha
    change X 0 (err n) at hX
    have hExp : xWeight 0 (err n) = err n := by
      funext k
      simp [xWeight, weightedAmp]
    have herr : Amplitude (err n) := by
      rwa [X, hExp] at hX
    have hweighted : Amplitude (toEnergy c (a n)) := by
      refine ⟨fun i => (herr.1 i).ae_eq ((hE n).symm.mono fun k hk => congrFun hk i), ?_⟩
      filter_upwards [herr.2, hE n] with k hk he
      rwa [he]
    change normAmp (a n) + xNorm 0 (err n) ≤ C * |b n| ^ 3 at hbound
    have hnorm : normAmp (toEnergy c (a n)) = normAmp (err n) := by
      unfold normAmp
      rw [realFrame_pair_congr (hE n) (hE n)]
    refine ⟨ha, hweighted, ?_⟩
    rw [hnorm]
    rw [QG.Scalar.Geometry.Dirichlet.xNorm_zero_eq_normAmp] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity))
  have hExists (n : ℕ) : ∃ u : x.H.E,
      (Amplitude (a n) → S.wave 1 u =ᵐ[volume] rareSingleSector (a n)) ∧
      ∀ m, m ≠ 1 → S.wave m u =ᵐ[volume] 0 := by
    by_cases ha : Amplitude (a n)
    · obtain ⟨u, hu, hu₀⟩ := exists_rareSingleVector S ha
      exact ⟨u, fun _ => hu, hu₀⟩
    · exact ⟨0, fun hn => (ha hn).elim, fun m _ => wave_zero S m⟩
  choose u hu hu₀ using hExists
  let A (n : ℕ) := (countScale L b n : ℂ) • v + (L n : ℂ) • u n
  refine ⟨A, max 0 C, le_max_left _ _, ?_, ?_, ?_⟩
  · filter_upwards [hControls] with n hn
    refine (S.wave_add 1 _ _).trans ?_
    have hLin : a n = toAmp c (w n) - b n ^ 2 • toAmp c (toEnergy c r) := by
      funext k
      simp only [a, err, toAmp, weightedAmp, Pi.sub_apply, Pi.smul_apply, smul_sub]
      rw [smul_comm ((√(c.hbar * ‖k‖))⁻¹) (b n ^ 2)]
    have hsum : countScale L b n • r + L n • a n =ᵐ[volume] L n • toAmp c (w n) := by
      filter_upwards [toAmp_toEnergy c r] with k hk
      rw [hLin]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hk, smul_sub, smul_smul, countScale]
      abel
    filter_upwards [S.wave_smul 1 (countScale L b n : ℂ) v,
      S.wave_smul 1 (L n : ℂ) (u n), hv, hu n hn.1,
      (volume_preserving_funUnique (Fin 1) Space3).quasiMeasurePreserving.ae hsum]
      with k h₁ h₂ h₃ h₄ hsumk
    rw [Pi.add_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃, h₄]
    exact funext fun σ => congrFun hsumk (σ 0)
  · intro n m hm
    refine (S.wave_add m _ _).trans ?_
    filter_upwards [S.wave_smul m (countScale L b n : ℂ) v, S.wave_smul m (L n : ℂ) (u n),
      hv₀ m hm, hu₀ n m hm] with k h₁ h₂ h₃ h₄
    rw [Pi.add_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃, h₄]
    simp
  · intro j hj
    have hA := (freeOrbit x.F c.quantum).positive
    filter_upwards [hControls] with n hn
    obtain ⟨y, hy, hyn⟩ := rareSingle_halfGraph S c hn.1 hn.2.1 (hu n hn.1) (hu₀ n)
    rw [← hF] at hy
    have hyBound : ‖y‖ ≤ normAmp (a n) + normAmp (toEnergy c (a n)) := by
      have hnon₁ : 0 ≤ normAmp (a n) := Real.sqrt_nonneg _
      have hnon₂ : 0 ≤ normAmp (toEnergy c (a n)) := Real.sqrt_nonneg _
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hnon₁ hnon₂)).mp
      nlinarith [mul_nonneg hnon₁ hnon₂]
    obtain ⟨z, hz, hzn⟩ := powerMono hA (show j / 2 ≤ 1 / 2 by linarith [hj.2]) hy
    refine ⟨(L n : ℂ) • z, ?_, ?_⟩
    · have hdiff : A n - (countScale L b n : ℂ) • v = (L n : ℂ) • u n := by
        dsimp only [A]
        abel
      rw [hdiff]
      exact graphMem.mpr ((x.F.energy.power (j / 2)).graph.smul_mem _ (graphMem.mp hz))
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |L n| * (max 0 C * |b n| ^ 3) :=
          mul_le_mul_of_nonneg_left (hzn.trans (hyBound.trans hn.2.2)) (abs_nonneg _)
        _ = max 0 C * |b n| * |countScale L b n| := by
          rw [countScale, abs_mul, abs_pow]
          ring

/-- A single column already produced by the exit expansion satisfies its
separate rate premise as soon as its occupied sector has the exact signed
return amplitude. -/
theorem rareReturnSingle_rate_of_sectors (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (e : Canonical.Background x) (d : History) {r : Amp} (hr : Canonical.ReturnWave e d r)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) {v : x.H.E}
    (hv : S.wave 1 v =ᵐ[volume] rareSingleSector r)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0) (A : ℕ → x.H.E)
    (hA : ∀ᶠ n in atTop, (S.wave 1 (A n) =ᵐ[volume]
      rareSingleSector (L n • toAmp c (Canonical.follow e (scaled (b n) d)))) ∧
      ∀ m, m ≠ 1 → S.wave m (A n) =ᵐ[volume] 0) :
    ∀ j ∈ Set.Ico (0 : ℝ) 1, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ y,
        Graph (x.F.energy.power (j / 2)) (A n - (countScale L b n : ℂ) • v) y ∧
          ‖y‖ ≤ B n * |countScale L b n| := by
  obtain ⟨U, C, _, hU, hU₀, hrate⟩ := rareReturnSingle_of_returnWave S hF e d hr L b hsmall hv hv₀
  intro j hj
  have hB : Tendsto (fun n => C * |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using
      (hsmall.2.mono_right nhdsWithin_le_nhds).abs.const_mul C
  refine ⟨fun n => C * |b n|, hB, ?_⟩
  filter_upwards [hU, hA, hrate j ⟨hj.1, hj.2.le⟩] with n hUn hAn hn
  have he : A n = U n := by
    apply S.ext
    intro m
    by_cases hm : m = 1
    · subst m
      exact hAn.1.trans hUn.symm
    · exact (hAn.2 m hm).trans (hU₀ n m hm).symm
  rwa [he]

end QG.Scalar.Fields
