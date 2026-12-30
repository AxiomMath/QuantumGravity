import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyHardPhase

/-! Centering the smooth eight-scalar packet in the physical charge law. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Scalar.Binding QG.Boson QG.Recognition
open PressureFillingEnergyFilter (bodyEnergy bodyEnergy_shell)
open PressureFillingDilation (momentumDilation dilation_wave dilation_singlet dilation_chargeLaw)
open QG.Canonical.BodyPlacement (RotationSinglet)

variable {c : Constants} {x : Realized c}

/-- Mean of the actual physical hard energy in body frequency units. -/
def mean (x : Realized c) (v : x.H.E) : ℝ :=
  ∫ q, bodyEnergy c q ∂x.F.charge.law v

private theorem bodyEnergy_measurable (c : Constants) : Measurable (bodyEnergy c) :=
  measurable_const.mul measurable_fst

private theorem bodyEnergy_smul (c : Constants) (s : ℝ) (q : Four) :
    bodyEnergy c (s • q) = s * bodyEnergy c q := by
  change (c.length / c.hbar) * (s * q.1) = s * ((c.length / c.hbar) * q.1)
  ring

theorem mean_dilation {s : ℝ} (hs : 0 < s) (v : x.H.E) :
    mean x (momentumDilation x s v) = s * mean x v := by
  rw [mean, dilation_chargeLaw x hs, integral_map (measurable_const_smul s).aemeasurable
    (bodyEnergy_measurable c).aestronglyMeasurable]
  simp only [bodyEnergy_smul, integral_const_mul, mean]

private theorem mean_mem_Icc {v : x.H.E} {lo hi : ℝ} (hlo : 0 ≤ lo) (hunit : ‖v‖ = 1)
    (h : ∀ n, ∀ᵐ k : Shell n ∂volume,
      x.F.wave n v k ≠ 0 → Body.energy c k ∈ Icc lo hi) :
    mean x v ∈ Icc lo hi := by
  let S := RowTableSpectrum.sectors x
  let U := (bodyEnergy c) ⁻¹' Icc lo hi
  have hU : MeasurableSet U := (bodyEnergy_measurable c) measurableSet_Icc
  have hcut : x.F.charge.P Uᶜ v = 0 := by
    apply S.ext
    intro n
    have hzero : S.wave n 0 =ᵐ[volume] 0 := by simpa only [zero_smul] using S.wave_smul n 0 v
    filter_upwards [x.F.particles Uᶜ hU.compl n v, h n, hzero] with k hk hcap hz
    change x.F.wave n 0 k = 0 at hz
    change x.F.wave n (x.F.charge.P Uᶜ v) k = x.F.wave n 0 k
    rw [hk, hz]
    by_cases hn : x.F.wave n v k = 0
    · rw [hn, ite_self]
    · have he : freeTotal c.hbar k ∈ U := by
        change bodyEnergy c (freeTotal c.hbar k) ∈ Icc lo hi
        rw [bodyEnergy_shell]
        exact hcap hn
      exact ite_eq_right (not_not_intro he)
  let μ := x.F.charge.law v
  let _ := x.F.charge.finite v
  have hs : ∀ᵐ q ∂μ, bodyEnergy c q ∈ Icc lo hi := by
    rw [ae_iff]
    exact (lawZero x.F.charge hU.compl v).mpr hcut
  have hInt : Integrable (bodyEnergy c) μ :=
    (integrable_const hi).mono' (bodyEnergy_measurable c).aestronglyMeasurable (by
      filter_upwards [hs] with q hq
      rw [Real.norm_of_nonneg (hlo.trans hq.1)]
      exact hq.2)
  have hμ : μ.real univ = 1 := by rw [lawMass, hunit, one_pow]
  have hl := integral_mono_ae (integrable_const lo) hInt (hs.mono fun _ hq => hq.1)
  have hu := integral_mono_ae hInt (integrable_const hi) (hs.mono fun _ hq => hq.2)
  exact ⟨by simpa only [integral_const, hμ, one_smul, mean] using hl,
    by simpa only [integral_const, hμ, one_smul, mean] using hu⟩

private theorem profile_total {t δ : ℝ} (hδ : 0 < δ) {k : Shell 8}
    (hk : profile c t δ k ≠ 0) : Body.energy c k ∈ Icc (t - 8 * δ) (t + 8 * δ) := by
  have hs := (profile_support hδ hk).1
  have hl := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => show t / 8 - δ ≤ frequency c (k j) by linarith [(abs_lt.mp (hs j)).1])
  have hu := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => show frequency c (k j) ≤ t / 8 + δ by linarith [(abs_lt.mp (hs j)).2])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hl hu
  unfold Body.energy
  exact ⟨by linarith, by linarith⟩

/-- The common positive dilation centers the hard packet exactly. The
dilation differs from one by at most `16 δ/t` and the normalized wave
retains the explicitly dilated four-pair profile. -/
theorem exists_centred (x : Realized c) {t δ : ℝ} (hδ : 0 < δ) (ht : 16 * δ ≤ t) :
    ∃ (v : x.H.E) (s α : ℝ), 0 < s ∧ s ≤ 2 ∧ 0 < α ∧ |s - 1| ≤ 16 * δ / t ∧
      ‖v‖ = 1 ∧ mean x v = t ∧ RotationSinglet x v ∧
      (∀ n, n ≠ 8 → x.F.wave n v =ᵐ[volume] 0) ∧
      x.F.wave 8 v =ᵐ[volume] vacancyScalarSector (fun k => (α : ℂ) * (profile c t δ (s⁻¹ • k) : ℂ)) := by
  have ht₀ : 0 < t := by linarith
  obtain ⟨v, α, hα, hv, hz, hw, hrot⟩ :=
    exists_normalized x hδ (show δ < t / 8 by linarith)
  have hM := mean_mem_Icc (x := x) (by linarith : 0 ≤ t - 8 * δ) hv (hi := t + 8 * δ) (by
    intro n
    by_cases hn : n = 8
    · subst n
      filter_upwards [hw] with k hk hne
      apply profile_total hδ
      intro hzero
      apply hne
      rw [hk]
      funext σ
      simp [vacancyScalarSector, hzero]
    · filter_upwards [hz n hn] with k hk hne
      exact (hne hk).elim)
  let μ := mean x v
  have hhalf : t / 2 ≤ μ := by linarith only [ht, hM.1]
  have hμ : 0 < μ := (half_pos ht₀).trans_le hhalf
  let s := t / μ
  have hs : 0 < s := div_pos ht₀ hμ
  have hs₂ : s ≤ 2 := (div_le_iff₀ hμ).mpr (by linarith)
  have hscale : |s - 1| ≤ 16 * δ / t := by
    have hclose : |t - μ| ≤ 8 * δ := abs_le.mpr ⟨by linarith [hM.2], by linarith [hM.1]⟩
    have heq : s - 1 = (t - μ) / μ := by dsimp [s]; field_simp
    rw [heq, abs_div, abs_of_pos hμ]
    refine (div_le_div_of_nonneg_right hclose hμ.le).trans ?_
    rw [div_le_div_iff₀ hμ ht₀]
    nlinarith only [mul_le_mul_of_nonneg_left hhalf hδ.le]
  let D := momentumDilation x s v
  let jac : ℝ := (s⁻¹ ^ (3 / 2 : ℝ)) ^ (8 : ℕ)
  have hjac : 0 < jac := pow_pos (Real.rpow_pos_of_pos (inv_pos.mpr hs) _) _
  refine ⟨D, s, jac * α, hs, hs₂, mul_pos hjac hα, hscale, (momentumDilation x s).norm_map v |>.trans hv,
    ?_, dilation_singlet x hs hrot, ?_, ?_⟩
  · rw [mean_dilation hs]
    change t / μ * μ = t
    exact div_mul_cancel₀ _ hμ.ne'
  · intro n hn
    filter_upwards [dilation_wave x hs n v, (Measure.quasiMeasurePreserving_smul
      (volume : Measure (Shell n)) (inv_ne_zero hs.ne')).ae (hz n hn)] with k hk hzero
    funext σ
    rw [hk σ, hzero]
    simp
  · filter_upwards [dilation_wave x hs 8 v, (Measure.quasiMeasurePreserving_smul
      (volume : Measure (Shell 8)) (inv_ne_zero hs.ne')).ae hw] with k hk hcoef
    funext σ
    rw [hk σ, hcoef]
    by_cases hσ : σ = vacancyScalarSpin 8
    · simp only [vacancyScalarSector, hσ, ite_true, smul_eq_mul, jac, Complex.ofReal_mul,
        Complex.ofReal_pow, mul_assoc]
    · simp [vacancyScalarSector, hσ]

end QG.Scalar.Records.SmoothOutgoingHard
