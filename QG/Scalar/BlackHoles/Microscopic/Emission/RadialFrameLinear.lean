import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLift

/-! Linear and isometric physical insertion on the entire L² momentum–Haar coefficient
space for a single shape slot. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BindingRanges
open QG.Scalar.Binding
open scoped ENNReal Classical

namespace QG.Scalar.Microscopic.RadialInsertion

open private fockCoordinates fockWave_ext from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap
open private frameLift_memLp unitStrip_supported unitStrip_piece_perm
  from QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLift

variable {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ) (c : Constants) (r D : ℝ)

private abbrev frameWave (f : Space3 × VacancySO3 → ℂ) : Shell (m + 2) → ℂ :=
  wave c (unitStripProfile (m + 2) D) (frameLift F j c r f)

private theorem frameWave_add (f g : Space3 × VacancySO3 → ℂ) :
    frameWave F j c r D (f + g) = frameWave F j c r D f + frameWave F j c r D g := by
  funext k
  simp only [frameWave, wave, frameLift, Pi.add_apply]
  unfold Set.indicator
  split <;> simp only [mul_add, mul_zero, add_zero]

private theorem frameWave_sub (f g : Space3 × VacancySO3 → ℂ) :
    frameWave F j c r D (f - g) = frameWave F j c r D f - frameWave F j c r D g := by
  funext k
  simp only [frameWave, wave, frameLift, Pi.sub_apply]
  unfold Set.indicator
  split <;> simp only [mul_sub, mul_zero, sub_zero]

private theorem frameWave_smul (a : ℂ) (f : Space3 × VacancySO3 → ℂ) :
    frameWave F j c r D (a • f) = a • frameWave F j c r D f := by
  funext k
  simp only [frameWave, wave, frameLift, Pi.smul_apply, smul_eq_mul]
  unfold Set.indicator
  split
  · ring
  · simp only [mul_zero]

variable (hn : m + 2 = 5 ∨ m + 2 = 6) (hcone : r ≤ D / 10)

include hn hcone in
private theorem frameWave_congr_ae {f g : Space3 × VacancySO3 → ℂ}
    (hf : Measurable f) (hg : Measurable g) (h : f =ᵐ[vacancyMomentumFrameReference r] g) :
    frameWave F j c r D f =ᵐ[volume] frameWave F j c r D g := by
  have hs : Supported (Set.Ico D (D + 1)) (frameLift F j c r (f - g)) :=
    frameLift_supported F j c r (fun d hd => hcone.trans (by linarith [hd.1]))
  have h0 : f - g =ᵐ[vacancyMomentumFrameReference r] 0 := by
    filter_upwards [h] with w hw
    simp only [Pi.sub_apply, hw, sub_self, Pi.zero_apply]
  have hnrm : eLpNorm (frameWave F j c r D (f - g)) 2 volume = 0 := by
    rw [frameWave, wave_eLpNorm hn _ (frameLift_measurable F j c r (hf.sub hg)) hs,
      frameLift_eLpNorm F j c r (hf.sub hg), eLpNorm_congr_ae h0, eLpNorm_zero]
  have hz := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hnrm
  rw [frameWave_sub] at hz
  filter_upwards [hz] with k hk
  exact sub_eq_zero.mp hk

variable (x : Realized c)

private theorem slotWave (f : VacancyMomentumFrameL2 r) :
    x.F.wave (m + 2) (insertFrame F j c r x hn D hcone f) =ᵐ[volume]
      vacancyScalarSector (frameWave F j c r D f) :=
  insert_wave x hn (unitStripProfile (m + 2) D)
    (frameLift_measurable F j c r (Lp.stronglyMeasurable f).measurable)
    (unitStrip_supported F j c r D hcone f) (frameLift_memLp F j c r f)
    (unitStrip_piece_perm (m + 2) D) (frameLift_perm F j c r)

private theorem slotOther (f : VacancyMomentumFrameL2 r) (n : ℕ) (hne : n ≠ m + 2) :
    x.F.wave n (insertFrame F j c r x hn D hcone f) =ᵐ[volume] 0 :=
  insert_other x hn (unitStripProfile (m + 2) D)
    (frameLift_measurable F j c r (Lp.stronglyMeasurable f).measurable)
    (unitStrip_supported F j c r D hcone f) (frameLift_memLp F j c r f)
    (unitStrip_piece_perm (m + 2) D) (frameLift_perm F j c r) n hne

/-- The shape-normalized physical slot is a linear isometry on the
same momentum–Haar coefficient space used by the existing vacancy plans. -/
def insertFrameLinear : VacancyMomentumFrameL2 r →ₗᵢ[ℂ] x.H.E where
  toFun := insertFrame F j c r x hn D hcone
  norm_map' := insertFrame_norm F j c r x hn D hcone
  map_add' f g := by
    let J := insertFrame F j c r x hn D hcone
    apply fockWave_ext x.F
    intro n
    have hw := (fockCoordinates x.F).wave_add n (J f) (J g)
    change x.F.wave n (J f + J g) =ᵐ[volume] x.F.wave n (J f) + x.F.wave n (J g) at hw
    by_cases h : n = m + 2
    · subst n
      have h' := frameWave_congr_ae F j c r D hn hcone
        (Lp.stronglyMeasurable (f + g)).measurable
        ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable g).measurable)
        (Lp.coeFn_add f g)
      rw [frameWave_add] at h'
      filter_upwards [hw, slotWave F j c r D hn hcone x (f + g),
        slotWave F j c r D hn hcone x f, slotWave F j c r D hn hcone x g, h']
        with k hw hfg hf hg hVal
      change x.F.wave (m + 2) (J (f + g)) k = x.F.wave (m + 2) (J f + J g) k
      rw [hfg, hw, Pi.add_apply, hf, hg]
      funext σ
      by_cases hσ : σ = vacancyScalarSpin (m + 2)
      · simp only [vacancyScalarSector, hσ, ite_true, Pi.add_apply] at hVal ⊢
        exact hVal
      · simp only [vacancyScalarSector, hσ, ite_false, Pi.add_apply, add_zero]
    · filter_upwards [hw, slotOther F j c r D hn hcone x (f + g) n h,
        slotOther F j c r D hn hcone x f n h, slotOther F j c r D hn hcone x g n h]
        with k hw hfg hf hg
      change x.F.wave n (J (f + g)) k = x.F.wave n (J f + J g) k
      rw [hfg, hw, Pi.add_apply, hf, hg, Pi.zero_apply, add_zero]
  map_smul' a f := by
    let J := insertFrame F j c r x hn D hcone
    apply fockWave_ext x.F
    intro n
    have hw := (fockCoordinates x.F).wave_smul n a (J f)
    change x.F.wave n (a • J f) =ᵐ[volume] a • x.F.wave n (J f) at hw
    by_cases h : n = m + 2
    · subst n
      have h' := frameWave_congr_ae F j c r D hn hcone
        (Lp.stronglyMeasurable (a • f)).measurable
        ((Lp.stronglyMeasurable f).measurable.const_smul a)
        (Lp.coeFn_smul a f)
      rw [frameWave_smul] at h'
      filter_upwards [hw, slotWave F j c r D hn hcone x (a • f),
        slotWave F j c r D hn hcone x f, h'] with k hw haf hf hVal
      change x.F.wave (m + 2) (J (a • f)) k = x.F.wave (m + 2) (a • J f) k
      rw [haf, hw, Pi.smul_apply, hf]
      funext σ
      by_cases hσ : σ = vacancyScalarSpin (m + 2)
      · simp only [vacancyScalarSector, hσ, ite_true, Pi.smul_apply] at hVal ⊢
        exact hVal
      · simp only [vacancyScalarSector, hσ, ite_false, Pi.smul_apply, smul_zero]
    · filter_upwards [hw, slotOther F j c r D hn hcone x (a • f) n h,
        slotOther F j c r D hn hcone x f n h] with k hw haf hf
      change x.F.wave n (J (a • f)) k = x.F.wave n (a • J f) k
      rw [haf, hw, Pi.smul_apply, hf, Pi.zero_apply, smul_zero]

end QG.Scalar.Microscopic.RadialInsertion
