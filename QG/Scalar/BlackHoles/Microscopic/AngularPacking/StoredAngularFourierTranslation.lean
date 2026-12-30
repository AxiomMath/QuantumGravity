import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFourierTail
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

/-! The common body translation in the stored angular exterior estimate. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Scalar.Binding
open QG.ScalarModel.BH.IdleLaw hiding positionWave
open QG.ScalarModel.BH hiding count exterior
open scoped Classical ContDiff FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Microscopic.StoredAngularFourierTranslation

open QG.Canonical.RadialDelay (Position)
open StoredAngularFourierMoment
open StoredAngularFourierTail (radiusScale)
open StoredAngularEnvelopeJets (envelope)
open StoredAngularProfiles (wave wave_smooth wave_compact)
open StoredAngularUniformCut (fixedWeights_smooth)
open StoredPartnerColumns (count)
open private toShell from QG.Canonical.RadialDelay
open private chart from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFourierMoment
open private radiusScale_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFourierTail
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

private def commonShift (n : ℕ) (y : Space3) : Position n :=
  (chart n).symm (fun _ => (2*Real.pi)⁻¹ • y)

private theorem toShell_commonShift {n : ℕ} (y : Space3) (p : Position n) (i : Fin n) :
    toShell (p - commonShift n y) i = toShell p i - (2*Real.pi)⁻¹ • y := by
  change chart n (p - commonShift n y) i = chart n p i - _
  rw [map_sub, commonShift, (chart n).apply_symm_apply]
  rfl

private theorem position_inner_sum {n : ℕ} (z p : Position n) :
    ⟪z,p⟫_ℝ = ∑ i : Fin n, ⟪toShell z i,toShell p i⟫_ℝ := by
  simp only [PiLp.inner_apply, toShell]
  exact Fintype.sum_prod_type _

private theorem shift_phase {n : ℕ} (y : Space3) (k : Position n) :
    2*Real.pi * ⟪k, commonShift n y⟫_ℝ = ⟪y, ∑ i : Fin n, toShell k i⟫_ℝ := by
  have h (i : Fin n) : toShell (commonShift n y) i = (2*Real.pi)⁻¹ • y := by
    change chart n (commonShift n y) i = _
    simp [commonShift]
  rw [position_inner_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, real_inner_smul_right, real_inner_comm, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul]

private def phased {n : ℕ} (y : Space3) (f : Shell n → ℂ) : Shell n → ℂ :=
  fun k => cis (-⟪y, ∑ i, k i⟫_ℝ) * f k

private theorem phased_smooth {n : ℕ} (y : Space3) {f : Shell n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (phased y f) := by
  have hsum : ContDiff ℝ ∞ (fun k : Shell n => ∑ i, k i) :=
    ContDiff.sum fun i _ => contDiff_apply ℝ Space3 i
  have hInner := ((contDiff_const (c := y)).inner ℝ hsum).neg
  exact (Complex.contDiff_exp.comp ((contDiff_const (c := Complex.I)).mul
    (Complex.ofRealCLM.contDiff.comp hInner))).mul hf

private theorem phased_position {n : ℕ} (y : Space3) (f : Shell n → ℂ) (p : Position n) :
    positionWave (phased y f) p = positionWave f (p - commonShift n y) := by
  simp only [positionWave, Real.fourierInv_eq', smul_eq_mul, Function.comp_apply, phased, cis]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_right, mul_sub, shift_phase,
    Complex.ofReal_sub, Complex.ofReal_neg]
  ring_nf

private theorem translation_phase (c : Constants) {n : ℕ} (y : Space3) (k : Shell n) :
    character c.hbar (0,y) (freeTotal c.hbar k) = cis (-⟪y, ∑ i, k i⟫_ℝ) := by
  rw [character, QG.Boson.freeTotal_space, zero_mul, zero_sub,
    ← Finset.smul_sum, real_inner_smul_right, neg_div,
    mul_div_cancel_left₀ _ c.quantum.ne']
  rfl

private theorem translate_position_ae {c : Constants} (x : Realized c) {n : ℕ} (σ : Spins n)
    (v : x.H.E) (X : Space3) {f : Shell n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hv : (fun k => x.F.wave n v k σ) =ᵐ[volume] f) :
    ⇑(positionRead x σ (SpatialInput.translate x X v)) =ᵐ[volume]
      fun p => positionWave f (p - commonShift n (c.length • X)) := by
  let y := c.length • X
  have hrep : (fun k => x.F.wave n (SpatialInput.translate x X v) k σ) =ᵐ[volume] phased y f := by
    filter_upwards [wave_bounded x (QG.Recognition.charBB c.hbar (0,y)) n v, hv] with k hk hkv
    have h := congrFun hk σ
    change x.F.wave n (SpatialInput.translate x X v) k σ =
      character c.hbar (0,y) (freeTotal c.hbar k) * x.F.wave n v k σ at h
    rw [h, hkv, translation_phase, phased]
  exact (positionRead_ae x σ _ (phased_smooth y hf) hc.mul_left hrep).mono
    fun p h => h.trans (phased_position y f p)

/-- The actual spatial translation consumes at most half the collar
when its common displacement is at most half the physical radius. -/
theorem translate_exterior_le {c : Constants} (x : Realized c) {n : ℕ} (σ : Spins n)
    (v : x.H.E) (X : Space3) {f : Shell n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hv : (fun k => x.F.wave n v k σ) =ᵐ[volume] f)
    {R : ℝ} (hX : radiusScale c * ‖X‖ ≤ R/2) :
    (∫ p in exterior R, ‖positionRead x σ (SpatialInput.translate x X v) p‖^2) ≤
      ∫ p in exterior (R/2), ‖positionRead x σ v p‖^2 := by
  let y := c.length • X
  let d := commonShift n y
  let W (p : Position n) := ‖positionWave f p‖^2
  have h₀ := positionRead_ae x σ v hf hc hv
  have h₁ := translate_position_ae x σ v X hf hc hv
  have hI₁ : (∫ p in exterior R, ‖positionRead x σ (SpatialInput.translate x X v) p‖^2) =
      ∫ p in exterior R, W (p-d) :=
    setIntegral_congr_ae (exterior_measurable _) (h₁.mono fun p h _ => by simp only [h, W, d, y])
  have hI₀ : (∫ p in exterior (R/2), ‖positionRead x σ v p‖^2) =
      ∫ p in exterior (R/2), W p :=
    setIntegral_congr_ae (exterior_measurable _) (h₀.mono fun p h _ => by simp only [h, W])
  rw [hI₁, hI₀]
  have hW : Integrable W := ((Lp.memLp (positionRead x σ v)).integrable_norm_pow (by decide)).congr
    (h₀.mono fun p h => by simp [W, h])
  have hDisplacement : ‖(2*Real.pi)⁻¹ • y‖ ≤ R/2 := by
    refine le_trans (le_of_eq ?_) hX
    dsimp only [y]
    rw [smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
        (StoredPolygonCoordinates.length_pos c)), radiusScale, div_eq_mul_inv, mul_comm c.length]
  have hSubset (p : Position n) (hp : p ∈ exterior R) : p-d ∈ exterior (R/2) := by
    obtain ⟨i, hi⟩ := hp
    refine ⟨i, ?_⟩
    have hTri := norm_add_le (toShell (p-d) i) ((2*Real.pi)⁻¹ • y)
    dsimp only [d] at hTri
    rw [toShell_commonShift, sub_add_cancel] at hTri
    dsimp only [d]
    rw [toShell_commonShift]
    linarith only [hi, hTri, hDisplacement]
  rw [← integral_indicator (exterior_measurable R), ← integral_indicator (exterior_measurable (R/2))]
  calc
    _ ≤ ∫ p, (exterior (R/2)).indicator W (p-d) := by
      apply integral_mono ((hW.comp_sub_right d).indicator (exterior_measurable R))
        ((hW.indicator (exterior_measurable (R/2))).comp_sub_right d)
      intro p
      dsimp only
      by_cases hp : p ∈ exterior R
      · rw [indicator_of_mem hp, indicator_of_mem (hSubset p hp)]
      · rw [indicator_of_notMem hp]
        exact indicator_nonneg (fun z _ => sq_nonneg ‖positionWave f z‖) _
    _ = _ := integral_sub_right_eq_self _ d

private theorem common_displacement_small (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℝ in atTop, ∀ s : IdleLaw.Setting, threshold s ≤ m →
      (r s.1)^(1/4 : ℝ) ≤ η*m/2 := by
  have hp : 0 < (13/18 : ℝ) := by norm_num
  filter_upwards [(tendsto_rpow_atTop hp).eventually_ge_atTop (2/η),
    eventually_gt_atTop (0 : ℝ)] with m hlarge hm s ht
  have hr : 0 < r s.1 := by unfold r; positivity
  have hA := Real.rpow_le_rpow (Real.rpow_nonneg hr.le (9/10 : ℝ)) ht
    (by norm_num : (0:ℝ) ≤ 5/18)
  rw [← Real.rpow_mul hr.le,
    show (9/10:ℝ)*(5/18) = 1/4 by norm_num] at hA
  calc
    _ ≤ m^(5/18 : ℝ) := hA
    _ = m^(1-(13/18) : ℝ) := by norm_num
    _ = m / m^(13/18 : ℝ) := by rw [Real.rpow_sub hm, Real.rpow_one]
    _ ≤ m/(2/η) := div_le_div_of_nonneg_left hm.le (by positivity) hlarge
    _ = η*m/2 := by field_simp

/-- The original translated installed partner columns have rapid squared
exterior mass, simultaneously for every shift of size at most r^(1/4).
The mass threshold depends on the fixed collar fraction. -/
theorem install_translated_exterior_rapid (c : Constants) (C η τ N : ℝ)
    (hη : 0 < η) (hτ : 0 < τ) (hτ' : τ ≤ 7/36) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ m : ℝ in atTop,
      ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
        {μ : Measure Mat3} (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ),
        uniformFrames μ → ∀ (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m),
        threshold s ≤ m → ∃ v : D.Index → x.H.E,
          PartnerFrame.Carries D x v ∧ ∀ j,
            BodyPlacement.Partner x s P.d.partner m τ C (v j) ∧
            x.F.wave (count j.2.2) (v j) =ᵐ[volume]
              vacancyScalarSector (wave D (envelope (τ := τ) P hp hd hm j.2.2).envelope (j.1,j.2.1)) ∧
            ∀ X : Space3, ‖X‖ ≤ (r s.1)^(1/4 : ℝ) →
              (∫ p in exterior (radiusScale c * η * m), ‖positionRead x
                (vacancyScalarSpin (count j.2.2)) (SpatialInput.translate x X (v j)) p‖^2) ≤
                K*m^(-N) := by
  obtain ⟨K, hK, hI⟩ := StoredAngularFourierTail.install_exterior_rapid c C (η/2) τ N (half_pos hη) hτ hτ'
  refine ⟨K, hK, ?_⟩
  filter_upwards [common_displacement_small η hη] with m hsmall
  intro x w f J F B s μ P D hμ hp hd hm ht
  obtain ⟨v, hCarries, hV⟩ := hI P D hμ hp hd hm ht
  refine ⟨v, hCarries, fun j => ⟨(hV j).1, (hV j).2.1, ?_⟩⟩
  intro X hX
  let U := (envelope (τ := τ) P hp hd hm j.2.2).envelope
  let W := wave D U (j.1,j.2.1)
  have hshift : radiusScale c * ‖X‖ ≤ (radiusScale c * η * m)/2 := by
    calc
      _ ≤ radiusScale c * (η*m/2) :=
        mul_le_mul_of_nonneg_left (hX.trans (hsmall s ht)) (radiusScale_pos c).le
      _ = _ := by ring
  have hTail := translate_exterior_le x (vacancyScalarSpin (count j.2.2)) (v j) X
    (wave_smooth D U (fixedWeights_smooth j.2.2) (j.1,j.2.1)) (wave_compact D U (j.1,j.2.1))
    ((hV j).2.1.mono fun k hk => by
      change x.F.wave _ (v j) k _ = W k
      rw [hk]
      simp [vacancyScalarSector, W, U]) hshift
  rw [show radiusScale c * η * m / 2 = radiusScale c * (η/2) * m by ring] at hTail
  exact hTail.trans (hV j).2.2

end QG.Scalar.Microscopic.StoredAngularFourierTranslation
