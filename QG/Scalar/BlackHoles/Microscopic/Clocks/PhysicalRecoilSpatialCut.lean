import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

/-! A spatial Fourier cut for fibre operators independent of position. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open QG.Recognition
open QG.Canonical.BH.IdleLaw (RecoilSpace RecoilTransform)
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalRecoilSpatialCut

open PhysicalRecoilMomentum (shift modulation fourier_shift)
open private shift_ae shift_preserving modulation_ae
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
open private lifted_action from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private memLp_two_iff eLpNorm_two_pow from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {H : Hilbert}

private def absSq (u : RecoilSpace H) (q : Four) : ℝ≥0∞ := ‖u q‖ₑ ^ (2 : ℕ)

private theorem absSq_measurable (u : RecoilSpace H) : Measurable (absSq u) :=
  (Lp.stronglyMeasurable u).enorm.pow_const _

private def absSqMeasure (u : RecoilSpace H) : Measure Four := volume.withDensity (absSq u)

private theorem absSqMeasure_finite (u : RecoilSpace H) : IsFiniteMeasure (absSqMeasure u) := by
  refine ⟨?_⟩
  rw [absSqMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (memLp_two_iff
    (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

private def spatialLaw (u : RecoilSpace H) : Measure Space3 := (absSqMeasure u).map Prod.snd

private theorem spatialLaw_finite (u : RecoilSpace H) : IsFiniteMeasure (spatialLaw u) := by
  have : IsFiniteMeasure (absSqMeasure u) := absSqMeasure_finite u
  exact Measure.isFiniteMeasure_map _ _

private theorem mask_power (u : RecoilSpace H) {a : Space3 → ℂ} (ha : Measurable a) :
    (∫⁻ q : Four, ‖a q.2 • u q‖ₑ ^ (2 : ℕ)) =
      ∫⁻ p, ‖a p‖ₑ ^ (2 : ℕ) ∂spatialLaw u := by
  rw [spatialLaw, lintegral_map (ha.enorm.pow_const _) measurable_snd, absSqMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (absSq_measurable u) (g := fun q => ‖a q.2‖ₑ ^ (2 : ℕ))
      ((ha.comp measurable_snd).enorm.pow_const _)]
  apply lintegral_congr
  intro q
  simp only [Pi.mul_apply, absSq, enorm_smul, mul_pow, mul_comm]

private theorem mask_mem (u : RecoilSpace H) {μ : Measure Space3} (hμ : spatialLaw u ≤ μ)
    (a : Lp ℂ 2 μ) : MemLp (fun q : Four => a q.2 • u q) 2 volume := by
  apply (memLp_two_iff
    (((Lp.stronglyMeasurable a).measurable.comp measurable_snd).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u))).mpr
  change (∫⁻ q : Four, ‖a q.2 • u q‖ₑ ^ (2 : ℕ)) < ∞
  rw [mask_power u (Lp.stronglyMeasurable a).measurable]
  exact (lintegral_mono' hμ le_rfl).trans_lt
    ((memLp_two_iff (Lp.aestronglyMeasurable a)).mp (Lp.memLp a))

private def maskValue (u : RecoilSpace H) {μ : Measure Space3} (hμ : spatialLaw u ≤ μ)
    (a : Lp ℂ 2 μ) :=
  (mask_mem u hμ a).toLp (fun q : Four => a q.2 • u q)

private theorem spatial_ae (u : RecoilSpace H) {μ : Measure Space3} (hμ : spatialLaw u ≤ μ)
    {a b : Space3 → ℂ} (ha : Measurable a) (hb : Measurable b) (h : a =ᵐ[μ] b) :
    ∀ᵐ q ∂(volume : Measure Four), a q.2 • u q = b q.2 • u q := by
  have h₁ := h.filter_mono (ae_mono hμ)
  have h₂ : ∀ᵐ q ∂absSqMeasure u, a q.2 = b q.2 :=
    (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun ha hb)).mp h₁
  filter_upwards [(ae_withDensity_iff (absSq_measurable u)).mp h₂] with q hq
  by_cases hu : u q = 0
  · simp [hu]
  · rw [hq (by simp [absSq, hu])]

private theorem maskValue_ae (u : RecoilSpace H) {μ : Measure Space3} (hμ : spatialLaw u ≤ μ)
    (a : Lp ℂ 2 μ) :
    maskValue u hμ a =ᵐ[volume] fun q : Four => a q.2 • u q :=
  (mask_mem u hμ a).coeFn_toLp

private def maskCLM (u : RecoilSpace H) {μ : Measure Space3} (hμ : spatialLaw u ≤ μ) :
    Lp ℂ 2 μ →L[ℂ] RecoilSpace H :=
  LinearMap.mkContinuous {
    toFun := maskValue u hμ
    map_add' := fun a b => by
      apply Lp.ext
      have h := spatial_ae u hμ (Lp.stronglyMeasurable (a+b)).measurable (by fun_prop)
        (Lp.coeFn_add a b)
      filter_upwards [maskValue_ae u hμ (a+b), maskValue_ae u hμ a, maskValue_ae u hμ b, h,
        Lp.coeFn_add (maskValue u hμ a) (maskValue u hμ b)] with q h₀ h₁ h₂ h₃ h₄
      rw [h₀, h₃, h₄, Pi.add_apply, Pi.add_apply, h₁, h₂, add_smul]
    map_smul' := fun t a => by
      apply Lp.ext
      have h := spatial_ae u hμ (Lp.stronglyMeasurable (t • a)).measurable (by fun_prop)
        (Lp.coeFn_smul t a)
      filter_upwards [maskValue_ae u hμ (t • a), maskValue_ae u hμ a, h,
        Lp.coeFn_smul t (maskValue u hμ a)] with q h₀ h₁ h₂ h₃
      rw [h₀, h₂, RingHom.id_apply, h₃, Pi.smul_apply, Pi.smul_apply, h₁, smul_assoc] }
    1 fun a => by
      have h : ‖maskValue u hμ a‖ₑ ^ (2 : ℕ) ≤ ‖a‖ₑ ^ (2 : ℕ) := by
        rw [maskValue, Lp.enorm_toLp, eLpNorm_two_pow (mask_mem u hμ a).aestronglyMeasurable,
          mask_power u (Lp.stronglyMeasurable a).measurable, Lp.enorm_def,
          eLpNorm_two_pow (Lp.aestronglyMeasurable a)]
        exact lintegral_mono' hμ le_rfl
      change ‖maskValue u hμ a‖ ≤ 1 * ‖a‖
      simpa only [one_mul, ENNReal.toReal_pow, toReal_enorm,
        pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)]
        using ENNReal.toReal_mono (by finiteness) h

private theorem maskCLM_rep (u : RecoilSpace H) {μ : Measure Space3} (hμ : spatialLaw u ≤ μ)
    {a : Space3 → ℂ} (ha : Measurable a) (hMem : MemLp a 2 μ) :
    maskCLM u hμ (sqRep μ a) =ᵐ[volume] fun q : Four => a q.2 • u q :=
  (maskValue_ae u hμ _).trans
    (spatial_ae u hμ (Lp.stronglyMeasurable (sqRep μ a)).measurable ha (sqCoe hMem))

private def character (X p : Space3) : ℂ := cis ⟪p,X⟫_ℝ

private theorem character_bb (X : Space3) : IsBoundedBorel (character X) :=
  ⟨by unfold character cis; fun_prop, 1, fun _ => (Complex.norm_exp_I_mul_ofReal _).le⟩

private theorem character_total (μ : Measure Space3) [IsFiniteMeasure μ] :
    Total (fun X => sqRep μ (character X)) := by
  apply determiningTotal character_bb
  · intro X
    refine ⟨-X, ?_⟩
    ext p
    simp [character, cis, inner_neg_right, ← Complex.exp_conj, map_mul]
  · intro ρ ν _ _ h
    apply Measure.ext_of_charFun
    funext X
    simpa only [charFun_apply, character, cis, mul_comm Complex.I] using h X

private theorem maskCLM_character (u : RecoilSpace H) {μ : Measure Space3} [IsFiniteMeasure μ]
    (hμ : spatialLaw u ≤ μ) (X : Space3) :
    maskCLM u hμ (sqRep μ (character X)) = modulation X u := by
  apply Lp.ext
  exact (maskCLM_rep u hμ (character_bb X).1 (bbLp μ (character_bb X))).trans (modulation_ae X u).symm

/-- An operator commuting with all spatial characters preserves every
measurable spatial Fourier cut. -/
theorem modulation_preserves_support (K : RecoilSpace H →L[ℂ] RecoilSpace H)
    (hK : ∀ X, Commute K (modulation X)) (u : RecoilSpace H)
    {A : Set Space3} (hA : MeasurableSet A)
    (h : ∀ᵐ q ∂(volume : Measure Four), q.2 ∉ A → u q = 0) :
    ∀ᵐ q ∂(volume : Measure Four), q.2 ∉ A → K u q = 0 := by
  let μ := spatialLaw u + spatialLaw (K u)
  have : IsFiniteMeasure (spatialLaw u) := spatialLaw_finite u
  have : IsFiniteMeasure (spatialLaw (K u)) := spatialLaw_finite (K u)
  have h₁ : spatialLaw u ≤ μ := Measure.le_add_right le_rfl
  have h₂ : spatialLaw (K u) ≤ μ := Measure.le_add_left le_rfl
  have hJ : K.comp (maskCLM u h₁) = maskCLM (K u) h₂ := by
    apply onTotal (character_total μ)
    intro X
    rw [ContinuousLinearMap.comp_apply, maskCLM_character, maskCLM_character]
    exact DFunLike.congr_fun (hK X).eq u
  let a := ind Aᶜ
  have ha := indBB hA.compl
  have hZero : maskCLM u h₁ (sqRep μ a) = 0 := by
    apply Lp.ext
    filter_upwards [maskCLM_rep u h₁ ha.1 (bbLp μ ha), h, Lp.coeFn_zero H.E 2 (volume : Measure Four)] with q hRep hOut hz
    rw [hRep, hz, Pi.zero_apply]
    by_cases hIn : q.2 ∈ A
    · simp [ind, hIn]
    · simp [hOut hIn]
  have hKZero : maskCLM (K u) h₂ (sqRep μ a) = 0 := by
    rw [← hJ, ContinuousLinearMap.comp_apply, hZero, map_zero]
  filter_upwards [maskCLM_rep (K u) h₂ ha.1 (bbLp μ ha), Lp.coeFn_zero H.E 2 (volume : Measure Four)] with q hRep hZeroq hOut
  rw [hKZero, hZeroq, Pi.zero_apply] at hRep
  simpa [a, ind, hOut] using hRep.symm

/-- Commutation with position shifts suffices for an operator to preserve
an exact spatial cut under the original recoil Fourier transform. -/
theorem fourier_preserves_support (T : RecoilTransform H)
    (L : RecoilSpace H →L[ℂ] RecoilSpace H)
    (hL : ∀ X, Commute L (shift X).toContinuousLinearMap) (u : RecoilSpace H)
    {A : Set Space3} (hA : MeasurableSet A)
    (h : ∀ᵐ q ∂(volume : Measure Four), q.2 ∉ A → T.fourier u q = 0) :
    ∀ᵐ q ∂(volume : Measure Four), q.2 ∉ A → T.fourier (L u) q = 0 := by
  let F := T.fourier.toContinuousLinearEquiv
  let K := F.toContinuousLinearMap.comp (L.comp F.symm.toContinuousLinearMap)
  have hK (X : Space3) : Commute K (modulation X) := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := T.fourier.surjective y
    change T.fourier (L (T.fourier.symm (modulation X (T.fourier v)))) =
      modulation X (T.fourier (L (T.fourier.symm (T.fourier v))))
    rw [← fourier_shift, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      ← fourier_shift]
    exact congrArg T.fourier (DFunLike.congr_fun (hL X).eq v)
  have hResult := modulation_preserves_support K hK (T.fourier u) hA h
  have hValue : K (T.fourier u) = T.fourier (L u) := by
    change T.fourier (L (T.fourier.symm (T.fourier u))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hValue] at hResult
  exact hResult

private theorem positionMem (C : ℝ) (A : ℝ → Op H)
    (hn : ∀ t, ‖A t‖ ≤ C) (hm : ∀ v, StronglyMeasurable (fun t => A t v))
    (u : RecoilSpace H) : MemLp (fun q : Four => A q.1 (u q)) 2 volume := by
  apply (Lp.memLp u).const_smul C |>.of_le
  · exact lifted_action (T := fun v t => A t v) (fun _ => ContinuousLinearMap.continuous _) hm
      measurable_fst (Lp.aestronglyMeasurable u)
  · exact ae_of_all _ fun q => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ((norm_nonneg _).trans (hn q.1))]
      exact ((A q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hn q.1) (norm_nonneg _))

private def positionValue (C : ℝ) (A : ℝ → Op H)
    (hn : ∀ t, ‖A t‖ ≤ C) (hm : ∀ v, StronglyMeasurable (fun t => A t v))
    (u : RecoilSpace H) : RecoilSpace H :=
  (positionMem C A hn hm u).toLp (fun q : Four => A q.1 (u q))

private theorem positionValue_ae (C : ℝ) (A : ℝ → Op H)
    (hn : ∀ t, ‖A t‖ ≤ C) (hm : ∀ v, StronglyMeasurable (fun t => A t v))
    (u : RecoilSpace H) :
    positionValue C A hn hm u =ᵐ[volume] fun q : Four => A q.1 (u q) :=
  (positionMem C A hn hm u).coeFn_toLp

/-- A uniformly bounded fibre map depending only on time lifts to the
original position L² class. -/
def timeFibre (C : ℝ) (A : ℝ → Op H)
    (hn : ∀ t, ‖A t‖ ≤ C) (hm : ∀ v, StronglyMeasurable (fun t => A t v)) :
    RecoilSpace H →L[ℂ] RecoilSpace H :=
  LinearMap.mkContinuous {
    toFun := positionValue C A hn hm
    map_add' := fun u v => by
      apply Lp.ext
      filter_upwards [positionValue_ae C A hn hm (u+v), positionValue_ae C A hn hm u,
        positionValue_ae C A hn hm v, Lp.coeFn_add u v,
        Lp.coeFn_add (positionValue C A hn hm u) (positionValue C A hn hm v)]
        with q h₀ h₁ h₂ hSum hOut
      rw [h₀, hOut, Pi.add_apply, h₁, h₂, hSum, Pi.add_apply, map_add]
    map_smul' := fun t u => by
      apply Lp.ext
      filter_upwards [positionValue_ae C A hn hm (t • u), positionValue_ae C A hn hm u,
        Lp.coeFn_smul t u, Lp.coeFn_smul t (positionValue C A hn hm u)]
        with q h₀ h₁ hScale hOut
      rw [h₀, RingHom.id_apply, hOut, Pi.smul_apply, h₁, hScale, Pi.smul_apply, map_smul] }
    C fun u => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [positionValue_ae C A hn hm u] with q hq
      change ‖positionValue C A hn hm u q‖ ≤ C * ‖u q‖
      rw [hq]
      exact ((A q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hn q.1) (norm_nonneg _))

theorem timeFibre_ae (C : ℝ) (A : ℝ → Op H)
    (hn : ∀ t, ‖A t‖ ≤ C) (hm : ∀ v, StronglyMeasurable (fun t => A t v))
    (u : RecoilSpace H) :
    timeFibre C A hn hm u =ᵐ[volume] fun q : Four => A q.1 (u q) :=
  positionValue_ae C A hn hm u

private theorem timeFibre_commute_shift (C : ℝ) (A : ℝ → Op H)
    (hn : ∀ t, ‖A t‖ ≤ C) (hm : ∀ v, StronglyMeasurable (fun t => A t v)) (X : Space3) :
    Commute (timeFibre C A hn hm) (shift X).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [timeFibre_ae C A hn hm (shift X u), shift_ae X (timeFibre C A hn hm u),
    shift_ae X u, (shift_preserving X).quasiMeasurePreserving.ae (timeFibre_ae C A hn hm u)]
    with q h₁ h₂ h₃ h₄
  change timeFibre C A hn hm (shift X u) q = shift X (timeFibre C A hn hm u) q
  rw [h₁, h₂, h₃, h₄, Prod.fst_add, add_zero]

/-- Time-dependent fibre operators preserve the exact spatial Fourier
support on the original product coordinates. -/
theorem timeFibre_fourier_support (T : RecoilTransform H) (C : ℝ) (A : ℝ → Op H)
    (hn : ∀ t, ‖A t‖ ≤ C) (hm : ∀ v, StronglyMeasurable (fun t => A t v))
    (u : RecoilSpace H) {S : Set Space3} (hS : MeasurableSet S)
    (h : ∀ᵐ q ∂(volume : Measure Four), q.2 ∉ S → T.fourier u q = 0) :
    ∀ᵐ q ∂(volume : Measure Four), q.2 ∉ S → T.fourier (timeFibre C A hn hm u) q = 0 :=
  fourier_preserves_support T (timeFibre C A hn hm) (timeFibre_commute_shift C A hn hm) u hS h

end QG.Scalar.Microscopic.PhysicalRecoilSpatialCut
