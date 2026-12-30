import QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion
import QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import QG.Recognition.Fourier

/-! Spatial translation covariance of a labelled transfer determines its sharp momentum cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Recognition Scattering RegisteredSpeciesMotion
open private spinMatrix from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private memLp_two_iff eLpNorm_two_pow from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
open private hardMomentumEvent_measurable from QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- Physical spatial total on the original labelled momenta and spins. -/
def groupSpatialTotal (c : Constants) {d : ℕ} (p : Modes d) : Space3 :=
  (freeTotal c.hbar p.1).2

theorem groupSpatialTotal_eq (c : Constants) {d : ℕ} (p : Modes d) :
    groupSpatialTotal c p = (total (c.hbar • p.1)).2 := by
  simp only [groupSpatialTotal, freeTotal_space, total, Prod.snd_sum, nullVec, Pi.smul_apply]

private theorem groupSpatialTotal_measurable (c : Constants) (d : ℕ) :
    Measurable (groupSpatialTotal c (d := d)) :=
  ((ShellObservable.charge c.hbar).measurable d).snd.comp measurable_fst

/-- The full physical momentum event in a labelled sector. -/
def groupSpatialEvent (c : Constants) (d : ℕ) (B : Set Space3) : Set (Modes d) :=
  groupSpatialTotal c ⁻¹' B

theorem groupSpatialEvent_measurable (c : Constants) (d : ℕ) {B : Set Space3} (hB : MeasurableSet B) :
    MeasurableSet (groupSpatialEvent c d B) :=
  hB.preimage (groupSpatialTotal_measurable c d)

/-- The sharp physical momentum cut on `dm d`. -/
abbrev groupSpatialCut (c : Constants) (d : ℕ) {B : Set Space3} (hB : MeasurableSet B) :
    Lp ℂ 2 (dm d) →L[ℂ] Lp ℂ 2 (dm d) :=
  hardMomentumCut hB c.hbar d

private def spatialCharacter (c : Constants) (y p : Space3) : ℂ :=
  character c.hbar (0, y) (0, p)

private theorem spatialCharacter_borel (c : Constants) (y : Space3) :
    IsBoundedBorel (spatialCharacter c y) := by
  obtain ⟨hm, C, hC⟩ := charBB c.hbar (0, y)
  exact ⟨hm.comp (measurable_const.prodMk measurable_id), C, fun z => hC (0, z)⟩

private theorem spatialCharacter_determines (c : Constants) : Determines (spatialCharacter c) := by
  intro μ ν _ _ h
  let i : Space3 → Four := fun p => (0, p)
  have hi : Measurable i := measurable_const.prodMk measurable_id
  have he : Measure.map i μ = Measure.map i ν := by
    apply charDetermines c.quantum
    intro y
    rw [integral_map hi.aemeasurable (charBB c.hbar y).1.aestronglyMeasurable,
      integral_map hi.aemeasurable (charBB c.hbar y).1.aestronglyMeasurable]
    simpa [i, spatialCharacter, character] using h y.2
  have hh := congrArg (Measure.map (Prod.snd : Four → Space3)) he
  rwa [Measure.map_map measurable_snd hi, Measure.map_map measurable_snd hi, show Prod.snd ∘ i = id from rfl,
    Measure.map_id, Measure.map_id] at hh

private theorem spatialCharacter_total (c : Constants) (μ : Measure Space3) [IsFiniteMeasure μ] :
    Total (fun y => sqRep μ (spatialCharacter c y)) := by
  refine determiningTotal (spatialCharacter_borel c) (fun y => ⟨-y, ?_⟩)
    (spatialCharacter_determines c) μ
  funext p
  have hNeg : (-(0, y) : Four) = (0, -y) := Prod.ext neg_zero rfl
  simpa only [spatialCharacter, hNeg, Pi.star_apply] using congrFun (charNeg c.hbar (0, y)) (0, p)

private theorem spatial_modeRead_iff (c : Constants) (y : Space3) {d : ℕ}
    (u v : Lp ℂ 2 (dm d)) :
    ModeRead (.spatial y) c u v ↔
      ⇑v =ᵐ[dm d] fun p => spatialCharacter c y (groupSpatialTotal c p) • u p := by
  let f (p : Modes d) := spatialCharacter c y (groupSpatialTotal c p) • u p
  have hf : Measurable f :=
    ((spatialCharacter_borel c y).1.comp (groupSpatialTotal_measurable c d)).smul
      (Lp.stronglyMeasurable u).measurable
  have hShell (k : Shell d) : (RadialMotion.spatial y).shell d k = k := by
    funext i
    rfl
  have hSum (k : Shell d) (a : Spins d) :
      (∑ b : Spins d,
        spinMatrix (.spatial y) c (c.hbar • k) a b *
          (RadialMotion.spatial y).scalar (u (k, b))) = f (k, a) := by
    simp [spinMatrix, RadialMotion.scalar, ite_mul, f, smul_eq_mul,
      spatialCharacter, groupSpatialTotal_eq, character]
  change ModeRead (.spatial y) c u v ↔ ∀ᵐ p ∂volume.prod (Measure.count : Measure (Spins d)), v p = f p
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable hf)]
  unfold ModeRead
  simp_rw [hShell, hSum, Measure.ae_count_iff]

variable {d : ℕ}

private def modeAbsSq (u : Lp ℂ 2 (dm d)) (p : Modes d) : ℝ≥0∞ := ‖u p‖ₑ ^ (2 : ℕ)

private theorem modeAbsSq_measurable (u : Lp ℂ 2 (dm d)) : Measurable (modeAbsSq u) :=
  (Lp.stronglyMeasurable u).enorm.pow_const _

private def modeSpatialLaw (c : Constants) (u : Lp ℂ 2 (dm d)) : Measure Space3 :=
  ((dm d).withDensity (modeAbsSq u)).map (groupSpatialTotal c)

private theorem modeSpatialLaw_finite (c : Constants) (u : Lp ℂ 2 (dm d)) :
    IsFiniteMeasure (modeSpatialLaw c u) := by
  have : IsFiniteMeasure ((dm d).withDensity (modeAbsSq u)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (memLp_two_iff (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  exact Measure.isFiniteMeasure_map _ _

private theorem spatialMask_power (c : Constants) (u : Lp ℂ 2 (dm d))
    {a : Space3 → ℂ} (ha : Measurable a) :
    (∫⁻ p, ‖a (groupSpatialTotal c p) • u p‖ₑ ^ (2 : ℕ) ∂dm d) =
      ∫⁻ q, ‖a q‖ₑ ^ (2 : ℕ) ∂modeSpatialLaw c u := by
  rw [modeSpatialLaw, lintegral_map (ha.enorm.pow_const _) (groupSpatialTotal_measurable c d),
    lintegral_withDensity_eq_lintegral_mul _ (modeAbsSq_measurable u)
      (g := fun p => ‖a (groupSpatialTotal c p)‖ₑ ^ (2 : ℕ))
      ((ha.comp (groupSpatialTotal_measurable c d)).enorm.pow_const _)]
  apply lintegral_congr
  intro p
  simp only [Pi.mul_apply, modeAbsSq, enorm_smul, mul_pow, mul_comm]

private theorem spatialMask_mem (c : Constants) (u : Lp ℂ 2 (dm d)) {μ : Measure Space3}
    (hμ : modeSpatialLaw c u ≤ μ) (a : Lp ℂ 2 μ) :
    MemLp (fun p => a (groupSpatialTotal c p) • u p) 2 (dm d) := by
  apply (memLp_two_iff (((Lp.stronglyMeasurable a).measurable.comp
    (groupSpatialTotal_measurable c d)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))).mpr
  change (∫⁻ p, ‖a (groupSpatialTotal c p) • u p‖ₑ ^ (2 : ℕ) ∂dm d) < ∞
  rw [spatialMask_power c u (Lp.stronglyMeasurable a).measurable]
  exact (lintegral_mono' hμ le_rfl).trans_lt
    ((memLp_two_iff (Lp.aestronglyMeasurable a)).mp (Lp.memLp a))

private theorem spatialMask_congr (c : Constants) (u : Lp ℂ 2 (dm d)) {μ : Measure Space3}
    (hμ : modeSpatialLaw c u ≤ μ) {a b : Space3 → ℂ}
    (ha : Measurable a) (hb : Measurable b) (h : a =ᵐ[μ] b) :
    ∀ᵐ p ∂dm d, a (groupSpatialTotal c p) • u p = b (groupSpatialTotal c p) • u p := by
  have hMap := h.filter_mono (ae_mono hμ)
  have hWeight : ∀ᵐ p ∂(dm d).withDensity (modeAbsSq u),
      a (groupSpatialTotal c p) = b (groupSpatialTotal c p) :=
    (ae_map_iff (groupSpatialTotal_measurable c d).aemeasurable (measurableSet_eq_fun ha hb)).mp hMap
  filter_upwards [(ae_withDensity_iff (modeAbsSq_measurable u)).mp hWeight] with p hp
  by_cases hu : u p = 0
  · simp [hu]
  · rw [hp (by simp [modeAbsSq, hu])]

private def spatialMask (c : Constants) (u : Lp ℂ 2 (dm d)) {μ : Measure Space3}
    (hμ : modeSpatialLaw c u ≤ μ) (a : Lp ℂ 2 μ) : Lp ℂ 2 (dm d) :=
  (spatialMask_mem c u hμ a).toLp _

private theorem spatialMask_ae (c : Constants) (u : Lp ℂ 2 (dm d)) {μ : Measure Space3}
    (hμ : modeSpatialLaw c u ≤ μ) (a : Lp ℂ 2 μ) :
    spatialMask c u hμ a =ᵐ[dm d] fun p => a (groupSpatialTotal c p) • u p :=
  (spatialMask_mem c u hμ a).coeFn_toLp

private def spatialMaskCLM (c : Constants) (u : Lp ℂ 2 (dm d)) {μ : Measure Space3}
    (hμ : modeSpatialLaw c u ≤ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (dm d) :=
  LinearMap.mkContinuous {
    toFun := spatialMask c u hμ
    map_add' := fun a b => by
      apply Lp.ext
      have h := spatialMask_congr c u hμ (Lp.stronglyMeasurable (a + b)).measurable
        (by fun_prop) (Lp.coeFn_add a b)
      filter_upwards [spatialMask_ae c u hμ (a + b), spatialMask_ae c u hμ a,
        spatialMask_ae c u hμ b, h, Lp.coeFn_add (spatialMask c u hμ a) (spatialMask c u hμ b)]
        with p h₀ h₁ h₂ h₃ h₄
      rw [h₀, h₃, h₄, Pi.add_apply, Pi.add_apply, h₁, h₂, add_smul]
    map_smul' := fun t a => by
      apply Lp.ext
      have h := spatialMask_congr c u hμ (Lp.stronglyMeasurable (t • a)).measurable
        (by fun_prop) (Lp.coeFn_smul t a)
      filter_upwards [spatialMask_ae c u hμ (t • a), spatialMask_ae c u hμ a, h,
        Lp.coeFn_smul t (spatialMask c u hμ a)] with p h₀ h₁ h₂ h₃
      rw [h₀, h₂, RingHom.id_apply, h₃, Pi.smul_apply, Pi.smul_apply, h₁, smul_assoc] }
    1 fun a => by
      have h : ‖spatialMask c u hμ a‖ₑ ^ (2 : ℕ) ≤ ‖a‖ₑ ^ (2 : ℕ) := by
        rw [spatialMask, Lp.enorm_toLp, eLpNorm_two_pow (spatialMask_mem c u hμ a).aestronglyMeasurable,
          spatialMask_power c u (Lp.stronglyMeasurable a).measurable, Lp.enorm_def,
          eLpNorm_two_pow (Lp.aestronglyMeasurable a)]
        exact lintegral_mono' hμ le_rfl
      change ‖spatialMask c u hμ a‖ ≤ 1 * ‖a‖
      simpa only [one_mul, ENNReal.toReal_pow, toReal_enorm,
        pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)]
        using ENNReal.toReal_mono (by finiteness) h

private theorem spatialMaskCLM_rep (c : Constants) (u : Lp ℂ 2 (dm d)) {μ : Measure Space3}
    (hμ : modeSpatialLaw c u ≤ μ) {a : Space3 → ℂ} (ha : Measurable a) (hMem : MemLp a 2 μ) :
    spatialMaskCLM c u hμ (sqRep μ a) =ᵐ[dm d] fun p => a (groupSpatialTotal c p) • u p :=
  (spatialMask_ae c u hμ _).trans
    (spatialMask_congr c u hμ (Lp.stronglyMeasurable (sqRep μ a)).measurable ha (sqCoe hMem))

private theorem spatialMaskCLM_ind (c : Constants) (u : Lp ℂ 2 (dm d))
    {μ : Measure Space3} [IsFiniteMeasure μ] (hμ : modeSpatialLaw c u ≤ μ)
    {B : Set Space3} (hB : MeasurableSet B) :
    spatialMaskCLM c u hμ (sqRep μ (ind B)) = groupSpatialCut c d hB u := by
  apply Lp.ext
  filter_upwards [spatialMaskCLM_rep c u hμ (indBB hB).1 (bbLp μ (indBB hB)),
    hardModeCut_ae (hardMomentumEvent_measurable hB c.hbar d) u] with p h₁ h₂
  change (groupSpatialCut c d hB u) p = (groupSpatialEvent c d B).indicator u p at h₂
  rw [h₁, h₂]
  by_cases hp : groupSpatialTotal c p ∈ B
  · have hp' : p ∈ groupSpatialEvent c d B := hp
    rw [ind, indicator_of_mem hp, indicator_of_mem hp', Pi.one_apply, one_smul]
  · have hp' : p ∉ groupSpatialEvent c d B := hp
    rw [ind, indicator_of_notMem hp, indicator_of_notMem hp', zero_smul]

/-- Intertwining every spatial translation on the labelled sectors gives
intertwining of every measurable cut of their shared physical momentum. -/
theorem transferMotion_spatialCut (c : Constants) {r s : ℕ}
    (A : Lp ℂ 2 (dm r) →L[ℂ] Lp ℂ 2 (dm s))
    (hA : ∀ y, TransferMotion (.spatial y) c A) {B : Set Space3} (hB : MeasurableSet B)
    (u : Lp ℂ 2 (dm r)) :
    A (groupSpatialCut c r hB u) = groupSpatialCut c s hB (A u) := by
  let μ := modeSpatialLaw c u + modeSpatialLaw c (A u)
  have : IsFiniteMeasure (modeSpatialLaw c u) := modeSpatialLaw_finite c u
  have : IsFiniteMeasure (modeSpatialLaw c (A u)) := modeSpatialLaw_finite c (A u)
  have hIn : modeSpatialLaw c u ≤ μ := Measure.le_add_right le_rfl
  have hOut : modeSpatialLaw c (A u) ≤ μ := Measure.le_add_left le_rfl
  have h : A.comp (spatialMaskCLM c u hIn) = spatialMaskCLM c (A u) hOut := by
    apply onTotal (spatialCharacter_total c μ)
    intro y
    apply Lp.ext
    have hχ := spatialCharacter_borel c y
    have hMode := (spatial_modeRead_iff c y _ _).mpr
      (spatialMaskCLM_rep c u hIn hχ.1 (bbLp μ hχ))
    have hImage := (spatial_modeRead_iff c y _ _).mp (hA y hMode)
    exact hImage.trans (spatialMaskCLM_rep c (A u) hOut hχ.1 (bbLp μ hχ)).symm
  have hEval := DFunLike.congr_fun h (sqRep μ (ind B))
  simpa only [ContinuousLinearMap.comp_apply, spatialMaskCLM_ind c u hIn hB,
    spatialMaskCLM_ind c (A u) hOut hB] using hEval

/-- The adjoint intertwines the same momentum cut in the reverse direction. -/
theorem transferMotion_adjoint_spatialCut (c : Constants) {r s : ℕ}
    (A : Lp ℂ 2 (dm r) →L[ℂ] Lp ℂ 2 (dm s))
    (hA : ∀ y, TransferMotion (.spatial y) c A) {B : Set Space3} (hB : MeasurableSet B)
    (u : Lp ℂ 2 (dm s)) :
    A.adjoint (groupSpatialCut c s hB u) = groupSpatialCut c r hB (A.adjoint u) := by
  have h : A.comp (groupSpatialCut c r hB) = (groupSpatialCut c s hB).comp A :=
    ContinuousLinearMap.ext (transferMotion_spatialCut c A hA hB)
  have hAdj := congrArg ContinuousLinearMap.adjoint h
  have hSelf (j : ℕ) : (groupSpatialCut c j hB).adjoint = groupSpatialCut c j hB :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (hardModeCut_selfAdjoint (hardMomentumEvent_measurable hB c.hbar j))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hSelf, hSelf] at hAdj
  exact DFunLike.congr_fun hAdj.symm u


end QG.Scalar.Integration.RegisteredSplitting
