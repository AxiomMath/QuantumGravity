import QG.Scalar.Scattering.Collision.Mixed.MixedPacketChart
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredDeflection
import QG.Scalar.Scattering.Collision.Angular.MixedChartEvolution
import QG.Scalar.Scattering.Collision.Mixed.MixedTestValidity

/-! Admissibility, mass support, and the rest section of the subleading scalar packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.LogMass
open private narrowBand narrowBand_bounds narrowBand_zero
  from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredDeflection

private theorem measurable_scalarTest {m δ : ℝ} {u : Angle → ℂ} (hu : Continuous u)
    (i : Spins 2) : Measurable (fun q : Shell 2 => scalarTest m δ u q i) := by
  classical
  have htotal : Measurable (total (n := 2)) := by
    unfold total nullVec
    fun_prop
  have hweight : Measurable (restWeight m δ) := by
    unfold restWeight
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  by_cases hi : ScalarModel.allScalar i
  · simp only [scalarTest, ite_eq_left hi]
    exact (Complex.continuous_ofReal.measurable.comp (hweight.comp htotal)).mul
      (hu.measurable.comp measurable_mixedScalarAngle)
  · simp only [scalarTest, ite_eq_right hi]
    exact measurable_const

private theorem scalarTest_boosted {m δ : ℝ} (u : Angle → ℂ) {P : Four}
    (hP : P ∈ futureCone) (a : Angle) (i : Spins 2) :
    scalarTest m δ u (boostedRestPair P a) i =
      (restWeight m δ P : ℂ) * (if ScalarModel.allScalar i then u a else 0) := by
  classical
  by_cases hi : ScalarModel.allScalar i
  · have ha := mixedTest_angle_boostedRestPair P hP a
    change angleOf (rest (total (boostedRestPair P a))
      (nullVec (boostedRestPair P a 0))).2 = a at ha
    simp only [scalarTest, ite_eq_left hi]
    rw [ha, total_boostedRestPair P hP a]
  · simp only [scalarTest, ite_eq_right hi, mul_zero]

private theorem lintegral_scalarTest_cartesian_norm_sq_lt_top
    (c : Constants) (m δ : ℝ) {u : Angle → ℂ} (hu : Continuous u) :
    (∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c (scalarTest m δ u) k i‖ ^ 2)) < ⊤ := by
  classical
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (univ : Set Angle)).bddAbove_image
    hu.norm.continuousOn
  let w : ℝ := (2 * Real.pi)^2 / Real.sqrt (volume.real (Metric.ball (0 : Four) δ))
  let S : Set (Four × Angle) := Prod.fst ⁻¹' narrowBand m δ
  let C : ℝ≥0∞ := ENNReal.ofReal (∑ _i : Spins 2, (‖w‖ * B) ^ 2)
  let F (q : Shell 2) := ENNReal.ofReal (∑ i, ‖scalarTest m δ u q i‖ ^ 2)
  have hF : Measurable F :=
    (Finset.measurable_sum _ fun i _ => (measurable_scalarTest hu i).norm.pow_const _).ennreal_ofReal
  have hS : MeasurableSet S := measurable_fst Metric.isClosed_closedBall.measurableSet
  have hcone : ∀ᵐ z : Four × Angle ∂mixedChartMeasure, z.1 ∈ futureCone :=
    Measure.ae_smul_measure (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem isOpen_futureCone.measurableSet)) _
  rw [lintegral_occupationPacketMeasure_cartesian_norm_sq c 0 (measurable_scalarTest hu)]
  change (∫⁻ q, F q ∂occupationPacketMeasure 0) < ⊤
  rw [occupationPacketMeasure_two_chart, lintegral_map hF measurable_boostedRestPair]
  calc
    _ ≤ ∫⁻ z, S.indicator (fun _ => C) z ∂mixedChartMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hcone] with z hz
      change F (boostedRestPair z.1 z.2) ≤ S.indicator (fun _ => C) z
      by_cases hzS : z ∈ S
      · rw [Set.indicator_of_mem hzS]
        apply ENNReal.ofReal_le_ofReal
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        have hw : ‖restWeight m δ z.1‖ ≤ ‖w‖ := by
          unfold restWeight
          split
          · exact le_rfl
          · rw [norm_zero]
            exact norm_nonneg w
        have hBu : ‖u z.2‖ ≤ B := hB (mem_image_of_mem _ (mem_univ z.2))
        rw [scalarTest_boosted u hz, norm_mul, Complex.norm_real]
        split
        · exact mul_le_mul hw hBu (norm_nonneg _) (norm_nonneg _)
        · rw [norm_zero, mul_zero]
          exact mul_nonneg (norm_nonneg w) ((norm_nonneg _).trans hBu)
      · have hzB : z.1 ∉ narrowBand m δ := hzS
        simp [F, Set.indicator_of_notMem hzS, scalarTest_boosted u hz, narrowBand_zero hzB]
    _ < ⊤ := by
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (mixedChartMeasure_finite_of_compact (isCompact_closedBall _ _))

private theorem scalarTest_ordered_of_continuous (c : Constants) {m δ : ℝ}
    {u : Angle → ℂ} (hu : Continuous u) :
    Ordered (cartesian c (scalarTest m δ u)) := by
  refine ⟨fun i => ?_, Eventually.of_forall fun k i j => ?_⟩
  · apply (memLp_two_iff_ofReal_sq (measurable_cartesian_component c
      (measurable_scalarTest hu i))).mpr
    calc
      _ ≤ ∫⁻ k, ENNReal.ofReal (∑ a, ‖cartesian c (scalarTest m δ u) k a‖ ^ 2) :=
        lintegral_mono fun k => ENNReal.ofReal_le_ofReal
          (Finset.single_le_sum (fun a _ => sq_nonneg ‖cartesian c (scalarTest m δ u) k a‖)
            (Finset.mem_univ i))
      _ < ⊤ := lintegral_scalarTest_cartesian_norm_sq_lt_top c m δ hu
  · have hzero (a b : Axis) :
        cartesian c (scalarTest m δ u) k (Function.update i j (tt a b)) = 0 := by
      have hi : ¬ ScalarModel.allScalar (Function.update i j (tt a b)) := by
        intro h
        simpa [tt, sc] using h j
      simp [cartesian, scalarTest, hi]
    simp [Screen, hzero]

/-- A continuous symmetric angular scalar test gives an ordered physical packet. -/
theorem scalarTest_ordered (c : Constants) {m δ : ℝ} (_hm : 0 < m) (_hδ : 0 < δ)
    (_hδm : δ < m/4) {u : Angle → ℂ} (hu : symmetricAngle u) :
    Ordered (cartesian c (scalarTest m δ u)) :=
  scalarTest_ordered_of_continuous c hu.1

private theorem symmetrize_scalarTest_boosted {m δ : ℝ} {u : Angle → ℂ}
    (hu : symmetricAngle u) {P : Four} (hP : P ∈ futureCone) (a : Angle) (i : Spins 2) :
    symmetrize (scalarTest m δ u) (boostedRestPair P a) i =
      (restWeight m δ P : ℂ) * (if ScalarModel.allScalar i then u a else 0) := by
  classical
  let b : Angle := ⟨-a.val, by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using a.property⟩
  have hb : angleOf (-a.val) = b := by
    simpa only [b, one_smul] using angleOf_smul_angle 1 zero_lt_one b
  have huab : u b = u a := by rw [← hb, hu.2 a]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hpair : boostedRestPair P a ∘ σ = boostedRestPair P b := by
    funext j
    fin_cases j
    · simp [σ, b, boostedRestPair, opposite, Function.comp_apply, smul_neg, neg_smul, neg_div]
    · simp [σ, b, boostedRestPair, opposite, Function.comp_apply, smul_neg, neg_smul, neg_div]
  have hspin : ScalarModel.allScalar (i ∘ σ) ↔ ScalarModel.allScalar i :=
    ⟨fun h j => by simpa [Function.comp_apply] using h (σ.symm j), fun h j => h (σ j)⟩
  rw [symmetrize_two_slots]
  change (scalarTest m δ u (boostedRestPair P a) i +
    scalarTest m δ u (boostedRestPair P a ∘ σ) (i ∘ σ)) / 2 = _
  rw [hpair, scalarTest_boosted u hP, scalarTest_boosted u hP, huab, hspin]
  ring

namespace AnnularFrame

open Canonical.CellFrame
open private ae_invariant_congr from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private ae_velocityMassBase_of_occupation
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
open private invariant_symmetrize_cartesian from QG.Scalar.Scattering.Clustering.NoSpectators

/-- The injection of the narrow scalar packet is fixed by the physical mass cut. -/
theorem scalarTest_inject_mem_massCutFock {c : Constants} {x : Realized c}
    (p : Packets x) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    {u : Angle → ℂ} (hu : symmetricAngle u) :
    p.inject 2 (scalarTest m δ u) ∈ massCutFock x (m/2/c.mass) := by
  classical
  let v := p.inject 2 (scalarTest m δ u)
  let B := massEvent (c := c) (m/2/c.mass)
  have hB : MeasurableSet B := massEvent_measurable (c := c) _
  have hf := scalarTest_ordered c hm hδ hδm hu
  change x.F.charge.P B v = v
  apply wave_extensionality x.F
  intro n
  by_cases hn : 2 = n
  · subst n
    filter_upwards [x.F.particles B hB 2 v, p.same 2 (scalarTest m δ u) hf]
      with k hk hw
    rw [hk]
    split_ifs with hEvent
    · rfl
    · rw [hw]
      have hNotBand : total (c.hbar • k) ∉ narrowBand m δ := by
        intro hmem
        have h := narrowBand_bounds hm hδm hmem
        apply hEvent
        rw [freeTotal_eq_total]
        apply div_le_div_of_nonneg_right _ (planck_pos c).le
        exact le_of_sq_le_sq (by nlinarith only [h.2.2])
          (invariantMass_pos_of_future _ h.1).le
      have hZero := narrowBand_zero hNotBand
      funext i
      change (0 : ℂ) = symmetrize (cartesian c (scalarTest m δ u)) k i
      unfold symmetrize
      have hPerm (σ : Equiv.Perm (Fin 2)) :
          cartesian c (scalarTest m δ u) (k ∘ σ) (i ∘ σ) = 0 := by
        have he : total (c.hbar • (k ∘ σ)) = total (c.hbar • k) :=
          total_perm σ (c.hbar • k)
        by_cases hi : ScalarModel.allScalar (i ∘ σ) <;> simp [cartesian, scalarTest, hi, he, hZero]
      simp [hPerm]
  · filter_upwards [x.F.particles B hB n v, p.others 2 (scalarTest m δ u) hf n hn]
      with k hk hw
    rw [hk, hw]
    split_ifs <;> rfl

private theorem ae_invariant_scalarTestInjection {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {m δ : ℝ} {u : Angle → ℂ}
    (hf : Ordered (cartesian c (scalarTest m δ u)))
    {v : x.H.E} (hv : v = p.inject 2 (scalarTest m δ u)) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      invariant c (x.F.wave 2 v) =ᵐ[occupationFibreMeasure 0 (massVelocityTotal ϑ t)]
        symmetrize (scalarTest m δ u) := by
  have hCartesian : x.F.wave 2 v =ᵐ[volume] symmetrize (cartesian c (scalarTest m δ u)) :=
    hv ▸ p.same 2 (scalarTest m δ u) hf
  have hInvariant : invariant c (x.F.wave 2 v) =ᵐ[occupationPacketMeasure 0]
      symmetrize (scalarTest m δ u) := by
    have hLegs := (ae_shell_leg_ne_zero 2).filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell 2))
        (fun q => ENNReal.ofReal (onShell q))).ae_le
    filter_upwards [ae_invariant_congr c 0 hCartesian, hLegs] with q hq hqLegs
    exact hq.trans (invariant_symmetrize_cartesian (scalarTest m δ u) q hqLegs)
  have hBase := ae_velocityMassBase_of_occupation ϑ
    ((measurePreserving_occupationVelocityShell ϑ 0).quasiMeasurePreserving.ae hInvariant)
  filter_upwards [hBase] with t ht
  let P := massVelocityTotal ϑ t
  let hP : P ∈ futureCone := massVelocityTotal_future ϑ t
  let e := fixedTotalShellEquiv 0 P hP
  have hMass : invariantMass P = massAt ϑ t.1 := invariantMass_mass_velocity ϑ t.1 t.2
  filter_upwards [(quasiMeasurePreserving_fixedTotalShellEquiv_symm 0 P hP).ae ht] with q hq
  have hShell : occupationVelocityShell ϑ (t.1,t.2,e.symm q) = q := by
    have he : fixedTotalShellEquiv 0 P hP (e.symm q) = q := e.apply_symm_apply q
    rw [fixedTotalShellEquiv_apply, hMass] at he
    rw [occupationVelocityShell_formula]
    change shellAt (e.symm q) (massAt ϑ t.1) P = q
    exact he
  rw [hShell] at hq
  exact hq

/-- In the two-particle rest chart the injected packet carries only its scalar
angular test, with the common velocity-mass scale and the narrowing envelope. -/
theorem ae_massCutRestSections_scalarTestInjection {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {m δ : ℝ} (hFloor : 0 < m/2/c.mass)
    {u : Angle → ℂ} (hu : symmetricAngle u)
    (v : massCutFock x (m/2/c.mass)) (hv : v.val = p.inject 2 (scalarTest m δ u)) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      let P := massVelocityTotal ϑ t
      let U := fixedTotalOccupationSumUnitary P (massVelocityTotal_future ϑ t)
        (massCutRestSections x ϑ hFloor v t)
      ∀ᵐ a ∂phaseTwo, ∀ i : Spins 2,
        fixedTotalOccupationWave (U 0) (boostedRestPair P a) i =
          (((velocityMassScale ϑ 0 t.1 * restWeight m δ P : ℝ) : ℂ) *
            (if ScalarModel.allScalar i then u a else 0)) := by
  classical
  filter_upwards [ae_massCutRestSections_invariant x ϑ hFloor v,
    ae_invariant_scalarTestInjection p ϑ (scalarTest_ordered_of_continuous c hu.1) hv] with t ht hSym
  let P := massVelocityTotal ϑ t
  let hP : P ∈ futureCone := massVelocityTotal_future ϑ t
  let U := fixedTotalOccupationSumUnitary P hP (massCutRestSections x ϑ hFloor v t)
  change ∃ hP : P ∈ futureCone, _ at ht
  obtain ⟨hP', ht⟩ := ht
  have hw : ∀ᵐ q ∂occupationFibreMeasure 0 P, ∀ i : Spins 2,
      fixedTotalOccupationWave (U 0) q i =
        (velocityMassScale ϑ 0 t.1 : ℂ) * symmetrize (scalarTest m δ u) q i := by
    filter_upwards [ht 0, hSym] with q hq hs i
    exact (hq i).trans (congrArg (fun z : Spins 2 → ℂ =>
      (velocityMassScale ϑ 0 t.1 : ℂ) * z i) hs)
  have hPair : MeasurePreserving (boostedRestPair P) phaseTwo (occupationFibreMeasure 0 P) :=
    ⟨measurable_boostedRestPair.of_uncurry_left, by rw [occupationFibreMeasure, ite_eq_left hP]⟩
  filter_upwards [hPair.quasiMeasurePreserving.ae hw] with a ha i
  change fixedTotalOccupationWave (U 0) (boostedRestPair P a) i = _
  rw [ha i, symmetrize_scalarTest_boosted hu hP, Complex.ofReal_mul, mul_assoc]

end AnnularFrame
end QG.Scalar.Scattering
