import QG.ScalarModel.Scattering
import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutRestSections
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEntries
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationForm
import QG.Scalar.Scattering.Collision.Angular.MixedChartPackets

/-! The scalar angular test as a coefficient in the common unit-rest occupation sum. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private measurable_mixed_angleOf from QG.Scalar.Scattering.Collision.Mixed.MixedTestValidity
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure
open private occupationSumWave_smul_ae from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationForm

private theorem subleadingPair_measurePreserving (P : Four) (hP : P ∈ futureCone) :
    MeasurePreserving (boostedRestPair P) phaseTwo (occupationFibreMeasure 0 P) :=
  ⟨measurable_boostedRestPair.of_uncurry_left, by rw [occupationFibreMeasure, ite_eq_left hP]⟩

private theorem subleadingPair_ae_iff (P : Four) (hP : P ∈ futureCone)
    {p : Shell 2 → Prop} (hp : MeasurableSet {q | p q}) :
    (∀ᵐ q ∂occupationFibreMeasure 0 P, p q) ↔
      ∀ᵐ a ∂phaseTwo, p (boostedRestPair P a) := by
  let h := subleadingPair_measurePreserving P hP
  rw [← h.map_eq]
  exact ae_map_iff h.measurable.aemeasurable hp

private def subleadingScalarSpin : Spins 2 := fun _ => sc

private theorem subleading_allScalar_iff (i : Spins 2) :
    allScalar i ↔ i = subleadingScalarSpin :=
  ⟨fun h => funext h, fun h => h ▸ fun _ => rfl⟩

private def subleadingScalarWave (u : Angle → ℂ) (q : Shell 2) : FixedTotalSpin 0 :=
  PiLp.single 2 subleadingScalarSpin (u (angleOf (q 0)))

private theorem subleadingScalarWave_apply (u : Angle → ℂ) (q : Shell 2) (i : Spins 2) :
    (subleadingScalarWave u q).ofLp i = if allScalar i then u (angleOf (q 0)) else 0 := by
  change PiLp.single (β := fun _ : Spins 2 => ℂ) 2 subleadingScalarSpin (u (angleOf (q 0))) i = _
  rw [PiLp.single_apply, subleading_allScalar_iff]
  by_cases hi : i = subleadingScalarSpin <;> simp [hi]

private theorem measurable_subleadingScalarWave {u : Angle → ℂ} (hu : Continuous u) :
    Measurable (subleadingScalarWave u) := by
  have hc : Continuous (PiLp.single (β := fun _ : Spins 2 => ℂ) 2 subleadingScalarSpin) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Spins 2 => ℂ)).comp
    apply continuous_pi
    intro i
    by_cases hi : i = subleadingScalarSpin
    · simp only [Pi.single_apply, hi, ite_true]
      exact continuous_id
    · simp only [Pi.single_apply, ite_eq_right hi]
      exact continuous_const
  exact hc.measurable.comp
    (hu.measurable.comp (measurable_mixed_angleOf.comp (measurable_pi_apply (0 : Fin 2))))

private theorem subleadingScalarWave_memLp {u : Angle → ℂ} (hu : Continuous u) :
    MemLp (subleadingScalarWave u) 2 (occupationFibreMeasure 0 (1, 0)) := by
  let : IsFiniteMeasure (occupationFibreMeasure 0 (1, 0)) :=
    occupationFibreMeasure_finite 0 (1, 0)
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hu.norm.continuousOn
  refine MemLp.of_bound (measurable_subleadingScalarWave hu).aestronglyMeasurable C
    (Eventually.of_forall fun q => ?_)
  rw [subleadingScalarWave, PiLp.norm_single]
  exact hC ⟨angleOf (q 0), Set.mem_univ _, rfl⟩

private theorem subleadingScalarWave_screen (u : Angle → ℂ) (q : Shell 2) :
    SpinScreened q (subleadingScalarWave u q).ofLp := by
  intro l i
  have hz (a b : Axis) :
      (subleadingScalarWave u q).ofLp (Function.update i l (tt a b)) = 0 := by
    rw [subleadingScalarWave_apply]
    refine ite_eq_right fun h => ?_
    simpa [Function.update_self, tt, sc] using h l
  simp [Screen, hz]

private theorem subleading_angle_unitPair (a : Angle) :
    angleOf (boostedRestPair (1, 0) a 0) = a := by
  rw [boostedRestPair_at_rest one_pos]
  exact angleOf_smul_angle (1 / 2) (by norm_num) a

private theorem subleading_angle_unitPair_spin {u : Angle → ℂ} (hu : symmetricAngle u)
    (a : Angle) (j : Fin 2) :
    u (angleOf (boostedRestPair (1, 0) a j)) = u a := by
  fin_cases j
  · exact congrArg u (subleading_angle_unitPair a)
  · let b : Angle := ⟨-a.val, by
      have ha := a.property
      simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using ha⟩
    have hba : angleOf (-a.val) = b := by
      simpa only [one_smul] using angleOf_smul_angle 1 one_pos b
    rw [boostedRestPair_at_rest one_pos]
    change u (angleOf ((-(1 : ℝ) / 2) • a.val)) = u a
    rw [show (-(1 : ℝ) / 2) • a.val = (1 / 2 : ℝ) • b.val by
      simp [b, neg_div, neg_smul, smul_neg], angleOf_smul_angle _ (by norm_num) b, ← hba]
    exact hu.2 a

private theorem subleadingScalarWave_perm {u : Angle → ℂ} (hu : symmetricAngle u)
    (σ : Equiv.Perm (Fin 2)) :
    ∀ᵐ q ∂occupationFibreMeasure 0 (1, 0), ∀ i : Spins 2,
      (subleadingScalarWave u (q ∘ σ)).ofLp (i ∘ σ) =
        (subleadingScalarWave u q).ofLp i := by
  have hq : ∀ᵐ q ∂occupationFibreMeasure 0 (1, 0),
      u (angleOf ((q ∘ σ) 0)) = u (angleOf (q 0)) := by
    apply (subleadingPair_ae_iff (1, 0) unitOccupationTotal_future ?_).mpr
    · exact Eventually.of_forall fun a =>
        (subleading_angle_unitPair_spin hu a (σ 0)).trans
          (subleading_angle_unitPair_spin hu a 0).symm
    · exact measurableSet_eq_fun
        (hu.1.measurable.comp (measurable_mixed_angleOf.comp (measurable_pi_apply (σ 0))))
        (hu.1.measurable.comp (measurable_mixed_angleOf.comp (measurable_pi_apply 0)))
  filter_upwards [hq] with q hq
  intro i
  have hi : allScalar (i ∘ σ) ↔ allScalar i :=
    ⟨fun h j => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm j),
      fun h j => h (σ j)⟩
  simp only [subleadingScalarWave_apply, hi, hq]

private def subleadingRestSlot (u : Angle → ℂ) (hu : symmetricAngle u) :
    fixedTotalOccupation 0 (1, 0) unitOccupationTotal_future := by
  let h := subleadingScalarWave_memLp hu.1
  refine ⟨h.toLp _, ?_⟩
  constructor
  · filter_upwards [h.coeFn_toLp] with q hq
    change SpinScreened q ((h.toLp _) q).ofLp
    rw [hq]
    exact subleadingScalarWave_screen u q
  · intro σ
    filter_upwards [h.coeFn_toLp,
      (occupationFibreMeasure_perm_preserving 0 unitOccupationTotal_future σ).quasiMeasurePreserving.ae
        h.coeFn_toLp, subleadingScalarWave_perm hu σ] with q hq hσ hperm
    intro i
    change ((h.toLp _) (q ∘ σ)).ofLp (i ∘ σ) = ((h.toLp _) q).ofLp i
    rw [hσ, hq]
    exact hperm i

/-- A continuous antipodally symmetric angular test occupies only the scalar
two-particle slot. The totalized coefficient is zero off this domain. -/
def subleadingRest (u : Angle → ℂ) : AnnularFrame.UnitRestCoefficient :=
  if hu : symmetricAngle u then lp.single 2 0 (subleadingRestSlot u hu) else 0

/-- Every higher occupation slot of the scalar test vanishes. -/
theorem subleadingRest_apply_pos (u : Angle → ℂ) (n : ℕ) (hn : 0 < n) :
    subleadingRest u n = 0 := by
  unfold subleadingRest
  split_ifs
  · exact lp.single_apply_ne _ _ _ hn.ne'
  · rfl

private theorem subleadingRest_apply_zero {u : Angle → ℂ} (hu : symmetricAngle u) :
    subleadingRest u 0 = subleadingRestSlot u hu := by
  rw [subleadingRest, dite_eq_left hu]
  exact lp.single_apply_self (E := fun n => (fixedTotalOccupationHilbert n (1, 0)
    unitOccupationTotal_future).E) 2 0 (subleadingRestSlot u hu)

private theorem subleadingRest_zero_ae {u : Angle → ℂ} (hu : symmetricAngle u) :
    fixedTotalOccupationWave (subleadingRest u 0) =ᵐ[occupationFibreMeasure 0 (1, 0)]
      fun q => (subleadingScalarWave u q).ofLp := by
  rw [subleadingRest_apply_zero hu]
  exact (fixedTotalOccupationWave_ae _).trans
    ((subleadingScalarWave_memLp hu.1).coeFn_toLp.mono fun _ hq => congrArg WithLp.ofLp hq)

private theorem subleading_shellEquiv_unitPair (P : Four) (hP : P ∈ futureCone) (a : Angle) :
    fixedTotalShellEquiv 0 P hP (boostedRestPair (1, 0) a) = boostedRestPair P a := by
  rw [fixedTotalShellEquiv_apply, boostedRestPair_at_rest one_pos]
  have hm := invariantMass_pos_of_future P hP
  funext j
  change (boostTo P (invariantMass P • nullVec (opposite 1 a.val j))).2 =
    (boostTo P (nullVec (opposite (invariantMass P) a.val j))).2
  have hop : invariantMass P • opposite 1 a.val j = opposite (invariantMass P) a.val j := by
    fin_cases j <;> simp [opposite, smul_smul] <;> ring_nf
  rw [← hop]
  congr 2
  exact Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm.le]) rfl

private theorem subleading_transport_scalar (B : Four → Four) (q : Shell 2) (z : ℂ)
    (i : Spins 2) :
    transport B q (fun j => if allScalar j then z else 0) i =
      if allScalar i then z else 0 := by
  simp only [transport, subleading_allScalar_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hC (l : Fin 2) :
      componentTransport B (q l) (subleadingScalarSpin l) (i l) =
        if i l = sc then 1 else 0 := by
    cases hi : i l with
    | inl k => simp [componentTransport, subleadingScalarSpin, sc]
    | inr k => cases k; simp [componentTransport, subleadingScalarSpin, sc]
  simp only [hC]
  by_cases hi : i = subleadingScalarSpin
  · simp [hi, subleadingScalarSpin]
  · have h : ¬ ∀ l, i l = sc := fun he => hi (funext he)
    obtain ⟨l, hl⟩ := not_forall.mp h
    rw [ite_eq_right hi, Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl), zero_mul]

/-- The physical zeroth-slot wave has the prescribed scalar value in the
boosted two-body chart and vanishes on every other spin. -/
theorem ae_subleadingRest_physicalWave {u : Angle → ℂ} (hu : symmetricAngle u)
    (P : Four) (hP : P ∈ futureCone) :
    let V := fixedTotalOccupationSumUnitary P hP (subleadingRest u)
    ∀ᵐ a ∂phaseTwo, ∀ i : Spins 2,
      fixedTotalOccupationWave (V 0) (boostedRestPair P a) i = if allScalar i then u a else 0 := by
  dsimp only
  rw [fixedTotalOccupationSumUnitary_apply]
  let hPair := (subleadingPair_measurePreserving (1, 0) unitOccupationTotal_future).quasiMeasurePreserving
  filter_upwards [hPair.ae (ae_fixedTotalOccupationWave_shellEquiv 0 P hP (subleadingRest u 0)),
    hPair.ae (subleadingRest_zero_ae hu)] with a ha hRest
  intro i
  rw [← subleading_shellEquiv_unitPair P hP a, ha, hRest]
  have hWave : (subleadingScalarWave u (boostedRestPair (1, 0) a)).ofLp =
      fun j => if allScalar j then u a else 0 := by
    funext j
    rw [subleadingScalarWave_apply, subleading_angle_unitPair]
  rw [hWave]
  simpa only [pow_zero, inv_one, Complex.ofReal_one, one_smul] using
    subleading_transport_scalar (pairBoost P hP).L (boostedRestPair (1, 0) a) (u a) i

/-- The physical two-body chart and vanishing higher slots determine the
unit-rest vector, including an arbitrary common scalar multiple. -/
theorem subleadingRest_unique {u : Angle → ℂ} (hu : symmetricAngle u)
    (P : Four) (hP : P ∈ futureCone) (α : ℂ) (w : AnnularFrame.UnitRestCoefficient)
    (hpos : ∀ n > 0, w n = 0)
    (hzero : ∀ᵐ a ∂phaseTwo, ∀ i : Spins 2,
      fixedTotalOccupationWave (fixedTotalOccupationSumUnitary P hP w 0)
        (boostedRestPair P a) i = α * (if allScalar i then u a else 0)) :
    w = α • subleadingRest u := by
  let e := fixedTotalOccupationSumUnitary P hP
  have hwave : ∀ᵐ q ∂occupationFibreMeasure 0 P, ∀ i : Spins 2,
      fixedTotalOccupationWave (e w 0) q i =
        fixedTotalOccupationWave ((α • e (subleadingRest u)) 0) q i := by
    apply (subleadingPair_ae_iff P hP ?_).mpr
    swap
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i : Spins 2 =>
        measurableSet_eq_fun (measurable_fixedTotalOccupationWave (e w 0) i)
          (measurable_fixedTotalOccupationWave ((α • e (subleadingRest u)) 0) i)
    filter_upwards [hzero, ae_subleadingRest_physicalWave hu P hP,
      (subleadingPair_measurePreserving P hP).quasiMeasurePreserving.ae
        (occupationSumWave_smul_ae α (e (subleadingRest u)) 0)] with a hw hu' hα
    intro i
    change fixedTotalOccupationWave (e w 0) (boostedRestPair P a) i =
      fixedTotalOccupationSumWave (α • e (subleadingRest u)) 0 (boostedRestPair P a) i
    rw [hα]
    exact (hw i).trans (congrArg (α * ·) (hu' i)).symm
  have hslot : e w 0 = (α • e (subleadingRest u)) 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hwave, fixedTotalOccupationWave_ae (e w 0),
      fixedTotalOccupationWave_ae ((α • e (subleadingRest u)) 0)] with q hq hw hv
    apply WithLp.ofLp_injective 2
    rw [← hw, ← hv]
    exact funext hq
  apply lp.ext
  funext n
  cases n with
  | zero =>
    apply (fixedTotalOccupationUnitary 0 P hP).injective
    rw [← fixedTotalOccupationSumUnitary_apply, ← fixedTotalOccupationSumUnitary_apply, map_smul]
    exact hslot
  | succ n =>
    change w (n + 1) = α • (subleadingRest u (n + 1))
    rw [hpos _ (Nat.succ_pos _), subleadingRest_apply_pos _ _ (Nat.succ_pos _), smul_zero]

/-- The occupation inner product reduces to the two-body angular inner
product with its exact phase-space measure. -/
theorem inner_subleadingRest {u v : Angle → ℂ} (hu : symmetricAngle u) (hv : symmetricAngle v) :
    ⟪subleadingRest v, subleadingRest u⟫_ℂ = ∫ a, conj (v a) * u a ∂phaseTwo := by
  have hinner : ⟪subleadingRest v, subleadingRest u⟫_ℂ =
      ⟪subleadingRestSlot v hv, subleadingRestSlot u hu⟫_ℂ := by
    calc
      _ = ⟪subleadingRestSlot v hv, subleadingRest u 0⟫_ℂ := by
        rw [show subleadingRest v = lp.single 2 0 (subleadingRestSlot v hv) by
          rw [subleadingRest, dite_eq_left hv]]
        exact lp.inner_single_left (G := fun n => (fixedTotalOccupationHilbert n (1, 0)
          unitOccupationTotal_future).E) 0 (subleadingRestSlot v hv) (subleadingRest u)
      _ = _ := congrArg (fun z => ⟪subleadingRestSlot v hv, z⟫_ℂ) (subleadingRest_apply_zero hu)
  rw [hinner]
  change ⟪(subleadingRestSlot v hv).val, (subleadingRestSlot u hu).val⟫_ℂ = _
  rw [L2.inner_def]
  let hPair := subleadingPair_measurePreserving (1, 0) unitOccupationTotal_future
  let F (q : Shell 2) : ℂ :=
    ⟪(subleadingRestSlot v hv).val q, (subleadingRestSlot u hu).val q⟫_ℂ
  have hF : StronglyMeasurable F :=
    (Lp.stronglyMeasurable (subleadingRestSlot v hv).val).inner
      (Lp.stronglyMeasurable (subleadingRestSlot u hu).val)
  change (∫ q, F q ∂occupationFibreMeasure 0 (1, 0)) = _
  rw [← hPair.map_eq, integral_map (f := F) hPair.measurable.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hPair.quasiMeasurePreserving.ae (subleadingScalarWave_memLp hv.1).coeFn_toLp,
    hPair.quasiMeasurePreserving.ae (subleadingScalarWave_memLp hu.1).coeFn_toLp] with a hv' hu'
  change ⟪((subleadingScalarWave_memLp hv.1).toLp _) (boostedRestPair (1, 0) a),
    ((subleadingScalarWave_memLp hu.1).toLp _) (boostedRestPair (1, 0) a)⟫_ℂ = _
  rw [hv', hu']
  change ⟪EuclideanSpace.single subleadingScalarSpin (v (angleOf (boostedRestPair (1, 0) a 0))),
    EuclideanSpace.single subleadingScalarSpin (u (angleOf (boostedRestPair (1, 0) a 0)))⟫_ℂ = _
  rw [subleading_angle_unitPair, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]

end QG.Scalar.Scattering
