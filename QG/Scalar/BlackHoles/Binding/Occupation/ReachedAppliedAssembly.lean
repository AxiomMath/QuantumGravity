import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPressureEvents

/-! Assemble the original clock projection, the full reached inverse, and
the physical coordinate readings at a fixed radius and mark. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding bandProject blockVector
open QG.Canonical.BH (bandProject blockVector)
open scoped Classical InnerProductSpace
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn QG.Canonical.ReachedInverse

namespace QG.Scalar.Binding.ReachedAppliedAssembly

open private cut cutProject cut_commutes_left leftMul band mem_band
  from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B} {R : ℝ}

private theorem productProjection {H : Hilbert} {A C : Op H}
    (hA : IsStarProjection A) (hC : IsStarProjection C) (h : Commute A C) :
    IsStarProjection (A * C) := by
  refine ⟨?_, ?_⟩
  · change (A * C) * (A * C) = A * C
    rw [h.symm.mul_mul_mul_comm A C, hA.isIdempotentElem.eq, hC.isIdempotentElem.eq]
  · change star (A * C) = A * C
    rw [star_mul, hA.isSelfAdjoint.star_eq, hC.isSelfAdjoint.star_eq, h.eq]

private theorem bandProject_projection (j : ℕ) :
    IsStarProjection (bandProject B.clock.data j) := by
  let d := B.clock.data
  let E := d.C.P (Set.Icc (r j/2) (2*r j))
  have hE : IsStarProjection E := by
    refine ⟨?_, d.C.symm _ measurableSet_Icc⟩
    change d.C.P _ * d.C.P _ = _
    rw [← d.C.inter _ _ measurableSet_Icc measurableSet_Icc, Set.inter_self]
  exact productProjection hE ⟨d.projected.2.1, d.projected.1⟩
    (d.form.2.2.1 _ measurableSet_Icc).symm

private theorem originalBlock_projection (j : ℕ) :
    IsStarProjection (QG.Canonical.BH.IdleLaw.originalProjection B j) := by
  let W := B.clock.join j
  let E := bandProject B.clock.data j
  have hE := bandProject_projection (B := B) j
  have hP : IsStarProjection (W.left.pull E) := by
    refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
    · change W.left.pull E * W.left.pull E = W.left.pull E
      rw [← leftMul, hE.isIdempotentElem.eq]
    · rw [← QG.Witness.pullAdjoint, hE.isSelfAdjoint.adjoint_eq]
  exact productProjection (cutProject (B := B) j) hP (cut_commutes_left (B := B) j E)

private def transportProjection {H K : Hilbert} (V : Iso H K) (P : Op H) : Op K :=
  V.toContinuousLinearMap.comp (P.comp V.toContinuousLinearMap.adjoint)

private theorem transportProjection_project {H K : Hilbert} (V : Iso H K) {P : Op H}
    (hP : IsStarProjection P) : IsStarProjection (transportProjection V P) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · ext v
    simp only [transportProjection, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, adjointIso]
    rw [← mul_apply_eq_comp, hP.isIdempotentElem.eq]
  · simp only [transportProjection, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hP.isSelfAdjoint.adjoint_eq,
      ContinuousLinearMap.comp_assoc]

private def ordinaryBlock (j : ℕ) : Iso (B.clock.H j) x.H :=
  x.J.symm.toLinearIsometry.comp
    ((f.regular.trans f.particle).toLinearIsometry.comp (B.clock.put j))

private theorem ordinaryBlock_adjoint (j : ℕ) (v : x.H.E) :
    (ordinaryBlock (B := B) j).toContinuousLinearMap.adjoint v = blockVector B.clock j (x.J v) := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  unfold blockVector
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
  change ⟪x.J.symm ((f.regular.trans f.particle) (B.clock.put j z)), v⟫_ℂ =
    ⟪B.clock.put j z, (f.regular.trans f.particle).symm (x.J v)⟫_ℂ
  conv_lhs =>
    rw [← x.J.symm_apply_apply v, x.J.symm.inner_map_map,
      ← (f.regular.trans f.particle).apply_symm_apply (x.J v), LinearIsometryEquiv.inner_map_map]

private theorem ordinaryBlock_apart {j k : ℕ} (h : j ≠ k) (v : (B.clock.H k).E) :
    (ordinaryBlock (B := B) j).toContinuousLinearMap.adjoint (ordinaryBlock (B := B) k v) = 0 := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right,
    LinearIsometry.coe_toContinuousLinearMap]
  change ⟪x.J.symm ((f.regular.trans f.particle) (B.clock.put j z)),
    x.J.symm ((f.regular.trans f.particle) (B.clock.put k v))⟫_ℂ = 0
  rw [x.J.symm.inner_map_map, LinearIsometryEquiv.inner_map_map]
  exact B.clock.separate j k h z v

private def sourceBlock (j : ℕ) : Op x.H :=
  transportProjection (ordinaryBlock (B := B) j) (QG.Canonical.BH.IdleLaw.originalProjection B j)

private theorem sourceBlock_apply (j : ℕ) (v : x.H.E) :
    sourceBlock (B := B) j v = ordinary x ((f.regular.trans f.particle)
      (QG.Canonical.BH.IdleLaw.clockSector B j (x.J v))) := by
  unfold sourceBlock transportProjection
  simp only [ContinuousLinearMap.comp_apply, ordinaryBlock_adjoint]
  rfl

private theorem sourceBlock_apart {j k : ℕ} (h : j ≠ k) :
    sourceBlock (B := B) j * sourceBlock (B := B) k = 0 := by
  ext v
  simp [sourceBlock, transportProjection, mul_apply_eq_comp, ordinaryBlock_apart h]

/-- The finite orthogonal sum of the original positive clock blocks in the
ordinary input coordinates. -/
def sourceProjection (R : ℝ) : Op x.H := ∑ j ∈ band (B := B) R, sourceBlock (B := B) j

theorem sourceProjection_project (R : ℝ) : IsStarProjection (sourceProjection (B := B) R) := by
  have hp (j : ℕ) := transportProjection_project (ordinaryBlock (B := B) j)
    (originalBlock_projection (B := B) j)
  unfold sourceProjection
  refine ⟨?_, ?_⟩
  · unfold IsIdempotentElem
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem j hj (fun k _ hk => sourceBlock_apart hk.symm)]
    exact (hp j).isIdempotentElem.eq
  · change star (∑ j ∈ band (B := B) R, sourceBlock (B := B) j) = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun j _ => (hp j).isSelfAdjoint.star_eq

/-- All active dyads are installed at sufficiently large radii. -/
theorem active_floor (hR : 4 * r B.clock.s.floor ≤ R) {j : ℕ} (hj : active R j) :
    B.clock.s.floor ≤ j := by
  by_contra hj'
  have hlt : j < B.clock.s.floor := Nat.lt_of_not_ge hj'
  have hpow : r j < r B.clock.s.floor := by
    unfold r
    exact pow_lt_pow_right₀ (by norm_num) hlt
  linarith [hj.1]

theorem sourceProjection_apply (hR : ∀ j, active R j → B.clock.s.floor ≤ j) (v : x.H.E) :
    sourceProjection (B := B) R v = ordinary x ((f.regular.trans f.particle)
      (QG.Canonical.BH.IdleLaw.activeClock B R (x.J v))) := by
  unfold sourceProjection QG.Canonical.BH.IdleLaw.activeClock
  rw [tsum_eq_sum (s := band (B := B) R)]
  · simp only [sum_apply, ordinary, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left ((mem_band R).mp hj).1, sourceBlock_apply]
    rfl
  · intro j hj
    exact ite_eq_right (fun h => hj ((mem_band R).mpr ⟨h, hR j h⟩))

private theorem blockVector_source (v : x.H.E) {j : ℕ} (hj : active R j)
    (hf : B.clock.s.floor ≤ j) :
    blockVector B.clock j (x.J (sourceProjection (B := B) R v)) =
      QG.Canonical.BH.IdleLaw.originalProjection B j (blockVector B.clock j (x.J v)) := by
  rw [← ordinaryBlock_adjoint, sourceProjection, sum_apply, map_sum]
  have hm := (mem_band R).mpr ⟨hj, hf⟩
  rw [Finset.sum_eq_single_of_mem j hm]
  · simp only [sourceBlock, transportProjection, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, adjointIso, ordinaryBlock_adjoint]
  · intro k _ hk
    simp [sourceBlock, transportProjection, ordinaryBlock_apart hk.symm]

private abbrev Carrier := ReachedPositiveAnalysis.Carrier a R
private abbrev chartData (S : OnInputs a) := ReachedPositiveAnalysis.ReleasedSections.ofCommonMeasure a R S

/-- The original clock projection extended by zero off the range of the
isometric reached analysis. -/
def original (S : OnInputs a) : Carrier (a := a) (R := R) →L[ℂ] Carrier (a := a) (R := R) :=
  (ReachedPositiveAnalysis.U a R (chartData S)).toContinuousLinearMap.comp
    ((sourceProjection (B := B) R).comp
      (ReachedPositiveAnalysis.U a R (chartData S)).toContinuousLinearMap.adjoint)

private theorem original_apply (S : OnInputs a) (v : x.H.E) :
    original S (ReachedPositiveAnalysis.U a R (chartData S) v) =
      ReachedPositiveAnalysis.U a R (chartData S) (sourceProjection (B := B) R v) := by
  change ReachedPositiveAnalysis.U a R (chartData S) (sourceProjection (B := B) R
    ((ReachedPositiveAnalysis.U a R (chartData S)).toContinuousLinearMap.adjoint
      (ReachedPositiveAnalysis.U a R (chartData S) v))) = _
  exact congrArg (fun z => ReachedPositiveAnalysis.U a R (chartData S)
    (sourceProjection (B := B) R z))
    (DFunLike.congr_fun (ReachedPositiveAnalysis.U a R (chartData S)).adjoint_comp_self v)


theorem original_read (S : OnInputs a) (t : ℝ) (v : x.H.E) :
    ReachedPositiveAnalysis.read a R (original S (ReachedPositiveAnalysis.U a R (chartData S) v))
      =ᵐ[sectionMeasure a R] fun p =>
        if active R p.1.1.1 then (S.chart R t).pre (S.terminal.decode R t (x.J v)) p else 0 := by
  have hcut : ∀ᵐ p ∂sectionMeasure a R, ∀ j (hf : B.clock.s.floor ≤ j),
      (a.released.completed j hf).positive true
        (QG.Canonical.BH.IdleLaw.originalProjection B j (blockVector B.clock j (x.J v))) p =
      if p.2.1 ∈ aboveDelay B.clock.s j then
        (a.released.completed j hf).positive true
          (QG.Canonical.ClockEntry.originalJoined B.clock j (blockVector B.clock j (x.J v))) p
      else 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases hf : B.clock.s.floor ≤ j
    · have hn := ReachedPositiveAnalysis.positive_cut a j hf
        (QG.Canonical.ClockEntry.originalJoined B.clock j (blockVector B.clock j (x.J v)))
      have hμ : sectionMeasure a R = sectionMeasure a (r j) :=
        congrArg (fun μ : Measure Front.Fine => μ.prod (volume : Measure (ℝ × Space3)))
          (S.commonMeasure R j)
      have hν : ae (sectionMeasure a R) ≤ ae (sectionMeasure a (r j)) := le_of_eq (congrArg ae hμ)
      filter_upwards [hn.filter_mono hν] with p hp hfloor
      exact hp
    · exact ae_of_all _ fun _ hfloor => (hf hfloor).elim
  rw [original_apply]
  filter_upwards [ReachedPositiveAnalysis.completeRead a R (chartData S) (sourceProjection (B := B) R v),
    (S.chart R t).resolution (x.J v), hcut] with p hsource hterminal hcutp
  rw [hsource, hterminal]
  by_cases ha : active R p.1.1.1 <;> by_cases hf : B.clock.s.floor ≤ p.1.1.1 <;>
    by_cases hd : p.2.1 ∈ aboveDelay B.clock.s p.1.1.1
  all_goals simp only [QG.Canonical.ReachedInverse.coefficient, ha, hf, hd, true_and, false_and,
    dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]
  rw [blockVector_source v ha hf]
  simpa only [hd, ite_true] using hcutp p.1.1.1 hf

open private class_apply_mul from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPressureEvents

private theorem flagged_false_not_successful {i : Bool} {ε : ℝ} (q : Tag) :
    flagged q false ∉ ReachedPressureEvents.successfulEvent (B := B) R i ε := by
  intro h
  have hh : BH.selected (flagged q false) := h.1
  simp [BH.selected, flagged] at hh

private theorem successful_fibre_vacancy {i : Bool} {ε : ℝ} (q : Tag) (v : x.H.E) :
    fibreTest a q (ReachedPressureEvents.successfulEvent (B := B) R i ε)
      (if q.2.2.2.2.2.1 then classified a true true v else 0) =
    fibreTest a q (ReachedPressureEvents.successfulEvent (B := B) R i ε) v := by
  by_cases h : flagged q true ∈ ReachedPressureEvents.successfulEvent (B := B) R i ε
  · have hl : q.2.2.2.2.2.1 = true := by
      have hs : BH.selected (flagged q true) := h.1
      simpa [BH.selected, flagged] using hs
    simp [fibreTest, h, flagged_false_not_successful, hl, class_apply_mul]
  · simp [fibreTest, h, flagged_false_not_successful]

private theorem successful_fibre_active {i : Bool} {ε : ℝ} (q : Tag) (v : x.H.E) :
    fibreTest a q (ReachedPressureEvents.successfulEvent (B := B) R i ε)
      (if active R q.1 then v else 0) =
    fibreTest a q (ReachedPressureEvents.successfulEvent (B := B) R i ε) v := by
  by_cases h : active R q.1
  · simp [h]
  · have ht : flagged q true ∉ ReachedPressureEvents.successfulEvent (B := B) R i ε :=
      fun hs => h hs.2.1
    simp [fibreTest, h, ht, flagged_false_not_successful]

section Assembly

variable [TopologicalSpace.SeparableSpace (Carrier (a := a) (R := R))]
variable {i l : Bool} {ε : ℝ}

private abbrev H := ReachedPressureEvents.hilbert a R
private abbrev markTime (l : Bool) (R : ℝ) := Body.mark l * R^3
private abbrev G := ReachedPressureEvents.labelResolution a R (markTime l R)
private abbrev event := ReachedPressureEvents.successfulEvent (B := B) R i ε

/-- The missing geometric identification, tested on the total family of
products of the physical first leg and the supplied auxiliary leg. It
only compares the positive read, since the vacancy field in Applied
makes no assertion on the two failure coordinates. -/
def VacancyIntertwiner {aux : Hilbert} (split : Split x.H aux (H (a := a) (R := R)))
    (l : Bool) : Prop :=
  ∀ u z, ReachedPositiveAnalysis.read a R (split.pair ((a.read.vac - outer x.o x.o) u) z) =
    ReachedPositiveAnalysis.read a R (ReachedPressureEvents.vacancy a R (markTime l R) (split.pair u z))

private theorem vacancy_intertwines {aux : Hilbert}
    (split : Split x.H aux (H (a := a) (R := R))) (h : VacancyIntertwiner split l) :
    (ReachedPositiveAnalysis.read a R).comp (split.left.pull (a.read.vac - outer x.o x.o)) =
      (ReachedPositiveAnalysis.read a R).comp (ReachedPressureEvents.vacancy a R (markTime l R)) := by
  apply onTotal (QG.Witness.pairTotal split)
  rintro ⟨u, z⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [split.first]
  exact h u z

private def vacancyPull {aux : Hilbert} (split : Split x.H aux (H (a := a) (R := R))) :
    Op (H (a := a) (R := R)) := split.left.pull (a.read.vac - outer x.o x.o)

private theorem vacancy_read {aux : Hilbert}
    (split : Split x.H aux (H (a := a) (R := R))) (h : VacancyIntertwiner split l) (v : Carrier) :
    ReachedPositiveAnalysis.read a R (vacancyPull split v) =ᵐ[sectionMeasure a R] fun p =>
      if (labelAt (markTime l R) p).2.2.2.2.2.1 then
        classified a true true (ReachedPositiveAnalysis.read a R v p)
      else 0 := by
  have hh := DFunLike.congr_fun (vacancy_intertwines split h) v
  change ReachedPositiveAnalysis.read a R (vacancyPull split v) =
    ReachedPositiveAnalysis.read a R (ReachedPressureEvents.vacancy a R (markTime l R) v) at hh
  rw [hh]
  exact ReachedPressureEvents.vacancy_read a R (markTime l R) v

/-- The condition on physical tensor pairs is equivalent to the vacancy
identity on the full ambient read. -/
theorem vacancyIntertwiner_iff {aux : Hilbert}
    (split : Split x.H aux (H (a := a) (R := R))) :
    VacancyIntertwiner split l ↔ ∀ v : Carrier,
      ReachedPositiveAnalysis.read a R (split.left.pull (a.read.vac - outer x.o x.o) v)
        =ᵐ[sectionMeasure a R] fun p =>
          if (labelAt (markTime l R) p).2.2.2.2.2.1 then
            classified a true true (ReachedPositiveAnalysis.read a R v p)
          else 0 := by
  refine ⟨vacancy_read split, ?_⟩
  intro h u z
  have hz := Lp.ext ((h (split.pair u z)).trans
    (ReachedPressureEvents.vacancy_read a R (markTime l R) (split.pair u z)).symm)
  rwa [split.first] at hz

private theorem successful_read {aux : Hilbert}
    (split : Split x.H aux (H (a := a) (R := R))) (h : VacancyIntertwiner split l) (v : Carrier) :
    ReachedPositiveAnalysis.read a R
      ((G (a := a) (R := R) (l := l)).P (event (B := B) (R := R) (i := i) (ε := ε))
        (vacancyPull split v)) =ᵐ[sectionMeasure a R] fun p =>
      fibreTest a (labelAt (markTime l R) p) (event (B := B) (R := R) (i := i) (ε := ε))
        (ReachedPositiveAnalysis.read a R v p) := by
  filter_upwards [ReachedPressureEvents.labelResolution_labels a R (markTime l R)
    (event (B := B) (R := R) (i := i) (ε := ε))
    (ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε) (vacancyPull split v),
    vacancy_read split h v] with p hp hq
  rw [hp, hq]
  exact successful_fibre_vacancy _ _


/-- Exact ordinary-to-stopped comparison on the successful positive
coefficients, before inserting any original-summand projection. -/
def StoppedOnSuccess (i l : Bool) (ε : ℝ) : Prop :=
  ∀ v : x.H.E, (fun p => fibreTest a (labelAt (markTime l R) p)
      (event (B := B) (R := R) (i := i) (ε := ε))
      (coefficient a R false (x.J v) p))
    =ᵐ[sectionMeasure a R] fun p => fibreTest a (labelAt (markTime l R) p)
      (event (B := B) (R := R) (i := i) (ε := ε))
      (coefficient a R false (f.stopped v) p)

private abbrev reached (S : OnInputs a) : Iso x.H (H (a := a) (R := R)) :=
  ReachedPositiveAnalysis.U a R (chartData S)

private def prior (S : OnInputs a) : Iso x.H (H (a := a) (R := R)) :=
  (reached S).comp (f.stopped.trans x.J.symm).toLinearIsometry

private def successfulProjection (i l : Bool) (ε : ℝ) : Op (H (a := a) (R := R)) :=
  (G (a := a) (R := R) (l := l)).P (event (B := B) (R := R) (i := i) (ε := ε))

private theorem successfulProjection_norm (v : Carrier) :
    ‖successfulProjection i l ε v‖ ^ 2 =
      ‖ReachedPositiveAnalysis.read a R (successfulProjection i l ε v)‖ ^ 2 :=
  ReachedPressureEvents.labelResolution_successful_norm a R (markTime l R) i ε v

private theorem successfulProjection_eq {u v : Carrier}
    (h : ReachedPositiveAnalysis.read a R (successfulProjection i l ε u) =
      ReachedPositiveAnalysis.read a R (successfulProjection i l ε v)) :
    successfulProjection i l ε u = successfulProjection i l ε v := by
  have hh : ReachedPositiveAnalysis.read a R (successfulProjection i l ε (u - v)) = 0 := by
    rw [map_sub, map_sub, h, sub_self]
  have hn := successfulProjection_norm (i := i) (l := l) (ε := ε) (u - v)
  rw [hh, norm_zero, zero_pow (by norm_num)] at hn
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact norm_eq_zero.mp (by nlinarith))

private theorem auxiliary (S : OnInputs a) {aux : Hilbert}
    (split : Split x.H aux (H (a := a) (R := R))) (hVac : VacancyIntertwiner split l)
    (hStop : StoppedOnSuccess (a := a) (R := R) i l ε) (v : x.H.E) :
    successfulProjection i l ε (vacancyPull split (reached S v)) =
      successfulProjection i l ε (vacancyPull split (prior S v)) := by
  apply successfulProjection_eq
  apply Lp.ext
  have hPrior : ReachedPositiveAnalysis.read a R (prior S v)
      =ᵐ[sectionMeasure a R] coefficient a R false (f.stopped v) := by
    change ReachedPositiveAnalysis.read a R (reached S (x.J.symm (f.stopped v))) =ᵐ[sectionMeasure a R] _
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (ReachedPositiveAnalysis.completeRead a R (chartData S) (x.J.symm (f.stopped v)))
  filter_upwards [successful_read (i := i) (ε := ε) split hVac (reached S v),
    successful_read (i := i) (ε := ε) split hVac (prior S v),
    ReachedPositiveAnalysis.completeRead a R (chartData S) v, hPrior, hStop v]
    with p hp hq hv hw hstop
  rw [show successfulProjection i l ε (vacancyPull split (reached S v)) =
      (G (a := a) (R := R) (l := l)).P (event (B := B) (R := R) (i := i) (ε := ε))
        (vacancyPull split (reached S v)) from rfl,
    show successfulProjection i l ε (vacancyPull split (prior S v)) =
      (G (a := a) (R := R) (l := l)).P (event (B := B) (R := R) (i := i) (ε := ε))
        (vacancyPull split (prior S v)) from rfl,
    hp, hq, hv, hw]
  exact hstop

theorem measurement (S : OnInputs a) {aux : Hilbert}
    (split : Split x.H aux (H (a := a) (R := R))) (hVac : VacancyIntertwiner split l) (v : x.H.E) :
    ‖successfulProjection i l ε (vacancyPull split (original S (reached S v)))‖ ^ 2 =
      QG.Canonical.BH.Body.success B (.bare i l) R ε (x.J v) := by
  let t := markTime l R
  let E := event (B := B) (R := R) (i := i) (ε := ε)
  let T := S.terminal
  let C := S.chart R t
  let y := T.decode R t (x.J v)
  let z := T.labels.P E (T.original y)
  have hE : MeasurableSet E := ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε
  have hz : T.original z = z := by
    change T.original (T.labels.P E (T.original y)) = _
    have hc := DFunLike.congr_fun (T.compatible E hE).eq (T.original y)
    change T.original (T.labels.P E (T.original y)) = T.labels.P E (T.original (T.original y)) at hc
    rw [hc, show T.original (T.original y) = T.original y from DFunLike.congr_fun T.originalProjection.2 y]
  have hRead : ReachedPositiveAnalysis.read a R
      (successfulProjection i l ε (vacancyPull split (original S (reached S v)))) = C.pre z := by
    apply Lp.ext
    filter_upwards [successful_read (i := i) (ε := ε) split hVac (original S (reached S v)),
      original_read S t v, C.flags E hE y] with p hp ho ht
    change ReachedPositiveAnalysis.read a R
      ((G (a := a) (R := R) (l := l)).P E (vacancyPull split (original S (reached S v)))) p = C.pre z p
    rw [hp, ht, ho]
    exact successful_fibre_active (labelAt t p) (C.pre y p)
  rw [successfulProjection_norm, hRead, C.full, hz]
  change ‖z‖ ^ 2 = (B.Y.μ t (x.J v)).real E
  rw [T.weights R t (x.J v)]
  exact (T.labels.mass (T.original y) E hE).symm

/-- Assemble the canonical inverse from the installed split and the
exact comparison on the same successful coefficients. -/
def inverse (S : OnInputs a) {aux : Hilbert} (split : Split x.H aux (H (a := a) (R := R)))
    (hR : ∀ j, active R j → B.clock.s.floor ≤ j) (hVac : VacancyIntertwiner split l)
    (hStop : StoppedOnSuccess (a := a) (R := R) i l ε) :
    QG.Canonical.BH.IdleLaw.Inverse B a i l R ε where
  aux := aux
  H := H (a := a) (R := R)
  split := split
  U := reached S
  prior := prior S
  comparison _ := rfl
  P := original S
  vac := a.read.vac
  annulus := ⟨⟨a.read.selection.1, a.read.selection.2.1⟩, a.read.selection.2.2⟩
  original := by
    have hp : IsStarProjection (original (R := R) S) :=
      transportProjection_project (H := x.H) (K := H (a := a) (R := R))
        (reached S) (sourceProjection_project (B := B) R)
    refine ⟨⟨hp.isSelfAdjoint, hp.isIdempotentElem.eq⟩, ?_⟩
    intro v
    rw [original_apply, LinearIsometry.norm_map, sourceProjection_apply hR]
    exact (x.J.symm.norm_map _).trans ((f.regular.trans f.particle).norm_map _)
  Q := vacancyPull split
  flags := rfl
  G := G
  event := event
  successful := ⟨ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε, fun _ => Iff.rfl⟩
  measurement := measurement S split hVac
  auxiliary := auxiliary S split hVac hStop

/-- The canonical application witness on the same constructed inverse. -/
def applied (S : OnInputs a) {aux : Hilbert} (split : Split x.H aux (H (a := a) (R := R)))
    (hR : ∀ j, active R j → B.clock.s.floor ≤ j) (hVac : VacancyIntertwiner split l)
    (hStop : StoppedOnSuccess (a := a) (R := R) i l ε) :
    Applied S (inverse S split hR hVac hStop) where
  read := ReachedPositiveAnalysis.read a R
  unused := ReachedPositiveAnalysis.unused a R
  outside := ReachedPositiveAnalysis.outside a R
  norm := ReachedPositiveAnalysis.normSplit a R
  originalApply v := (original_apply S v).trans (congrArg (reached S) (sourceProjection_apply hR v))
  originalRead := original_read S (markTime l R)
  completeRead := ReachedPositiveAnalysis.completeRead a R (chartData S)
  unusedRead := ReachedPositiveAnalysis.unusedRead a R (chartData S)
  outsideRead := ReachedPositiveAnalysis.outsideRead a R (chartData S)
  vacancy := vacancy_read split hVac
  labels := ReachedPressureEvents.labelResolution_labels a R (markTime l R)
  rejected := ReachedPressureEvents.labelResolution_successful_rejected a R (markTime l R) i ε

end Assembly

end QG.Scalar.Binding.ReachedAppliedAssembly
