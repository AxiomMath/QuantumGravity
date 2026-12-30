import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningSpectrum

/-! Read bounded opening controls on the original released coefficient
and on the literal unused store. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.OpeningInactiveStore

open ClockAnalysisDilation (ClockLabel)
open ReleasedClockResolution
open QG.Canonical.BH.IdleLaw (Table activeKey activated)
open QG.Canonical.OpeningAngle (block half)
open private V from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalReserveCuts
open private lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private signed_apart from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector
open private appliedBlockProjection from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves

section WeightedCoefficient

variable {H : Hilbert} {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
  {ν : Measure Y} (q : Y → X) (hq : Measurable q) (u : Lp H.E 2 ν)

private abbrev weightedLaw : Measure X :=
  (ν.withDensity (fun p => ‖u p‖ₑ ^ (2 : ℝ))).map q

include hq in
private theorem coefficient_eLpNorm {k : X → ℂ} (hk : Measurable k) :
    eLpNorm (fun p => k (q p) • u p) 2 ν = eLpNorm k 2 (weightedLaw q u) := by
  have hu := Lp.aestronglyMeasurable u
  have hm : AEStronglyMeasurable (fun p => k (q p) • u p) ν :=
    ((hk.comp hq).stronglyMeasurable.aestronglyMeasurable (μ := ν)).smul hu
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hk.aestronglyMeasurable]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  rw [weightedLaw, lintegral_map (by fun_prop) hq,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro p
  simp only [Pi.mul_apply, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_comm _ _

include hq in
private theorem coefficient_mem {k : X → ℂ} (hk : Measurable k)
    (h : MemLp k 2 (weightedLaw q u)) : MemLp (fun p => k (q p) • u p) 2 ν := by
  rw [memLp_iff, coefficient_eLpNorm q hq u hk]
  exact h

include hq in
private theorem coefficient_congr_ae {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (h : f =ᵐ[weightedLaw q u] g) :
    (fun p => f (q p) • u p) =ᵐ[ν] fun p => g (q p) • u p := by
  have h' := (ae_map_iff hq.aemeasurable
    (measurableSet_eq_fun hf hg)).mp h
  rw [ae_withDensity_iff (by fun_prop)] at h'
  filter_upwards [h'] with p heq
  by_cases hz : u p = 0
  · simp [hz]
  · have hn : ‖u p‖ₑ ^ (2 : ℝ) ≠ 0 := by simp [hz]
    rw [heq hn]

/-- Lift a scalar coefficient in its exact spectral law to the original
vector-valued section. -/
private def coefficientMap : Lp ℂ 2 (weightedLaw q u) →L[ℂ] Lp H.E 2 ν := by
  let mk (k : Lp ℂ 2 (weightedLaw q u)) :=
    (coefficient_mem q hq u (Lp.stronglyMeasurable k).measurable (Lp.memLp k)).toLp
      (fun p => k (q p) • u p)
  let L : Lp ℂ 2 (weightedLaw q u) →ₗ[ℂ] Lp H.E 2 ν :=
    { toFun := mk
      map_add' := fun f g => by
        apply Lp.ext
        have he := coefficient_congr_ae q hq u (Lp.stronglyMeasurable (f + g)).measurable
          ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable g).measurable)
          (Lp.coeFn_add f g)
        filter_upwards [(coefficient_mem q hq u (Lp.stronglyMeasurable (f + g)).measurable
            (Lp.memLp (f + g))).coeFn_toLp,
          (coefficient_mem q hq u (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp,
          (coefficient_mem q hq u (Lp.stronglyMeasurable g).measurable (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_add (mk f) (mk g), he] with p hfg hf hg hp h
        rw [hp, Pi.add_apply, hfg, hf, hg, h, Pi.add_apply, add_smul]
      map_smul' := fun z f => by
        apply Lp.ext
        have he := coefficient_congr_ae q hq u (Lp.stronglyMeasurable (z • f)).measurable
          (measurable_const.smul (Lp.stronglyMeasurable f).measurable) (Lp.coeFn_smul z f)
        filter_upwards [(coefficient_mem q hq u (Lp.stronglyMeasurable (z • f)).measurable
            (Lp.memLp (z • f))).coeFn_toLp,
          (coefficient_mem q hq u (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp,
          Lp.coeFn_smul z (mk f), he] with p hzf hf hp h
        rw [RingHom.id_apply, hp, Pi.smul_apply, hzf, hf, h]
        change (z • f (q p)) • u p = z • (f (q p) • u p)
        exact smul_assoc _ _ _ }
  exact L.mkContinuous 1 fun k => by
    change ‖mk k‖ ≤ 1 * ‖k‖
    rw [one_mul, show ‖mk k‖ = ‖k‖ by
      dsimp only [mk]
      rw [Lp.norm_toLp, coefficient_eLpNorm q hq u (Lp.stronglyMeasurable k).measurable,
        Lp.norm_def]]

private theorem coefficientMap_ae {k : X → ℂ} (hk : Measurable k)
    (hm : MemLp k 2 (weightedLaw q u)) :
    coefficientMap q hq u (sqRep (weightedLaw q u) k) =ᵐ[ν] fun p => k (q p) • u p := by
  let l := sqRep (weightedLaw q u) k
  change (coefficient_mem q hq u (Lp.stronglyMeasurable l).measurable (Lp.memLp l)).toLp
      (fun p => l (q p) • u p) =ᵐ[ν] _
  exact MemLp.coeFn_toLp _ |>.trans
    (coefficient_congr_ae q hq u (Lp.stronglyMeasurable l).measurable hk (sqCoe hm))

end WeightedCoefficient

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

local notation "Ppos" => signedLateProjection B true j
local notation "Qrel" => signedReleasedProject a hj
local notation "Cblock" => block B j

variable (R : ReleasedRead a hj)

private theorem law_native (g : LateRange a hj) :
    (openingSpectrum R).law (physicalReleased g) = nativeLaw g.val := by
  let A := openingSpectrum R
  let z := physicalReleased g
  let := A.finite z
  apply Measure.ext
  intro E hE
  have hN : ‖A.P E z‖ = ‖nativeMask a j hE g.val‖ := by
    change ‖(openingSpectrum R).P E (physicalReleased g)‖ = _
    rw [openingSpectrum_released R hE]
    exact nativePhysicalEmbedding.norm_map (lateMask hE g)
  change A.law z E = nativeLaw g.val E
  rw [nativeLaw_mask_norm _ hE, ← hN, ← A.mass z E hE, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Each bounded Borel opening control reads as the same multiplier of
the original key and age on the whole native released range. -/
theorem openingSpectrum_bounded_released {k : ClockLabel → ℂ} (hk : IsBoundedBorel k)
    (g : LateRange a hj) :
    (ambientNativeLateRead a hj ((openingSpectrum R).bounded k (physicalReleased g))).val
      =ᵐ[QG.Canonical.IncidentCalibration.TerminalDecoder.sectionMeasure a (r j)]
      fun p => k (nativeLabel p) • g.val p := by
  let A := openingSpectrum R
  let z := physicalReleased g
  let U := lateRead a hj ∘L (V B j).adjoint
  have hU (v : x.H.E) : U v = (ambientNativeLateRead a hj v).val := rfl
  have hLaw : A.law z = weightedLaw nativeLabel g.val := law_native R g
  let ν := QG.Canonical.IncidentCalibration.TerminalDecoder.sectionMeasure a (r j)
  have hcalc (μ : Measure ClockLabel) (hμ : μ = weightedLaw nativeLabel g.val)
      [IsFiniteMeasure μ] (L : Lp ℂ 2 μ →L[ℂ] Native a j)
      (hL : ∀ E (hE : MeasurableSet E),
        L (sqRep μ (ind E)) = nativeMask a j hE g.val) :
      L (sqRep μ k) =ᵐ[ν] fun p => k (nativeLabel p) • g.val p := by
    subst μ
    let C := coefficientMap nativeLabel nativeLabel_measurable g.val
    have heq : L = C := by
      apply onTotal (indTotal _)
      intro E
      rw [hL E.val E.property]
      apply Lp.ext
      filter_upwards [nativeMask_ae a j E.property g.val,
        coefficientMap_ae nativeLabel nativeLabel_measurable g.val (indBB E.property).1
          (bbLp _ (indBB E.property))] with p hp hc
      rw [hp, hc]
      by_cases ht : nativeLabel p ∈ E.val <;> simp [ind, ht]
    rw [heq]
    exact coefficientMap_ae nativeLabel nativeLabel_measurable g.val hk.1 (bbLp _ hk)
  let := A.finite z
  let D := (fromSpectral A).repr z
  let L := U.comp D.iso.toContinuousLinearMap
  change U (A.bounded k z) =ᵐ[ν] _
  rw [boundedEval A hk]
  change L (sqRep (A.law z) k) =ᵐ[ν] _
  apply hcalc (A.law z) hLaw L
  intro E hE
  change U ((fromSpectral A).eval (ind E) z) = _
  rw [(fromSpectral A).indicator hE, hU]
  change (ambientNativeLateRead a hj ((openingSpectrum R).P E (physicalReleased g))).val = _
  rw [openingSpectrum_released R hE, ambientNativeLateRead_released]
  rfl

private theorem bounded_opening_positive {k : ClockLabel → ℂ} (hk : IsBoundedBorel k)
    {v : x.H.E} (hv : Ppos v = v) :
    Ppos ((openingSpectrum R).bounded k v) = (openingSpectrum R).bounded k v := by
  have hp := signedLateProjection_project B true j
  have he := clockProjection_boundedCommutes (openingSpectrum R)
    ⟨hp.2, hp.1⟩ (fun _ hU => openingSpectrum_positive R hU) hk
  simpa only [mul_apply_eq_comp, hv] using DFunLike.congr_fun he.eq v

private theorem bounded_released_as_released {k : ClockLabel → ℂ} (hk : IsBoundedBorel k)
    (g : LateRange a hj) :
    physicalReleased (ambientNativeLateRead a hj ((openingSpectrum R).bounded k (physicalReleased g))) =
      (openingSpectrum R).bounded k (physicalReleased g) := by
  rw [← signedReleasedProject_positive
    (bounded_opening_positive R hk (physicalReleased_positive g))]
  have hQ := clockProjection_boundedCommutes (openingSpectrum R) signedReleasedProject_star
    (fun _ hE => InactiveOpeningSpectrum.reduces _ _ _ _ _ hE) hk
  exact (DFunLike.congr_fun hQ.eq (physicalReleased g)).trans
    (congrArg ((openingSpectrum R).bounded k) (signedReleasedProject_onReleased g))

/-- On the literal cutoff store, the opening multiplier has the scalar
value at the one inactive label. -/
theorem openingSpectrum_bounded_store {k : ClockLabel → ℂ} (hk : IsBoundedBorel k)
    (v : physicalPositiveReserve a hj) :
    (openingSpectrum R).bounded k v.val = k (inactiveLabel j) • v.val := by
  have hv := (mem_physicalPositive v.val).mp v.property.1
  apply InactiveOpeningSpectrum.bounded_dormant _ _ _ _ _ hk
  rw [signedReleasedProject_positive hv, ambientNativeLateRead_reserve v]
  exact nativePhysicalEmbedding.map_zero

/-- The two literal reads of a bounded opening control on any entered
positive vector, with no restriction to the released summand. -/
theorem openingSpectrum_bounded_reads {k : ClockLabel → ℂ} (hk : IsBoundedBorel k)
    (v : x.H.E) (hv : Ppos v = v) :
    let C := a.released.completed j hj
    let y := (openingSpectrum R).bounded k v
    (C.positive true (Cblock y) =ᵐ[(a.released.placement (r j)).labelMeasure.prod volume]
      fun p => k (nativeLabel p) • C.positive true (Cblock v) p) ∧
    C.store (Cblock y) = k (inactiveLabel j) • C.store (Cblock v) := by
  let A := openingSpectrum R
  let g := ambientNativeLateRead a hj v
  let s : physicalPositiveReserve a hj := ⟨physicalReserveProject hj v, physicalReserveProject_mem v⟩
  let g' := ambientNativeLateRead a hj (A.bounded k (physicalReleased g))
  let U := lateRead a hj ∘L (V B j).adjoint
  let C := a.released.completed j hj
  let Z := C.store ∘L (V B j).adjoint
  have hU (z : x.H.E) : U z = (ambientNativeLateRead a hj z).val := rfl
  have hZ (z : x.H.E) : Z z = C.store (Cblock z) := by
    change C.store ((V B j).adjoint z) = _
    rw [lateIso_adjoint]
    rfl
  have hsplit : physicalReleased g + s.val = v :=
    physicalPositive_native_add_reserve ⟨v, (mem_physicalPositive v).mpr hv⟩
  have hacted : A.bounded k v = physicalReleased g' + k (inactiveLabel j) • s.val := by
    rw [← hsplit, map_add, openingSpectrum_bounded_store R hk s]
    exact congrArg (· + k (inactiveLabel j) • s.val) (bounded_released_as_released R hk g).symm
  have hread : (ambientNativeLateRead a hj (A.bounded k v)).val = g'.val := by
    rw [← hU, hacted, map_add, map_smul, hU, hU, ambientNativeLateRead_released,
      ambientNativeLateRead_reserve s]
    simp
  constructor
  · rw [positive_coefficient _ (bounded_opening_positive R hk hv), positive_coefficient _ hv, hread]
    exact openingSpectrum_bounded_released R hk g
  · change C.store (Cblock (A.bounded k v)) = _
    have hzero (l : LateRange a hj) : Z (physicalReleased l) = 0 :=
      (hZ _).trans (released_store_zero l)
    have hstore : Z v = Z s.val := by
      rw [← hsplit, map_add, hzero, zero_add]
    rw [← hZ, ← hZ, hacted, map_add, map_smul, hzero, zero_add, hstore]

private abbrev cosAngle (T : Table B) (y : ClockLabel) : ℂ :=
  Real.cos (activated B T y.1 y.2)

private abbrev sinAngle (T : Table B) (y : ClockLabel) : ℂ :=
  Real.sin (activated B T y.1 y.2)

private theorem late_fixed_of_positive {v : x.H.E} (hv : Ppos v = v) :
    lateProjection B.clock j v = v := by
  have hneg := DFunLike.congr_fun (signed_apart (B := B) (j := j)) v
  have hz : signedLateProjection B false j v = 0 := by
    simpa only [mul_apply_eq_comp, hv, zero_apply] using hneg
  rw [lateProjection_halfSum, add_apply, hv, hz, add_zero]

/-- Install the canonical opening on the same full late projection as the
common placement, using its registered spectrum and angular operators. -/
theorem openingAngleData (T : Table B)
    (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
    (σ : ℕ → Spectral x.H ClockLabel)
    (hσ : ∀ j (hj : B.clock.s.floor ≤ j), σ j = openingSpectrum (reads j hj))
    (cosine sine : ℕ → Op x.H)
    (hc : ∀ j, cosine j = (σ j).bounded (cosAngle T) * lateProjection B.clock j)
    (hs : ∀ j, sine j = (σ j).bounded (sinAngle T) * lateProjection B.clock j) :
    QG.Canonical.OpeningAngle.Data a (activeKey B) (activated B T)
      (signedLateProjection B true) cosine sine σ where
  physical j v := (half_eq_signed v).symm
  rectangles j hj v hv s hs I hI := by
    rw [hσ j hj]
    exact openingSpectrum_rectangles (reads j hj) v hv hs hI
  mirror j v hv s _ I hI := by
    by_cases hj : B.clock.s.floor ≤ j
    · rw [hσ j hj]
      exact openingSpectrum_mate (reads j hj) ((measurableSet_singleton s).prod hI) v
    · have hz : v = 0 := by
        simpa only [signedLateProjection, appliedBlockProjection, ite_eq_right hj, zero_apply] using hv.symm
      subst v
      change (σ j).P ({s} ×ˢ I) (QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry 0) =
        QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry ((σ j).P ({s} ×ˢ I) 0)
      simp only [map_zero]
  working j hj v hv := by
    have hC := (openingSpectrum_bounded_reads (reads j hj) (activated_cosine_borel T) v hv).1
    have hS := (openingSpectrum_bounded_reads (reads j hj) (activated_sine_borel T) v hv).1
    simp only [hc j, hs j, mul_apply_eq_comp, late_fixed_of_positive hv, hσ j hj]
    filter_upwards [hC, hS] with p hCos hSin
    exact ⟨hCos, hSin⟩
  stored j hj v hv := by
    have hC := (openingSpectrum_bounded_reads (reads j hj) (activated_cosine_borel T) v hv).2
    have hS := (openingSpectrum_bounded_reads (reads j hj) (activated_sine_borel T) v hv).2
    simp only [hc j, hs j, mul_apply_eq_comp, late_fixed_of_positive hv, hσ j hj]
    refine ⟨?_, ?_⟩
    · simpa only [cosAngle, inactiveLabel_activated T j, Real.cos_zero, Complex.ofReal_one,
        one_smul] using hC
    · simpa only [sinAngle, inactiveLabel_activated T j, Real.sin_zero, Complex.ofReal_zero,
        zero_smul] using hS

end QG.Scalar.Microscopic.OpeningInactiveStore
