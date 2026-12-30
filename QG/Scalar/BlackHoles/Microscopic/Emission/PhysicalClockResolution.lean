import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPlacement

/-! The original two-sided late projection and the measured key/age
resolution feed the same physical clock rotation and chart. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalClockResolution

open ClockAnalysisDilation (ClockLabel PhysicalCoordinates)
open private lateIso lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private appliedBlockProjection signedLeg from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private incl recorded recorded_measurable from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private mateAddHom from QG.Scalar.BlackHoles.Binding.Vacancies.Shift
open private reflectUpper from QG.Canonical.BlackHoles.ClockEntry

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

private abbrev M : x.H.E →+ x.H.E := mateAddHom x.θ.boundary.symmetry

private theorem inverse_commutes (U : Unitary x.H x.H) (h : Function.Commute U (M (x := x))) :
    Function.Commute U.symm (M (x := x)) := by
  intro v
  apply U.injective
  rw [U.apply_symm_apply, h, U.apply_symm_apply]

private theorem placement_mate : Function.Commute f.placement (M (x := x)) :=
  (f.symmetries f.placement (by simp)).2.2.1

private theorem binding_mate : Function.Commute f.binding (M (x := x)) :=
  (f.symmetries f.binding (by simp)).2.2.1

private theorem applied_mate (j : ℕ) (P Q : Op (B.clock.H j))
    (h : ∀ (_ : B.clock.s.floor ≤ j) u,
      ClockEntry.blockMate B.clock j (P u) = Q (ClockEntry.blockMate B.clock j u))
    (v : x.H.E) : M (appliedBlockProjection B j P v) = appliedBlockProjection B j Q (M v) := by
  by_cases hj : B.clock.s.floor ≤ j
  · let K := B.clockEntry.reversal j hj
    let R := ClockEntry.blockMate B.clock j
    let V := (lateIso B.clock j).toContinuousLinearMap
    have hPlace (u : (B.clock.H j).E) : M (V u) = V (R u) := by
      change M (f.binding.symm (f.placement.symm (B.clock.put j u))) =
        f.binding.symm (f.placement.symm (B.clock.put j (R u)))
      rw [← inverse_commutes _ (binding_mate (f := f)),
        ← inverse_commutes _ (placement_mate (f := f))]
      exact congrArg (fun a : x.H.E => f.binding.symm (f.placement.symm a)) (K.place u).symm
    have hRead (u : x.H.E) : R (V.adjoint u) = V.adjoint (M u) := by
      change R ((lateIso B.clock j).toContinuousLinearMap.adjoint u) =
        (lateIso B.clock j).toContinuousLinearMap.adjoint (M u)
      rw [lateIso_adjoint, lateIso_adjoint, binding_mate (f := f), placement_mate (f := f)]
      exact K.adjointMate _
    simp only [appliedBlockProjection, ite_eq_left hj, comp_apply]
    change M (V (P (V.adjoint v))) = V (Q (V.adjoint (M v)))
    have hc (u : (B.clock.H j).E) : R (P u) = Q (R u) := h hj u
    rw [hPlace, hc, hRead]
  · simp [appliedBlockProjection, hj]

private theorem signed_leg_mate {j : ℕ} (hj : B.clock.s.floor ≤ j) (u : (B.clock.H j).E) :
    ClockEntry.blockMate B.clock j (signedLeg B true j u) =
      signedLeg B false j (ClockEntry.blockMate B.clock j u) := by
  exact ((B.clockEntry.reversal j hj).position _ measurableSet_Ioi u).trans (by rw [reflectUpper]; rfl)

/-- The canonical reversal of the entire entered block exchanges the
original signed line projections in the physical Hilbert space. -/
theorem mate_positive (j : ℕ) (v : x.H.E) :
    M (signedLateProjection B true j v) = signedLateProjection B false j (M v) :=
  applied_mate B j _ _ (signed_leg_mate B) v

/-- The negative line cut restricted to the same original left-leg band. -/
def negativeInitialProjection (j : ℕ) : Op x.H :=
  appliedBlockProjection B j (signedLeg B false j * ClockEntry.originalJoined B.clock j)

/-- The same reversal sends the original-band refinement into the
negative line cut with the very same left-leg band. -/
theorem mate_initial (j : ℕ) (v : x.H.E) :
    M (initialLateProjection B j v) = negativeInitialProjection B j (M v) := by
  apply applied_mate B j
  intro hj u
  change ClockEntry.blockMate B.clock j
    (signedLeg B true j (ClockEntry.originalJoined B.clock j u)) =
    signedLeg B false j (ClockEntry.originalJoined B.clock j (ClockEntry.blockMate B.clock j u))
  rw [signed_leg_mate B hj, (B.clockEntry.reversal j hj).original]

theorem negative_eq_mate (j : ℕ) (v : x.H.E) :
    signedLateProjection B false j v =
      IdleLaw.mate x (signedLateProjection B true j (IdleLaw.mate x v)) := by
  have h := (mate_positive B j (M v)).symm
  change signedLateProjection B false j (M (M v)) = _ at h
  rw [show M (M v) = v from x.θ.boundary.symmetry.involutive v] at h
  exact h

theorem mate_negative (j : ℕ) (v : x.H.E) :
    M (signedLateProjection B false j v) = signedLateProjection B true j (M v) := by
  rw [negative_eq_mate B j v]
  exact x.θ.boundary.symmetry.involutive _

/-- Both signed ranges are exchanged, so their original full late
projection commutes with the physical mate on arbitrary inputs. -/
theorem late_commutes_mate (j : ℕ) : Function.Commute (lateProjection B.clock j) (M (x := x)) := by
  intro v
  rw [lateProjection_halfSum B j, add_apply, add_apply, map_add, mate_positive, mate_negative, add_comm]

/-- Membership in the two signed physical ranges is exchanged by the
mate, including the zero ranges below the clock floor. -/
theorem mate_mem_signed_range (j : ℕ) (v : x.H.E) :
    M v ∈ (signedLateProjection B false j).range ↔ v ∈ (signedLateProjection B true j).range := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨M u, ?_⟩
    change signedLateProjection B true j (M u) = v
    rw [← mate_negative B j u]
    change signedLateProjection B false j u = M v at hu
    rw [hu]
    exact x.θ.boundary.symmetry.involutive v
  · rintro ⟨u, hu⟩
    refine ⟨M u, ?_⟩
    change signedLateProjection B false j (M u) = M v
    rw [← mate_positive B j u, show signedLateProjection B true j u = v from hu]

section MateCoordinates

open private coefficientResolution coefficientResolution_mask dormantMark
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private mask from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

variable {j : ℕ} (C : PhysicalCoordinates B j)

/-- The induced mate is fixed by the physical placement and its adjoint. -/
def coefficientMate : C.K.E →+ C.K.E :=
  (incl C.place).adjoint.toLinearMap.toAddMonoidHom.comp (M.comp C.place.toLinearMap.toAddMonoidHom)

/-- Exact key/age cuts in the original coefficient measure. -/
def coefficientCut (U : Set ClockLabel) (hU : MeasurableSet U) (a : C.K.E) : C.K.E :=
  C.coordinates.symm (mask (recorded_measurable B j (measurable_snd hU)) (C.coordinates a))

theorem coefficientMate_place (a : C.K.E) :
    M (C.place a) = C.place (coefficientMate B C a) := by
  have ha : lateProjection B.clock j (C.place a) = C.place a := by
    rw [← C.full, comp_apply, adjointIso C.place]
    rfl
  change M (C.place a) = ((incl C.place).comp (incl C.place).adjoint) (M (C.place a))
  rw [C.full, late_commutes_mate B j, ha]

theorem coefficientMate_read (v : x.H.E) :
    (incl C.place).adjoint (M v) = coefficientMate B C ((incl C.place).adjoint v) := by
  apply C.place.injective
  change ((incl C.place).comp (incl C.place).adjoint) (M v) =
    C.place (coefficientMate B C ((incl C.place).adjoint v))
  rw [C.full, late_commutes_mate B j, ← C.full, comp_apply, ← coefficientMate_place]
  rfl

/-- The common key and age cuts must commute with the induced mate.
The physical place and read laws follow from the full late projection. -/
def CutMate : Prop :=
  ∀ U (hU : MeasurableSet U), Function.Commute (coefficientCut B C U hU) (coefficientMate B C)

def mateTransport (h : CutMate B C) : ClockAnalysisDilation.MateTransport B j C where
  coefficientMate := coefficientMate B C
  place := coefficientMate_place B C
  read := coefficientMate_read B C
  label U hU := h U hU

theorem resolution_mate_iff :
    (∀ U, MeasurableSet U → Function.Commute ((ClockAnalysisDilation.resolution B j C).P U)
      (M (x := x))) ↔ CutMate B C := by
  constructor
  · intro h U hU a
    have hCut (v : C.K.E) : (ClockAnalysisDilation.resolution B j C).P U (C.place v) =
        C.place (coefficientCut B C U hU v) := by
      change (ClockAnalysisDilation.extendedSpectral C.place (coefficientResolution B j C)
        (dormantMark j)).P (Prod.snd ⁻¹' U) (C.place v) = _
      rw [ClockAnalysisDilation.extendedSpectral_on_live,
        coefficientResolution_mask B j C (measurable_snd hU)]
      rfl
    apply C.place.injective
    rw [← hCut, ← coefficientMate_place, h U hU, hCut, coefficientMate_place]
  · intro h U hU v
    exact ClockAnalysisDilation.resolution_mate B j C (mateTransport B C h) hU v

end MateCoordinates

/-- The coefficient fill is required on the active dyads. On the inactive
dyads the true late projection is zero. -/
abbrev Coordinates := ∀ j ≥ B.clock.s.floor, PhysicalCoordinates B j

private def dormant (j : ℕ) : Spectral x.H ClockLabel :=
  (marginal x.F.energy (measurable_const (a := ((j, 0, 0), 0)))).spectral

variable (D : Coordinates B)

/-- Use the physical coefficient resolution above the floor and the
single dormant label at the matching dyad below it. -/
def resolution (j : ℕ) : Spectral x.H ClockLabel :=
  if hj : B.clock.s.floor ≤ j then ClockAnalysisDilation.resolution B j (D j hj) else dormant j

theorem resolution_active {j : ℕ} (hj : B.clock.s.floor ≤ j) :
    resolution B D j = ClockAnalysisDilation.resolution B j (D j hj) := dite_eq_left hj

private theorem dormant_cut (j : ℕ) (U : Set ClockLabel) :
    (dormant (x := x) j).P U = if ((j, 0, 0), 0) ∈ U then 1 else 0 := by
  change x.F.energy.P ((fun _ : ℝ => ((j, 0, 0), 0)) ⁻¹' U) = _
  by_cases h : ((j, 0, 0), 0) ∈ U
  · rw [show (fun _ : ℝ => ((j, 0, 0), 0)) ⁻¹' U = univ from by simp [h], x.F.energy.unit,
      ite_eq_left h]
  · rw [show (fun _ : ℝ => ((j, 0, 0), 0)) ⁻¹' U = ∅ from by simp [h], ite_eq_right h]
    ext v
    exact (lawZero x.F.energy MeasurableSet.empty v).mp measure_empty

theorem resolution_full (j : ℕ) {U : Set ClockLabel} (hU : MeasurableSet U) :
    Commute (lateProjection B.clock j) ((resolution B D j).P U) := by
  by_cases hj : B.clock.s.floor ≤ j
  · rw [resolution_active B D hj]
    exact ClockAnalysisDilation.resolution_full B j (D j hj) hU
  · rw [lateProjection, ite_eq_right hj]
    exact Commute.zero_left _

theorem resolution_positive (j : ℕ) {U : Set ClockLabel} (hU : MeasurableSet U) :
    Commute (signedLateProjection B true j) ((resolution B D j).P U) := by
  by_cases hj : B.clock.s.floor ≤ j
  · rw [resolution_active B D hj]
    exact ClockAnalysisDilation.resolution_positive B j (D j hj) hU
  · rw [signedLateProjection, appliedBlockProjection, ite_eq_right hj]
    exact Commute.zero_left _

theorem resolution_negative (j : ℕ) {U : Set ClockLabel} (hU : MeasurableSet U) :
    Commute (signedLateProjection B false j) ((resolution B D j).P U) := by
  have h := (resolution_full B D j hU).sub_left (resolution_positive B D j hU)
  rwa [lateProjection_halfSum B j, add_comm, add_sub_cancel_right] at h

theorem resolution_labels (j : ℕ) (v : x.H.E) :
    ∀ᵐ y ∂(resolution B D j).law v, y.1.1 = j := by
  by_cases hj : B.clock.s.floor ≤ j
  · rw [resolution_active B D hj]
    exact ClockAnalysisDilation.resolution_labels B j (D j hj) v
  · rw [resolution, dite_eq_right hj]
    have hm : MeasurableSet {y : ClockLabel | y.1.1 ≠ j} :=
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).compl
    apply ae_iff.mpr ((lawZero (dormant j) hm v).mpr ?_)
    rw [dormant_cut, ite_eq_right (by simp), zero_apply]

theorem resolution_diagonal {j : ℕ} (hj : B.clock.s.floor ≤ j) (t : ℝ) (v : x.H.E)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    ((resolution B D j).law (initialLateProjection B j (IdleLaw.lateInput f v))).real U =
      (B.Y.μ t v).real {l | l.1 = j ∧ (IdleLaw.key l, t - shift l) ∈ U} := by
  rw [resolution_active B D hj]
  exact ClockAnalysisDilation.resolution_diagonal B j (D j hj) hj t v hU

theorem resolution_mate (cuts : ∀ j hj, CutMate B (D j hj)) (j : ℕ) {U : Set ClockLabel}
    (hU : MeasurableSet U) : Function.Commute ((resolution B D j).P U) (M (x := x)) := by
  by_cases hj : B.clock.s.floor ≤ j
  · rw [resolution_active B D hj]
    exact (resolution_mate_iff B (D j hj)).mpr (cuts j hj) U hU
  · rw [resolution, dite_eq_right hj, dormant_cut]
    intro v
    split <;> simp

private theorem mate_norm (v : x.H.E) : ‖M v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪x.θ.boundary.symmetry.mate v, x.θ.boundary.symmetry.mate v⟫_ℂ).re = _
  rw [x.θ.boundary.symmetry.anti, Complex.conj_re]
  rfl

private theorem bounded_real_commutes_mate (σ : Spectral x.H ClockLabel)
    (h : ∀ U, MeasurableSet U → Function.Commute (σ.P U) (M (x := x)))
    {g : ClockLabel → ℂ} (hg : IsBoundedBorel g) (hreal : ∀ y, conj (g y) = g y) :
    Function.Commute (σ.bounded g) (M (x := x)) := by
  let T := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
  let S : Op x.H := {
    toFun := fun u => T (σ.bounded g (T u))
    map_add' u v := by simp only [map_add]
    map_smul' k u := by
      rw [T.map_smulₛₗ, map_smul, T.map_smulₛₗ, starRingEnd_self_apply]
      rfl
    cont := T.continuous.comp ((σ.bounded g).continuous.comp T.continuous) }
  have hl (v : x.H.E) : σ.law (M v) = σ.law v := by
    let _ := σ.finite (M v)
    let _ := σ.finite v
    apply finiteMeasureExt
    intro U hU
    rw [σ.mass _ _ hU, σ.mass _ _ hU, h U hU, mate_norm]
  have hS : S = σ.bounded g := by
    apply operatorDiag
    intro v
    have ha := x.θ.boundary.symmetry.anti (M v) (σ.bounded g (M v))
    change ⟪M (M v), S v⟫_ℂ = conj ⟪M v, σ.bounded g (M v)⟫_ℂ at ha
    rw [show M (M v) = v from x.θ.boundary.symmetry.involutive v, boundedDiag _ hg,
      hl, ← integral_conj] at ha
    rw [ha, boundedDiag _ hg]
    congr 1
    funext y
    exact hreal y
  intro v
  have hv := DFunLike.congr_fun hS (M v)
  change M (σ.bounded g (M (M v))) = σ.bounded g (M v) at hv
  rw [show M (M v) = v from x.θ.boundary.symmetry.involutive v] at hv
  exact hv.symm

/-- Once the common label masks are mate covariant, every real bounded
Borel multiplier has the same covariance on the original field. -/
theorem resolution_bounded_mate (cuts : ∀ j hj, CutMate B (D j hj)) (j : ℕ)
    {g : ClockLabel → ℂ} (hg : IsBoundedBorel g) (hreal : ∀ y, conj (g y) = g y) :
    Function.Commute ((resolution B D j).bounded g) (M (x := x)) :=
  bounded_real_commutes_mate (resolution B D j) (fun _ hU => resolution_mate B D cuts j hU) hg hreal

section Consumers

open RadialEmissionBank (PhysicalSources FactorInputs factorUnitary)
open PhysicalClockFactor (ColumnInputs Inputs Q ShiftInputs PlacementInputs Actions cosine sine)

variable {S : PhysicalSources x} {E : FactorInputs S}
  (C : ColumnInputs E f) (T : QG.Canonical.BH.IdleLaw.Table B)

/-- Exact original source identification, stated with the canonical
late block before viewing the projections as operators. -/
abbrev FullLate := ∀ j v, (C.defect j).source v = LateRanges.lateBlock B.clock j v

private theorem source_eq (full : FullLate B C) (j : ℕ) :
    (C.defect j).source = lateProjection B.clock j :=
  ContinuousLinearMap.ext fun v => (full j v).trans (lateProjection_apply B.clock j v).symm

/-- The canonical opening uses the actual key and age resolution. Its
source reduction comes from the same physical place and original read. -/
def inputs (full : FullLate B C) : Inputs E f :=
  PhysicalClockFactor.canonicalInputs C T (resolution B D) (fun j _ hU => by
    rw [source_eq B C full j]
    exact resolution_full B D j hU)

variable (full : FullLate B C)

/-- The real sine and cosine of the installed angle commute with the
physical mate on the full original columns. -/
theorem angular_mate (cuts : ∀ j hj, CutMate B (D j hj)) (j : ℕ) (v : x.H.E) :
    cosine (inputs B D C T full) j (M v) = M (cosine (inputs B D C T full) j v) ∧
    sine (inputs B D C T full) j (M v) = M (sine (inputs B D C T full) j v) := by
  let A := inputs B D C T full
  have hQ : Function.Commute (Q A j) (M (x := x)) := by
    change Function.Commute ((C.defect j).source) (M (x := x))
    rw [source_eq B C full j]
    exact late_commutes_mate B j
  have hc := resolution_bounded_mate B D cuts j A.cosineBorel (fun y => Complex.conj_ofReal _)
  have hs := resolution_bounded_mate B D cuts j A.sineBorel (fun y => Complex.conj_ofReal _)
  constructor
  · change (A.resolution j).bounded (fun y => (Real.cos (A.angle y) : ℂ)) (Q A j (M v)) = _
    rw [hQ v]
    exact hc (Q A j v)
  · change (A.resolution j).bounded (fun y => (Real.sin (A.angle y) : ℂ)) (Q A j (M v)) = _
    rw [hQ v]
    exact hs (Q A j v)

/-- The remaining physical covariance of an angular operator. Its mate
law is obtained separately from the common key and age masks. -/
structure AngularActions (L : Op x.H) : Prop where
  momentum : BindingRanges.MomentumMap (x := x) L
  scalar : Function.Commute L x.θ.boundary.symmetry.sign
  rotation : ∀ R : Lorentz, R.L (1, 0) = (1, 0) → Function.Commute L (x.F.boost R)

/-- Supply the angular mate fields of the rotation's action contract
from the exact physical resolution. -/
theorem actions (cuts : ∀ j hj, CutMate B (D j hj))
    (second : ∀ j, EmissionCovariance.Data (x := x) ((C.defect j).second))
    (hc : ∀ j, AngularActions (cosine (inputs B D C T full) j))
    (hs : ∀ j, AngularActions (sine (inputs B D C T full) j))
    (momentum : ∀ U : Set Space3, MeasurableSet U →
      Function.Commute f.occupied (x.F.charge.P (Prod.snd ⁻¹' U))) :
    Actions (inputs B D C T full) where
  second := second
  cosine j := ⟨(hc j).momentum, (hc j).scalar,
    fun v => (angular_mate B D C T full cuts j v).1, (hc j).rotation⟩
  sine j := ⟨(hs j).momentum, (hs j).scalar,
    fun v => (angular_mate B D C T full cuts j v).2, (hs j).rotation⟩
  occupiedMomentum := momentum

variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}

/-- Placement identifications required after the full late source, key labels and canonical
angle have been supplied by the clock. -/
structure PlacementData where
  oldImage : LateRanges.OldImage Y (Q (inputs B D C T full))
  oldTrim : ∀ j v, Q (inputs B D C T full) j v = v → LateRanges.pastTrim B.clock j v →
    Y.moving (f.occupied.symm v) = 0
  oldChains : BindingRanges.Moving oldImage
  allowed : ∀ j v, IdleLaw.allowed x (r j) (PhysicalClockFactor.admitted (inputs B D C T full) j v)
  emission : f.emission = factorUnitary E
  clock : f.clockRotation = PhysicalClockFactor.unitary (inputs B D C T full)
  final : x.J = f.finalMap
  shifts : ShiftInputs (inputs B D C T full)

/-- The actual dyad law supplies the labels of the canonical placement. -/
def placementInputs (P : PlacementData B D C T full (Y := Y)) :
    PlacementInputs (inputs B D C T full) Y T where
  fullLate := full
  oldImage := P.oldImage
  oldTrim := P.oldTrim
  oldChains := P.oldChains
  labels j v _ := resolution_labels B D j v
  allowed := P.allowed
  activated _ := rfl
  emission := P.emission
  clock := P.clock
  final := P.final
  shifts := P.shifts

/-- Install the chart using its original two projections and the all-date
measured diagonal. Date zero is available as the reference date of the
existing chart constructor. -/
def chart (P : PlacementData B D C T full (Y := Y)) (h : Actions (inputs B D C T full)) :
    QG.Canonical.BH.IdleLaw.Chart
      (PhysicalClockFactor.placement (inputs B D C T full) (placementInputs B D C T full P)) :=
  PhysicalClockFactor.chart (inputs B D C T full) (placementInputs B D C T full P) h 0
    (fun j _ hU => resolution_positive B D j hU) (negative_eq_mate B)
    (fun _ hj v _ hU => resolution_diagonal B D hj 0 v hU)

end Consumers

end QG.Scalar.Microscopic.PhysicalClockResolution
