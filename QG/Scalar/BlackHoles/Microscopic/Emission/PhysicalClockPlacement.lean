import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor
import QG.Scalar.BlackHoles.Microscopic.Clocks.AgeMultipliers
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw
import QG.Scalar.BlackHoles.Microscopic.Emission.InstalledOrbit

/-! Consumers of the physical clock factor on the exact late spectrum and
its positive original-band refinement. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalClockFactor

open RadialEmissionBank (PhysicalSources FactorInputs factorUnitary physicalLevels
  physicalLevel_reads physicalLevel_radial physicalChain physicalChain_across)
open private transported from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
  {f : Factors x} (A : Inputs E f)

abbrev admitted (j : ℕ) : Op x.H := (A.defect j).admitted
abbrev reserve (j : ℕ) : Op x.H := (A.defect j).reserve
abbrev second (j : ℕ) : Op x.H := (A.defect j).second

/-- Emission-chain hypotheses on the same copies, including the full admitted enclosure and
the head match by dyad. -/
structure ShiftInputs (A : Inputs E f) : Prop where
  admittedRules : ∀ j, EmissionCovariance.Data (x := x) (admitted A j)
  defectRules : ∀ j, EmissionCovariance.Data (x := x) (reserve A j)
  secondRules : ∀ j, EmissionCovariance.Data (x := x) (second A j)
  defectHead : ∀ j, E.source.level 0 (j, false) = reserve A j * (reserve A j).adjoint
  clockHead : ∀ j, E.source.level 0 (j, true) * admitted A j = admitted A j
  clockAcross : ∀ k j l m,
    E.source.level k (j, true) * (physicalLevels S true).level l m = 0
  targetHead : ∀ j, (physicalLevels S true).level 0 j =
    pullOp f.emission.symm (E.source.level 0 (j, true) + E.source.level 0 (j, false))
  earlier : ∀ U ∈ [f.placement, f.binding, f.occupied], ∀ k j v,
    (∀ side, U (E.source.level k (j, side) v) = E.source.level k (j, side) v) ∧
    U ((physicalLevels S true).level k j v) = (physicalLevels S true).level k j v

private theorem reserve_norm (j : ℕ) (v : x.H.E) : ‖reserve A j v‖ = ‖Q A j v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ← (reserve A j).adjoint_inner_right, ← (Q A j).adjoint_inner_right,
    (A.defect j).sourceProjection.isSelfAdjoint.adjoint_eq]
  exact congrArg (fun T : Op x.H => (⟪v, T v⟫_ℂ).re)
    ((A.defect j).reserveSource.trans (A.defect j).sourceProjection.isIdempotentElem.eq.symm)

private theorem reserve_vacancy (h : ShiftInputs A) (j : ℕ) (v : x.H.E) :
    (EmissionBanks.depthPatch x (false, j) 0).reads (reserve A j v) := by
  have hs := (BindingCompletion.head_laws (Q A j) (reserve A j)
    (A.defect j).sourceProjection (reserve_norm A j)).1
  have he : (physicalLevels S false).level 0 j (reserve A j v) = reserve A j v := by
    rw [← E.defectLevel, h.defectHead]
    change reserve A j (((reserve A j).adjoint * reserve A j) v) = reserve A j v
    rw [show (reserve A j).adjoint * reserve A j = Q A j from (A.defect j).reserveSource]
    exact DFunLike.congr_fun hs v
  rw [← he]
  exact physicalLevel_reads S false 0 j (reserve A j v)

private theorem output_vacancy (emission : f.emission = factorUnitary E) (j : ℕ) (v : x.H.E) :
    (EmissionBanks.depthPatch x (true, j) 0).reads (f.emission (second A j v)) := by
  rw [emission, transported A j v, ← A.targetHead j v]
  exact physicalLevel_reads S true 0 j (E.head (second A j v))

def laterVacancies (h : ShiftInputs A) (emission : f.emission = factorUnitary E) :
    LaterVacancies f (reserve A) (second A) :=
  EmissionBanks.laterVacancies x f (reserve A) (second A)
    (reserve_vacancy A h) (output_vacancy A emission)

/-- All physical radial reads and the unordered completion formula use
the exact chains from the emission factor. -/
def shifts (h : ShiftInputs A) (emission : f.emission = factorUnitary E) :
    EmissionShift.Data (laterVacancies A h emission) (admitted A) where
  defectRules := h.defectRules
  admittedRules := h.admittedRules
  secondRules := h.secondRules
  IZ := E.source.shift
  IB := (physicalLevels S true).shift
  source := E.source.chain E.sourceActions
  target := physicalChain S true
  defectHead := h.defectHead
  clockHead := h.clockHead
  across k j l m side := by
    cases side
    · change E.source.level k (j, false) * (physicalLevels S true).level l m = 0
      rw [E.defectLevel]
      exact physicalChain_across S k j l m
    · exact h.clockAcross k j l m
  targetHead := h.targetHead
  patch out j d := EmissionBanks.depthPatch x (out, j) d
  patchWithin out j d := EmissionBanks.depthWithin x (out, j) d
  patchApart out j d e hne := EmissionBanks.depthApart x
    (i := ((out, j), d)) (j := ((out, j), e)) (fun he => hne (congrArg Prod.snd he))
  defectCopy j k v := by
    change (EmissionBanks.depthPatch x (false, j) k).reads (E.source.level k (j, false) v)
    rw [E.defectLevel]
    exact physicalLevel_reads S false k j v
  targetCopy j k v := physicalLevel_reads S true k j v
  profiles out j _ := RadialEmissionBank.profiles (out, j)
  defectRadial j k v := by
    change (RadialEmissionBank.profiles (false, j)).reads x (E.source.level k (j, false) v)
    rw [E.defectLevel]
    exact physicalLevel_radial S false k j v
  targetRadial j k v := physicalLevel_radial S true k j v
  earlier := h.earlier
  completion v := by
    refine ⟨E.enclosure v, E.sourceSum v, ?_⟩
    rw [emission]
    exact (BindingCompletion.completion (RadialEmissionBank.completion E)).2.2 v

variable {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}

/-- The canonical opening supplies both bounded Borel controls directly.
The source-reduction law is still on the supplied physical resolution. -/
def canonicalInputs (C : ColumnInputs E f) (T : QG.Canonical.BH.IdleLaw.Table B)
    (σ : ℕ → Spectral x.H Label)
    (reduces : ∀ j U, MeasurableSet U → Commute (C.defect j).source ((σ j).P U)) : Inputs E f where
  toColumnInputs := C
  resolution := σ
  angle y := QG.Canonical.BH.IdleLaw.activated B T y.1 y.2
  cosineBorel := activated_cosine_borel T
  sineBorel := activated_sine_borel T
  reduces := reduces

/-- The physical data referred to by the canonical clock placement. The
equalities identify the actual earlier and final maps and full spectrum. -/
structure PlacementInputs (A : Inputs E f) (M : Body.Assignment f p)
    (T : QG.Canonical.BH.IdleLaw.Table B) where
  fullLate : ∀ j v, Q A j v = LateRanges.lateBlock B.clock j v
  oldImage : LateRanges.OldImage M (Q A)
  oldTrim : ∀ j v, Q A j v = v → LateRanges.pastTrim B.clock j v →
    M.moving (f.occupied.symm v) = 0
  oldChains : Moving oldImage
  labels : ∀ j v, Q A j v = v → ∀ᵐ y ∂(A.resolution j).law v, y.1.1 = j
  allowed : ∀ j v, QG.ScalarModel.BH.IdleLaw.allowed x (r j) (admitted A j v)
  activated : ∀ y, A.angle y = QG.Canonical.BH.IdleLaw.activated B T y.1 y.2
  emission : f.emission = factorUnitary E
  clock : f.clockRotation = unitary A
  final : x.J = f.finalMap
  shifts : ShiftInputs A

variable (P : PlacementInputs A M T)

/-- The canonical placement uses the same full late projection, angular
multipliers, two physical banks and original field identification. -/
def placement : QG.Canonical.BH.IdleLaw.Placement M T where
  Q := Q A
  late j := ⟨(A.defect j).sourceProjection.isSelfAdjoint,
    (A.defect j).sourceProjection.isIdempotentElem⟩
  apart := A.apart
  fullLate := P.fullLate
  oldImage := P.oldImage
  oldTrim := P.oldTrim
  oldChains := P.oldChains
  sigma := A.resolution
  signs := P.labels
  A := admitted A
  root j := (A.defect j).root
  D₀ := reserve A
  place j := ⟨(A.defect j).supported, (A.defect j).contraction,
    (A.defect j).root_nonnegative, (A.defect j).root_sq, (A.defect j).reserveSource,
    (A.defect j).apart, fun v => ⟨P.allowed j v, vacancy_copyRange _ (reserve_vacancy A P.shifts j v)⟩⟩
  second := second A
  complete j v := ⟨rfl, vacancy_copyRange _ (output_vacancy A P.emission j v)⟩
  laterVacancies := laterVacancies A P.shifts P.emission
  shifts := shifts A P.shifts P.emission
  I := image A
  image j v := by rw [P.emission]; exact installedImage_apply _ _ _ _
  cosine := cosine A
  sine := sine A
  angle j := by
    have ha : A.angle = fun y => QG.Canonical.BH.IdleLaw.activated B T y.1 y.2 := funext P.activated
    constructor
    · change (A.resolution j).bounded (fun y => (Real.cos (A.angle y) : ℂ)) * Q A j = _
      rw [ha]
    · change (A.resolution j).bounded (fun y => (Real.sin (A.angle y) : ℂ)) * Q A j = _
      rw [ha]
  turn j v w := by rw [P.clock]; exact columns A j v w
  rest v hv := by rw [P.clock]; exact (fixes_complement A v hv).1
  originalImage j v := by rw [P.emission]; exact original_fixed A j v
  assigned j v := by
    rw [stopped_to_final P.final, f.occupied.apply_symm_apply, P.clock, P.emission]
    simpa only [map_zero, add_zero, sub_zero] using (relative_columns A j v 0).1

/-- The remaining diagonal spectral input is an equality at one reference
date on the same positive original-band projection. -/
def chart (h : Actions A) (t₀ : ℝ)
    (reduces : ∀ j U, MeasurableSet U →
      Commute (signedLateProjection B true j) ((A.resolution j).P U))
    (negativeMate : ∀ j v, signedLateProjection B false j v =
      QG.ScalarModel.BH.IdleLaw.mate x (signedLateProjection B true j (QG.ScalarModel.BH.IdleLaw.mate x v)))
    (diagonal : ∀ j ≥ B.clock.s.floor, ∀ v U, MeasurableSet U →
      ((A.resolution j).law (initialLateProjection B j (QG.ScalarModel.BH.IdleLaw.lateInput f v))).real U =
        (B.Y.μ t₀ v).real {l | l.1 = j ∧ (QG.ScalarModel.BH.IdleLaw.key l, t₀ - shift l) ∈ U}) :
    QG.Canonical.BH.IdleLaw.Chart (placement A P) where
  positive := signedLateProjection B true
  initial := initialLateProjection B
  summand j := ⟨initialLateProjection_project B j, initialLateProjection_positive B j, reduces j⟩
  halves j := ⟨signedLateProjection_project B true j, fun v => ⟨by
    change Q A j v = _
    rw [P.fullLate, ← lateProjection_apply, lateProjection_halfSum B j, add_apply, negativeMate],
    (P.shifts.admittedRules j).mate v⟩⟩
  source j hj v := initialLateProjection_source B hj v
  signs j v := ⟨(h.cosine j).mate v, (h.sine j).mate v⟩
  diagonal := clockDiagonal_of_reference B (placement A P) t₀ diagonal

end QG.Scalar.Microscopic.PhysicalClockFactor
