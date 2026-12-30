import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibrePlacement

/-! Exact key–age cuts, the remaining physical coordinate comparison,
and the positive reserve for extending the measured chart. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)
open QG.Canonical.ReleasedColumn (ReleaseIndex)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel Keys PhysicalCoordinates coefficientMeasure label positiveRead)
open PhysicalClockMateCuts (Coefficients)
open PhysicalClockAngularActions (FibreAction)
open private ageBranch ageBranch_measurable recorded recorded_measurable mask maskValue_ae
  positiveEvent positiveEvent_measurable ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private clockKeys from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw
open private branchEmbedding from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibrePlacement
open private cut from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

/-- The existing binding completion supplies native dyad support before coding. -/
theorem nativeLate_dyad (g : LateRange a hj) :
    ∀ᵐ p : ReleaseIndex ∂sectionMeasure a (r j), p.1.1.1 ≠ j → g.val p = 0 := by
  let C := a.released.completed j hj
  obtain ⟨v,hv⟩ := g.property
  have hc : g.val ∈ Set.range C.coefficient := by
    use cut (B := B) j v
    exact hv
  rw [C.full] at hc
  exact QG.Scalar.Binding.ReachedDyadSupport.completed_support _ j g.val hc

/-- The minimal support premise applies only to the true native dyad and
only where the released coefficient carries mass. -/
theorem nativeKeySupport_iff_dyad :
    NativeKeySupport a hj ↔ ∀ g : LateRange a hj,
      ∀ᵐ p : ReleaseIndex ∂sectionMeasure a (r j), p.1.1.1 = j →
        (BH.total p.1.1, p.1.1.2.2.1) ∉ clockKeys B j → g.val p = 0 := by
  rw [nativeKeySupport_iff_ae]
  apply forall_congr'
  intro g
  have hm (p : ReleaseIndex) (hd : p.1.1.1 = j) :
      nativeLabel p ∈ matchedKeys B j ↔ (BH.total p.1.1, p.1.1.2.2.1) ∈ clockKeys B j := by
    rw [matchedKeys, mem_iUnion]
    · constructor
      · rintro ⟨k,hk⟩
        have he := congrArg Prod.snd (show (nativeLabel p).1 = (j,k.val.1,k.val.2) from hk)
        change (BH.total p.1.1,p.1.1.2.2.1) = k.val at he
        rw [he]
        exact k.property
      · intro hk
        exact ⟨⟨_,hk⟩, Prod.ext hd rfl⟩
  constructor
  · intro h
    filter_upwards [h] with p hp hd hk
    exact hp (fun hmem => hk ((hm p hd).mp hmem))
  · intro h
    filter_upwards [h, nativeLate_dyad g] with p hp hd hn
    by_cases hEq : p.1.1.1 = j
    · exact hp hEq (fun hk => hn ((hm p hEq).mpr hk))
    · exact hd hEq

/-- Raw label support on the exact native dyad is a sufficient stronger
supplier. It transports without changing the age or centre measure. -/
theorem nativeKeySupport_of_raw
    (h : ∀ᵐ q : Front.Fine ∂(a.released.placement (r j)).labelMeasure, q.1.1 = j →
      (BH.total q.1, q.1.2.2.1) ∈ clockKeys B j) : NativeKeySupport a hj := by
  apply nativeKeySupport_iff_dyad.mpr
  intro g
  have hr := (Measure.quasiMeasurePreserving_fst
    (μ := (a.released.placement (r j)).labelMeasure)
    (ν := (volume : Measure (ℝ × Space3)))).ae h
  filter_upwards [hr] with p hp hd hmiss
  exact (hmiss (hp hd)).elim

variable [SFinite (a.released.placement (r j)).labelMeasure]

private theorem packed_eq_of_branches {b b' : Coefficients B j}
    (h : ∀ s k, ∀ᵐ u ∂lateAgeMeasure B j,
      b (ageBranch B j (s,k) u) = b' (ageBranch B j (s,k) u)) : b = b' := by
  apply Lp.ext
  apply Measure.ae_sum_iff.mpr
  rintro ⟨s,k⟩
  exact (branchEmbedding (s,k)).ae_map_iff.mpr (h s k)

/-- Every measurable key–age indicator commutes with the literal packing.
In particular this covers the fixed-centre key–age cuts used by the opening. -/
theorem packedCoefficients_mask (code : NativeCode a j) (g : LateRange a hj)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    packedCoefficients code (lateMask hU g) = installedMask B j hU (packedCoefficients code g) := by
  apply packed_eq_of_branches
  intro s k
  have hle : (lateAgeMeasure B j).map (ageBranch B j (s,k)) ≤ coefficientMeasure B j :=
    Measure.le_sum
      (fun p : Bool × Keys B j => (lateAgeMeasure B j).map (ageBranch B j p)) (s,k)
  have hr := ae_eq_comp (ageBranch_measurable B j (s,k)).aemeasurable
    ((maskValue_ae (packedCoefficients code g)
      (recorded_measurable B j (measurable_snd hU))).filter_mono (ae_mono hle))
  filter_upwards [packedCoefficients_ae_branch code (lateMask hU g) s k,
    packedCoefficients_ae_branch code g s k, nativeSection_mask k g.val hU, hr]
    with u h₁ h₂ h₃ h₄
  change installedMask B j hU (packedCoefficients code g) (ageBranch B j (s,k) u) =
    (recorded B j ⁻¹' (Prod.snd ⁻¹' U)).indicator (packedCoefficients code g)
      (ageBranch B j (s,k) u) at h₄
  rw [h₁,h₄]
  change nativeSection k (lateMask hU g).val u = _ at h₃
  have ha : ageBranch B j (s,k) u ∈ recorded B j ⁻¹' (Prod.snd ⁻¹' U) ↔
      label B j k u ∈ U := Iff.rfl
  by_cases he : label B j k u ∈ U
  · rw [indicator_of_mem (ha.mpr he) _, h₂, h₃, ite_eq_left he]
  · rw [indicator_of_notMem (fun h => he (ha.mp h)) _, h₃, ite_eq_right he, map_zero, ite_self]

/-- A recorded event carries its exact native mass on the matched keys. -/
theorem packedCoefficients_event_on_keys (code : NativeCode a j) (g : LateRange a hj)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    (∫⁻ p in recorded B j ⁻¹' (Prod.snd ⁻¹' U),
      ‖packedCoefficients code g p‖ₑ ^ (2 : ℝ) ∂coefficientMeasure B j) =
        nativeLaw g.val (U ∩ matchedKeys B j) := by
  let S := recorded B j ⁻¹' (Prod.snd ⁻¹' U)
  have hS : MeasurableSet S := recorded_measurable B j (measurable_snd hU)
  have he : (∫⁻ p in S, ‖packedCoefficients code g p‖ₑ ^ (2 : ℝ) ∂coefficientMeasure B j) =
      ENNReal.ofReal (‖installedMask B j hU (packedCoefficients code g)‖ ^ 2) := by
    rw [ofReal_norm_sq_L2, ← lintegral_indicator hS]
    apply lintegral_congr_ae
    filter_upwards [maskValue_ae (packedCoefficients code g) hS] with p hp
    change mask hS (packedCoefficients code g) p = S.indicator (packedCoefficients code g) p at hp
    change _ = ‖mask hS (packedCoefficients code g) p‖ₑ ^ (2 : ℝ)
    rw [hp]
    by_cases hm : p ∈ S
    · simp [indicator_of_mem hm]
    · simp [indicator_of_notMem hm]
  rw [he, ← packedCoefficients_mask code g hU, packedCoefficients_sq]
  change nativeLaw (nativeMask a j hU g.val) (matchedKeys B j) = _
  rw [nativeLaw_mask, Measure.restrict_apply (matchedKeys_measurable B j), inter_comm]

/-- Under native key support the measured installation preserves every
joint key–age event, with no full positive reserve involved. -/
theorem measuredPlace_event (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
    (g : LateRange a hj) {U : Set ClockLabel} (hU : MeasurableSet U) :
    (∫⁻ p in recorded B j ⁻¹' (Prod.snd ⁻¹' U),
      ‖measuredEmbedding code hKeys g p‖ₑ ^ (2 : ℝ) ∂coefficientMeasure B j) = nativeLaw g.val U := by
  change (∫⁻ p in recorded B j ⁻¹' (Prod.snd ⁻¹' U),
    ‖packedCoefficients code g p‖ₑ ^ (2 : ℝ) ∂coefficientMeasure B j) = _
  rw [packedCoefficients_event_on_keys code g hU, ← Measure.restrict_apply hU,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hKeys g))]

/-- A concrete coefficient action intertwines on the measured range when
its original native slice action and the fibre-code comparison both hold. -/
theorem packedCoefficients_fibreAction (code : NativeCode a j) (L : FibreAction B (j := j))
    (T : LateRange a hj → LateRange a hj)
    (A : ∀ k : Keys B j, ℝ → (NativeFibre a k →L[ℂ] NativeFibre a k))
    (hNative : ∀ g k, ∀ᵐ u ∂lateAgeMeasure B j,
      nativeSection k (T g).val u = A k u (nativeSection k g.val u))
    (hCode : ∀ k, ∀ᵐ u ∂lateAgeMeasure B j, ∀ z : NativeFibre a k,
      code k (A k u z) = L.fibre (ageBranch B j (true,k) u) (code k z))
    (g : LateRange a hj) :
    packedCoefficients code (T g) = L.apply (packedCoefficients code g) := by
  apply packed_eq_of_branches
  intro s k
  have hle : (lateAgeMeasure B j).map (ageBranch B j (s,k)) ≤ coefficientMeasure B j :=
    Measure.le_sum
      (fun p : Bool × Keys B j => (lateAgeMeasure B j).map (ageBranch B j p)) (s,k)
  have hr := ae_eq_comp (ageBranch_measurable B j (s,k)).aemeasurable
    ((L.read (packedCoefficients code g)).filter_mono (ae_mono hle))
  filter_upwards [packedCoefficients_ae_branch code (T g) s k,
    packedCoefficients_ae_branch code g s k, hNative g k, hCode k, hr] with
    u h₁ h₂ h₃ h₄ h₅
  change L.apply (packedCoefficients code g) (ageBranch B j (s,k) u) =
    L.fibre (ageBranch B j (s,k) u) (packedCoefficients code g (ageBranch B j (s,k) u)) at h₅
  rw [h₁,h₅,h₂,h₃]
  cases s
  · simp
  · exact h₄ _

/-- A completion in the existing packed chart must read this code on the
literal physical embedding. The resulting comparison gives the full law. -/
theorem physicalPlacement_law_of_packed (code : NativeCode a j) (C : PhysicalCoordinates B j)
    (h : ∀ g : LateRange a hj, physicalCoefficients C g = packedCoefficients code g) :
    (physicalPlacement (a := a) (hj := hj) C).LawAgreement := by
  apply physicalPlacement_law_of_keyAge C
  apply physicalKeyAgeAgreement_of_fibreCode C code
  intro g k
  filter_upwards [nativeSection_ae k g.val, packedCoefficients_ae_branch code g true k]
    with u h₁ h₂
  exact ⟨nativeSection k g.val u, h₁, (congrArg (fun b : Coefficients B j =>
    b (ageBranch B j (true,k) u)) (h g)).trans h₂⟩

private def packedPositiveMask (B : QG.Canonical.BH.System w f J F) (j : ℕ) :
    Coefficients B j →L[ℂ] Coefficients B j :=
  mask (recorded_measurable B j positiveEvent_measurable)

/-- The unused coefficient sign stays zero on the whole measured embedding. -/
theorem packedCoefficients_positive (code : NativeCode a j) (g : LateRange a hj) :
    packedPositiveMask B j (packedCoefficients code g) = packedCoefficients code g := by
  apply packed_eq_of_branches
  intro s k
  let b := packedCoefficients code g
  have hle : (lateAgeMeasure B j).map (ageBranch B j (s,k)) ≤ coefficientMeasure B j :=
    Measure.le_sum
      (fun p : Bool × Keys B j => (lateAgeMeasure B j).map (ageBranch B j p)) (s,k)
  have hr := ae_eq_comp (ageBranch_measurable B j (s,k)).aemeasurable
    ((maskValue_ae b (recorded_measurable B j positiveEvent_measurable)).filter_mono (ae_mono hle))
  filter_upwards [packedCoefficients_ae_branch code g s k, hr] with u hu he
  change packedPositiveMask B j b (ageBranch B j (s,k) u) =
    (recorded B j ⁻¹' positiveEvent).indicator b (ageBranch B j (s,k) u) at he
  rw [he]
  cases s
  · have hn : ageBranch B j (false,k) u ∉ recorded B j ⁻¹' positiveEvent := by
      change false ≠ true
      decide
    rw [indicator_of_notMem hn _]
    exact hu.symm
  · exact indicator_of_mem (show ageBranch B j (true,k) u ∈ recorded B j ⁻¹' positiveEvent from rfl) _

/-- The actual positive coefficient carrier. -/
def PackedPositive (B : QG.Canonical.BH.System w f J F) (j : ℕ) :
    Submodule ℂ (Coefficients B j) :=
  (1 - packedPositiveMask B j).ker

/-- The actual physical positive late half. -/
def PhysicalPositive (B : QG.Canonical.BH.System w f J F) (j : ℕ) :
    Submodule ℂ x.H.E :=
  (1 - signedLateProjection B true j).ker

/-- The coefficient complement is relative to the positive half of the
original two-sided measure. -/
def packedPositiveReserve (code : NativeCode a j) (hKeys : NativeKeySupport a hj) :
    Submodule ℂ (Coefficients B j) :=
  PackedPositive B j ⊓ (measuredEmbedding code hKeys).toLinearMap.rangeᗮ

/-- The physical complement is relative to the original positive late half. -/
def physicalPositiveReserve (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) :
    Submodule ℂ x.H.E :=
  PhysicalPositive B j ⊓ (nativePhysicalEmbedding (a := a) (hj := hj)).toLinearMap.rangeᗮ

/-- The positive fill needs a unitary from the unused packed positive
coefficients onto the orthogonal physical reserve. -/
abbrev PositiveReserveFill (code : NativeCode a j) (hKeys : NativeKeySupport a hj) :=
  (packedPositiveReserve code hKeys) ≃ₗᵢ[ℂ] (physicalPositiveReserve a hj)

/-- The prescribed original analysis, expressed as the constraint on a
candidate positive chart's inverse at the actual initial projection. -/
def OriginalPositiveCompatibility
    (P : PackedPositive B j ≃ₗᵢ[ℂ] PhysicalPositive B j) : Prop :=
  ∀ v : x.H.E, ∃ y : ℝ → x.H.E,
    QG.Canonical.BH.LineFibre B.clock j (QG.Canonical.BH.blockVector B.clock j v) y ∧
    ∀ (z : PhysicalPositive B j), z.val =
        initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v) →
      (P.symm z).val =ᵐ[coefficientMeasure B j] positiveRead B j y

end QG.Scalar.Microscopic.ReleasedClockResolution
