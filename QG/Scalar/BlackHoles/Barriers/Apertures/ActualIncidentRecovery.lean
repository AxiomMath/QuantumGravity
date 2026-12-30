import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnLocalized
import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentFrontMeasure
import QG.Scalar.BlackHoles.Barriers.Apertures.Widths
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedTransfer

/-! Return-chart recovery on the actual bare and occupied inputs, on
the original date intervals and through the same terminal decoder. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn
open QG.Scalar.Binding (OccupiedEstimate OccupiedIncidentInput OccupiedReleaseColumns OccupiedInverseColumns)
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Barriers

open private measurableSet_incidentFrontPartitionSet clockLaw_ae_incidentFrontPartitionSet from
  QG.Scalar.BlackHoles.Barriers.Apertures.IncidentFrontMeasure
open private ae_zero_of_finite_label_restrictions from
  QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnLocalized
open private returnSection_swap ae_returnSection_of_age_space from
  QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnFubini

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F}
variable {a : QG.Canonical.BH.Inputs B}

/-- Only the actual nonzero literal transfer input needs to lie on the
partition rows. The underlying raw measure may give weight to other labels. -/
def incidentInputPartitionSupport (a : QG.Canonical.BH.Inputs B) (R t : ℝ) (v : x.H.E) : Prop :=
  ∀ᵐ p ∂sectionMeasure a R, labelAt t p ∉ incidentFrontPartitionSet B.clock.s →
    incidentTransferInput a R t v p = 0

/-- The terminal label law and the chart's flag identity already put
the return coefficient on the physical partition rows. -/
theorem incidentReturn_pre_zero_off_partition {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E) :
    ∀ᵐ p ∂sectionMeasure a R, labelAt t p ∉ incidentFrontPartitionSet B.clock.s →
      C.pre (T.decode R t v) p = 0 := by
  let D := (incidentFrontPartitionSet B.clock.s)ᶜ
  let y := T.decode R t v
  have hD : MeasurableSet D := (measurableSet_incidentFrontPartitionSet B.clock.s).compl
  have hNull : (T.labels.law (T.original y)) D = 0 := by
    rw [← T.weights R t v]
    exact ae_iff.mp (clockLaw_ae_incidentFrontPartitionSet (B := B) t v)
  have hProj : T.labels.P D (T.original y) = 0 := by
    have hm := T.labels.mass (T.original y) D hD
    rw [Measure.real, hNull, ENNReal.toReal_zero] at hm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm.symm)
  have hFlags := C.flags D hD y
  rw [hProj, map_zero] at hFlags
  filter_upwards [hFlags, Lp.coeFn_zero (α := ReleaseIndex) (E := x.H.E) (p := 2)
    (μ := sectionMeasure a R)] with p hp hZero hOff
  have hTrue : flagged (labelAt t p) true ∈ D := hOff
  have hFalse : flagged (labelAt t p) false ∈ D := hOff
  have hFibre : fibreTest a (labelAt t p) D = 1 := by
    simp only [fibreTest, hTrue, hFalse, ite_true, classified]
    split <;> simp
  rw [hFibre] at hp
  change _ = C.pre y p at hp
  exact hp.symm.trans hZero

/-- Absolute continuity of the raw placement with respect to the entered
reference carrier suffices for support of every actual literal transfer. -/
theorem incidentInputPartitionSupport_of_placement_ac {R t : ℝ}
    (v : x.H.E) (hCarrier : (a.released.placement R).labelMeasure ≪ incidentFrontMeasure a) :
    incidentInputPartitionSupport a R t v := by
  have hRaw := (incidentFrontMeasure_ae_partitionRows a).filter_mono hCarrier.ae_le
  have hRows : ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      labelAt t p ∈ incidentFrontPartitionSet B.clock.s :=
    incidentReturn_rows_of_raw_partition hRaw
  filter_upwards [hRows] with p hp hOff
  exact incidentTransferInput_zero_off_admission v (fun hAdmit => hOff (hp hAdmit))

/-- Fubini on the finite restrictions gives the moving corner on the
admitted physical rows. Both sides vanish off those rows once the
literal transfer input has the same support as the terminal label law. -/
theorem incidentReturnAgreement_of_inputPartitionSupport {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hInput : MemLp (incidentTransferInput a R t v) 2 (sectionMeasure a R))
    (hSupport : incidentInputPartitionSupport a R t v) : incidentReturnAgreement C v := by
  let μ := (a.released.placement R).labelMeasure
  let rows := incidentPartitionRow B.clock.s
  let onRows := (labelAt t) ⁻¹' incidentFrontPartitionSet B.clock.s
  let admitted := incidentReturnAdmission B t ∩ onRows
  have hLabel : Measurable (labelAt t : ReleaseIndex → Tag) := by
    unfold labelAt atAge BH.total
    fun_prop
  have hAdmitted : MeasurableSet admitted :=
    (measurableSet_incidentReturnAdmission t).inter
      (hLabel (measurableSet_incidentFrontPartitionSet B.clock.s))
  let returned := C.pre (T.decode R t v)
  let input := incidentTransferInput a R t v
  let V := classified a true true
  let diff := admitted.indicator (input - (fun p => V (returned p)))
  have hDiff : MemLp diff 2 (sectionMeasure a R) :=
    (hInput.sub (V.comp_memLp' (Lp.memLp returned))).indicator
      hAdmitted.nullMeasurableSet
  have hEq : diff =ᵐ[sectionMeasure a R] 0 := by
    apply ae_zero_of_finite_label_restrictions μ (volume : Measure (ℝ × Space3)) hDiff
    intro s _ hs
    let μs := μ.restrict s
    let : IsFiniteMeasure μs := isFiniteMeasure_restrict.mpr hs.ne
    let : SFinite (μs.prod (volume : Measure Space3)) := Measure.prod.instSFinite
    have hSub : μs.prod (volume : Measure (ℝ × Space3)) ≤ sectionMeasure a R :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    have hP : NullMeasurableSet {p | diff p = 0} (μs.prod (volume : Measure (ℝ × Space3))) :=
      (hDiff.aestronglyMeasurable.nullMeasurableSet_eq_fun aestronglyMeasurable_const).mono hSub
    apply ae_returnSection_of_age_space μs (volume : Measure ℝ) (volume : Measure Space3) hP
    have hSwap := (returnSection_swap (volume : Measure ℝ) μs
      (volume : Measure Space3)).quasiMeasurePreserving
    have hFull := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
      (ν := μs.prod (volume : Measure Space3)) (hSwap.ae
        ((incidentReturn_originalSection C v hMeasure).filter_mono (ae_mono hSub)))
    filter_upwards [hFull] with u hFullU
    let entered (j : ℕ) (k : ℕ × ℤ × ℤ) :=
      Canonical.BH.analysed B.clock B.Y.Z j (rows k).1 (rows k).2 (a.released.line R t v j) u
    have hFixed : ∀ᵐ p : Front.Fine × Space3 ∂μs.prod volume,
        ∀ j k, p.1.1.2.2.2.2.2.1 = true →
          a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o)
              (a.released.spatial.full j (rows k).1 (rows k).2 (entered j k) p) =
            a.released.spatial.split.pair
              (a.released.spatial.read j (rows k).1 (rows k).2 (a.read.vac (entered j k)) p) x.o :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
        (a.released.vacuumCorner R j (rows k).1 (rows k).2 (entered j k)).filter_mono
          (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl))
    filter_upwards [hFullU, hFixed] with p hf hCorner
    let q : ReleaseIndex := (p.1, u, p.2)
    by_cases hGate : q ∈ admitted
    · have hAdmit := hGate.1
      change diff q = 0
      dsimp only [diff]
      rw [indicator_of_mem hGate, Pi.sub_apply, sub_eq_zero]
      let l := labelAt t q
      have hAge : t - shift l = u := by
        change t - (t-u) = u
        ring
      have hDelay : u ∈ aboveDelay B.clock.s l.1 := by
        rw [← hAge]
        exact hAdmit.1.2.1
      have hLive : p.1.1.2.2.2.2.2.1 = true := congrArg Prod.fst hAdmit.1.2.2
      obtain ⟨k, hk⟩ := hGate.2
      have hb : (rows k).1 = BH.total l := congrArg Prod.fst hk
      have hz : (rows k).2 = l.2.2.1 := congrArg Prod.snd hk
      have hRow := hCorner l.1 k hLive
      simp only [entered, hb, hz] at hRow
      rw [show returned q = _ from hf hAdmit]
      dsimp only [input, incidentTransferInput, V, classified]
      rw [ite_eq_left ⟨hAdmit.1.1, hDelay, hAdmit.1.2.2, hAdmit.2⟩,
        a.released.residualCoordinates R]
      exact hRow.symm
    · exact indicator_of_notMem hGate _
  apply (incidentReturnAgreement_iff C v).2
  filter_upwards [hEq, hSupport, incidentReturn_pre_zero_off_partition C v] with p hp hIn hPre hAdmit
  by_cases hRow : p ∈ onRows
  · have hGate : p ∈ admitted := ⟨hAdmit, hRow⟩
    change diff p = 0 at hp
    simpa only [diff, indicator_of_mem hGate, Pi.sub_apply, sub_eq_zero] using hp
  · rw [hIn hRow, hPre hRow, map_zero]

/-- On the original product measure, support of the literal transfer
is exactly the missing condition for the moving corner, once the
compact tests have supplied square integrability. -/
theorem incidentReturnAgreement_iff_inputPartitionSupport {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hInput : MemLp (incidentTransferInput a R t v) 2 (sectionMeasure a R)) :
    incidentReturnAgreement C v ↔ incidentInputPartitionSupport a R t v := by
  constructor
  · intro hAgree
    filter_upwards [(incidentReturnAgreement_iff C v).mp hAgree, incidentReturn_pre_zero_off_partition C v]
      with p hp hPre hOff
    by_cases hAdmit : p ∈ incidentReturnAdmission B t
    · rw [hp hAdmit, hPre hOff, map_zero]
    · exact incidentTransferInput_zero_off_admission v hAdmit
  · exact incidentReturnAgreement_of_inputPartitionSupport C v hMeasure hInput

/-- Recovery from the support of the literal input on the original
release section and the original compact transfer at the required order. -/
theorem returnChart_recovers_of_inputPartitionSupport {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hLarge : 5 ≤ R) (v : x.H.E) (hv : ‖v‖ ≤ 1)
    (m : ℕ)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hSupport : incidentInputPartitionSupport a R t v)
    (hTransfer : a.released.transfers R hR t v (4*(m+2))) : C.recovers hR v m := by
  apply returnChart_recovers_of_incidentReturnAgreement C hR hLarge v hv m _ hTransfer
  exact incidentReturnAgreement_of_inputPartitionSupport C v hMeasure
    (incidentInput_memLp_of_transfers hR v _ hTransfer) hSupport

/-- Support extends from the three actual letters using the same linear representative of
the untruncated occupied transfer input. -/
theorem incidentInputPartitionSupport_of_occupied_letters {R t : ℝ} {U : Iso Letters x.H}
    (L : OccupiedIncidentInput a R t U)
    (hLetters : ∀ k : Fin 3, incidentInputPartitionSupport a R t (U (ket k)))
    (u : Letters.E) (hu : ‖u‖ ≤ 1) :
    incidentInputPartitionSupport a R t (U u) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let z (k : Fin 3) := ⟪b k, u⟫_ℂ
  have hKet (k : Fin 3) : ‖(ket k : Letters.E)‖ ≤ 1 := (b.orthonormal.norm_eq_one k).le
  have hRead : L.read u = ∑ k : Fin 3, z k • L.read (ket k) := by
    have hSum : u = ∑ k : Fin 3, z k • ket k := (b.sum_repr' u).symm
    conv_lhs => rw [hSum]
    simp only [map_sum, map_smul]
  have hCols : ∀ᵐ p ∂sectionMeasure a R, ∀ k : Fin 3,
      labelAt t p ∉ incidentFrontPartitionSet B.clock.s → L.read (ket k) p = 0 := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [L.agrees (ket k) (hKet k), hLetters k] with p hp hs hOff
    exact hp.trans (hs hOff)
  have hSums := Lp.coeFn_finsetSum (μ := sectionMeasure a R)
    Finset.univ (fun k : Fin 3 => z k • L.read (ket k))
  have hScale : ∀ᵐ p ∂sectionMeasure a R, ∀ k : Fin 3,
      ((z k • L.read (ket k) : Lp x.H.E 2 (sectionMeasure a R)) : ReleaseIndex → x.H.E) p =
        z k • L.read (ket k) p :=
    ae_all_iff.mpr fun k => Lp.coeFn_smul (z k) (L.read (ket k))
  filter_upwards [L.agrees u hu, hSums, hScale, hCols] with p hp hs hz hc hOff
  rw [← hp, hRead, hs, Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [hz k, hc k hOff, smul_zero]

/-- Support required only for actual bare inputs, on their stated date
intervals and for all sufficiently large radii. -/
def BareInputPartitionSupport (a : QG.Canonical.BH.Inputs B) : Prop :=
  ∀ i (δ : ℝ), 0 < δ → ∀ᶠ R in atTop,
    ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
      (max 120 (200*(QG.Canonical.BH.mf B.pair i)^3-δ)*R^3),
      incidentInputPartitionSupport a R t (QG.Canonical.BH.actual B.pair w i R t)

/-- Support required only for the three actual occupied letters on the
canonical preopening interval. -/
def OccupiedInputPartitionColumns (a : QG.Canonical.BH.Inputs B)
    (A : QG.Canonical.BH.Occupation B) : Prop :=
  ∀ i (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
    ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
      (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ k : Fin 3, incidentInputPartitionSupport a R t ((A.cols i R h).atTime t (ket k))

/-- The bare pulse has unit norm at the actual time and radius. Placement
transfer, the common label measure and input support give the full
canonical bare recovery conclusion on the supplied chart. -/
theorem actualBare_recovery_of_inputPartitionSupport (T : TerminalDecoder a)
    (chart : ∀ R t, T.ReturnChart R t)
    (hMeasure : ∀ R j, (a.released.placement R).labelMeasure =
      (a.released.placement (r j)).labelMeasure)
    (hPlacement : ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ hR : 0 < R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (200*(QG.Canonical.BH.mf B.pair i)^3-δ)*R^3),
        a.released.transfers R hR t (QG.Canonical.BH.actual B.pair w i R t) m)
    (hSupport : BareInputPartitionSupport a) :
    ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ hR : 0 < R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (200*(QG.Canonical.BH.mf B.pair i)^3-δ)*R^3),
        (chart R t).recovers hR (QG.Canonical.BH.actual B.pair w i R t) m := by
  intro i m δ hδ
  filter_upwards [eventually_ge_atTop (5 : ℝ), hPlacement i (4*(m+2)) δ hδ,
    hSupport i δ hδ] with R hLarge hT hS
  intro hR t ht
  have hNorm : ‖QG.Canonical.BH.actual B.pair w i R t‖ = 1 := by
    unfold QG.Canonical.BH.actual elapsed
    rw [LinearIsometryEquiv.norm_map]
    exact bare_norm_one w (B.pair.ref i) R 8
  exact returnChart_recovers_of_inputPartitionSupport (chart R t) hR hLarge _ hNorm.le m
    (hMeasure R) (hS t ht) (hT hR t ht)

/-- The binding construction supplies the literal joint occupied input and the basis
transfers. On the actual occupied unit ball the input norm is the letter norm, and the
chart and all intervals are those of the original occupation test. -/
theorem actualOccupied_recovery_of_partition_columns (T : TerminalDecoder a)
    (chart : ∀ R t, T.ReturnChart R t)
    (hMeasure : ∀ R j, (a.released.placement R).labelMeasure =
      (a.released.placement (r j)).labelMeasure)
    (A : QG.Canonical.BH.Occupation B)
    (hSupport : OccupiedInputPartitionColumns a A) (hRelease : OccupiedReleaseColumns a A) :
    OccupiedEstimate A fun i R h t m =>
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        (chart R t).recovers (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
          ((A.cols i R h).atTime t u) m := by
  intro i m δ hδ
  filter_upwards [eventually_ge_atTop (5 : ℝ), hRelease i (2*(4*(m+2)+2)) δ hδ,
    hSupport i δ hδ] with R hLarge hT hS
  intro h t ht u hu
  have hR : 0 < R := lt_of_lt_of_le (zero_lt_one.trans A.floor) h
  let U := (A.cols i R h).atTime t
  obtain ⟨⟨L⟩, hCols⟩ := hT h t ht
  have hTransfer := L.transfers_of_columns hR ((by norm_num : (2 : ℝ) ≤ 5).trans hLarge)
    (4*(m+2)) hCols u hu
  have hNorm : ‖U u‖ ≤ 1 := (U.norm_map u).trans_le hu
  exact returnChart_recovers_of_inputPartitionSupport (chart R t) hR hLarge (U u) hNorm m
    (hMeasure R) (incidentInputPartitionSupport_of_occupied_letters L (hS h t ht) u hu)
    hTransfer

/-- Assemble the full occupation condition on the same decoder, retaining the calibration
and the early inverse comparison as named suppliers. -/
theorem actual_onOccupation_of_partition_columns (I : OnInputs a)
    (A : QG.Canonical.BH.Occupation B) (b : Radius) (hCal : a.released.calibrated b.b)
    (hSupport : OccupiedInputPartitionColumns a A)
    (hRelease : OccupiedReleaseColumns a A) (hInverse : OccupiedInverseColumns A) :
    a.onOccupation A b :=
  ⟨⟨I, actualOccupied_recovery_of_partition_columns I.terminal I.chart I.commonMeasure A
    hSupport hRelease⟩, hCal,
    QG.Scalar.Binding.occupied_transfers_of_column_bounds A hRelease hInverse⟩

/-- If the raw placement at one radius is absolutely continuous with
respect to the entered carrier, the common-measure rule supplies all
bare and occupied support premises on the one terminal decoder. -/
theorem actual_bare_occupied_recovery_of_placement_ac (I : OnInputs a)
    (A : QG.Canonical.BH.Occupation B) (b : Radius) (hCal : a.released.calibrated b.b)
    {R₀ : ℝ} (hCarrier : (a.released.placement R₀).labelMeasure ≪ incidentFrontMeasure a)
    (hRelease : OccupiedReleaseColumns a A) (hInverse : OccupiedInverseColumns A) :
    (∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ hR : 0 < R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (200*(QG.Canonical.BH.mf B.pair i)^3-δ)*R^3),
        (I.chart R t).recovers hR (QG.Canonical.BH.actual B.pair w i R t) m) ∧
    (OccupiedEstimate A fun i R h t m =>
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        (I.chart R t).recovers (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
          ((A.cols i R h).atTime t u) m) ∧
    a.onOccupation A b := by
  have hSupport (R t : ℝ) (v : x.H.E) : incidentInputPartitionSupport a R t v := by
    apply incidentInputPartitionSupport_of_placement_ac
    rw [I.commonMeasure R 0, ← I.commonMeasure R₀ 0]
    exact hCarrier
  have hColumns : OccupiedInputPartitionColumns a A :=
    fun i δ _ => Filter.Eventually.of_forall (fun R h t _ k => hSupport R t ((A.cols i R h).atTime t (ket k)))
  have hOccupied := actualOccupied_recovery_of_partition_columns I.terminal I.chart I.commonMeasure A
    hColumns hRelease
  exact ⟨actualBare_recovery_of_inputPartitionSupport I.terminal I.chart I.commonMeasure I.placementLaw
    (fun i δ _ => Filter.Eventually.of_forall (fun R t _ => hSupport R t _)),
    hOccupied, ⟨⟨I, hOccupied⟩, hCal, QG.Scalar.Binding.occupied_transfers_of_column_bounds A hRelease hInverse⟩⟩

end QG.Scalar.Barriers
