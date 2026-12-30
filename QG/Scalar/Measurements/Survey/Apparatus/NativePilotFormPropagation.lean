import QG.Scalar.Measurements.Survey.Apparatus.PilotVolterra
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotClipForm

/-! True-energy form propagation along the exact installed pilot flight. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical QG.Canonical.Stations
open QG.Scalar.Laboratory.PilotVolterra (extend extend_apply intervalIntegrable_apply)
open private physicalWait_root_norm from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
open private xwait_inverse from QG.Scalar.Measurements.Survey.Apparatus.NativePilotStrong

section GraphVolterra

variable {H : Hilbert}

abbrev PilotFormSpace (energy : Spectrum H) := energy.root.graph

/-- Bound on the full graph norm, with the product norm on the closed
square-root graph. -/
def PilotGraphOperatorBound (energy : Spectrum H) (T : Op H) (D : ℝ) : Prop :=
  ∀ {v p : H.E}, Graph energy.root v p →
    ∃ z, Graph energy.root (T v) z ∧ max ‖T v‖ ‖z‖ ≤ D * max ‖v‖ ‖p‖

private theorem pilotFormSpace_closed (energy : Spectrum H) :
    IsClosed (energy.root.graph : Set (H.E × H.E)) :=
  multClosed energy radMeas

private def formFst (energy : Spectrum H) : PilotFormSpace energy →L[ℂ] H.E :=
  (ContinuousLinearMap.fst ℂ H.E H.E).comp energy.root.graph.subtypeL

private def formLift_apply {energy : Spectrum H} {T : Op H} {D : ℝ}
    (h : PilotGraphOperatorBound energy T D) (v : PilotFormSpace energy) :
    PilotFormSpace energy :=
  ⟨(T v.val.1, (h (graphMem.mpr v.property)).choose),
    graphMem.mp (h (graphMem.mpr v.property)).choose_spec.1⟩

private theorem formLift_apply_norm {energy : Spectrum H} {T : Op H} {D : ℝ}
    (h : PilotGraphOperatorBound energy T D) (v : PilotFormSpace energy) :
    ‖formLift_apply h v‖ ≤ D * ‖v‖ :=
  (h (graphMem.mpr v.property)).choose_spec.2

private def formLift {energy : Spectrum H} {T : Op H} {D : ℝ}
    (h : PilotGraphOperatorBound energy T D) :
    PilotFormSpace energy →L[ℂ] PilotFormSpace energy :=
  LinearMap.mkContinuous
    { toFun := formLift_apply h
      map_add' := fun v q => by
        apply Subtype.ext
        apply Prod.ext
        · exact map_add T v.val.1 q.val.1
        · apply graphUnique (graphMem.mpr (formLift_apply h (v + q)).property)
          have hy := energy.root.graph.add_mem
            (formLift_apply h v).property (formLift_apply h q).property
          change (T v.val.1 + T q.val.1, (formLift_apply h v).val.2 +
            (formLift_apply h q).val.2) ∈ energy.root.graph at hy
          rw [← map_add] at hy
          exact graphMem.mpr hy
      map_smul' := fun k v => by
        apply Subtype.ext
        apply Prod.ext
        · exact map_smul T k v.val.1
        · apply graphUnique (graphMem.mpr (formLift_apply h (k • v)).property)
          have hy := energy.root.graph.smul_mem k (formLift_apply h v).property
          change (k • T v.val.1, k • (formLift_apply h v).val.2) ∈ energy.root.graph at hy
          rw [← map_smul] at hy
          exact graphMem.mpr hy }
    D (formLift_apply_norm h)

private theorem exists_formLift (energy : Spectrum H) (A : ℝ → Op H)
    {μ : Measure ℝ} {g : ℝ → ℝ}
    (hGraph : ∀ᵐ s ∂μ, PilotGraphOperatorBound energy (A s) (g s))
    (hNonneg : ∀ᵐ s ∂μ, 0 ≤ g s)
    (hStrong : ∀ v, AEStronglyMeasurable (fun s => A s v) μ) :
    ∃ B : ℝ → PilotFormSpace energy →L[ℂ] PilotFormSpace energy,
      (∀ᵐ s ∂μ, ‖B s‖ ≤ g s) ∧
      (∀ᵐ s ∂μ, ∀ v, formFst energy (B s v) = A s (formFst energy v)) ∧
      (∀ v, AEStronglyMeasurable (fun s => B s v) μ) := by
  let B (s : ℝ) := if h : PilotGraphOperatorBound energy (A s) (g s) then formLift h else 0
  have hπ : ∀ᵐ s ∂μ, ∀ v, formFst energy (B s v) = A s (formFst energy v) :=
    hGraph.mono fun s hs v => by
      rw [show B s = formLift hs from dite_eq_left (c := PilotGraphOperatorBound energy (A s) (g s)) hs ]
      rfl
  refine ⟨B, ?_, hπ, ?_⟩
  · filter_upwards [hGraph, hNonneg] with s hs hgs
    rw [show B s = formLift hs from dite_eq_left (c := PilotGraphOperatorBound energy (A s) (g s)) hs ]
    exact (formLift hs).opNorm_le_bound hgs (formLift_apply_norm hs)
  · intro v
    have h₁ : AEStronglyMeasurable (fun s => (B s v).val.1) μ :=
      (hStrong v.val.1).congr (hπ.mono fun s hs => (hs v).symm)
    have h₂ : AEStronglyMeasurable (fun s => (B s v).val.2) μ := by
      apply aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n s => energy.bounded (cut rad n) (B s v).val.1)
      · intro n
        exact (energy.bounded (cut rad n)).continuous.comp_aestronglyMeasurable h₁
      · exact ae_of_all _ fun s => (graphCuts energy radMeas _ _).mp
          (graphMem.mpr (B s v).property)
    exact (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff
      (g := Subtype.val)).mp (h₁.prodMk h₂)

/-- If the actual Hilbert-space Volterra solution has a measurable
coefficient bounded on both the ambient space and the true-energy graph,
then all its graph columns propagate to every forward stop. -/
theorem pilot_root_volterra (energy : Spectrum H) {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → Op H) {ambient graphBound : ℝ → ℝ}
    (hAmbientI : IntervalIntegrable ambient volume a b)
    (hGraphI : IntervalIntegrable graphBound volume a b)
    (hAmbient : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖A s‖ ≤ ambient s)
    (hGraph : ∀ᵐ s ∂volume.restrict (Ioc a b),
      PilotGraphOperatorBound energy (A s) (graphBound s))
    (hGraphNonneg : ∀ᵐ s ∂volume.restrict (Ioc a b), 0 ≤ graphBound s)
    (hStrong : ∀ v, AEStronglyMeasurable (fun s => A s v) (volume.restrict (Ioc a b)))
    (f : C(Icc a b, H.E)) {v p : H.E} (hp : Graph energy.root v p)
    (hf : ∀ t : Icc a b, f t = v + ∫ s in a..t, A s (extend hab f s)) :
    ∀ t : Icc a b, ∃ z, Graph energy.root (f t) z ∧
      max ‖f t‖ ‖z‖ ≤ (2 * Real.exp (2 * ∫ s in a..t, graphBound s)) * max ‖v‖ ‖p‖ := by
  let : CompleteSpace (PilotFormSpace energy) := (pilotFormSpace_closed energy).completeSpace_coe
  let v₀ : PilotFormSpace energy := ⟨(v,p), graphMem.mp hp⟩
  obtain ⟨B, hB, hπ, hBm⟩ := exists_formLift energy A hGraph hGraphNonneg hStrong
  obtain ⟨F, hF, hFN, _⟩ := PilotVolterra.solve hab B hGraphI hB
    (intervalIntegrable_apply hab B hGraphI hB hBm) v₀
  let f' : C(Icc a b, H.E) := ⟨fun t => formFst energy (F t),
    (formFst energy).continuous.comp F.continuous⟩
  have hf' (t : Icc a b) : f' t = v + ∫ s in a..t, A s (extend hab f' s) := by
    have hBi := intervalIntegrable_apply hab B hGraphI hB hBm F
    have hBt := hBi.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (uIcc_subset_uIcc_left (show (t : ℝ) ∈ uIcc a b by simpa only [uIcc_of_le hab] using t.property)))
    change formFst energy (F t) = _
    rw [hF, map_add, ← (formFst energy).intervalIntegral_comp_comm hBt]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    have hm : volume.restrict (uIoc a t) ≤ volume.restrict (Ioc a b) := by
      rw [uIoc_of_le t.property.1]
      exact Measure.restrict_mono (Ioc_subset_Ioc_right t.property.2) le_rfl
    exact (hπ.filter_mono (ae_mono hm)).mono fun s hs => hs (extend hab F s)
  obtain ⟨u, _, _, huniq⟩ := PilotVolterra.solve hab A hAmbientI hAmbient
    (intervalIntegrable_apply hab A hAmbientI hAmbient hStrong) v
  have he : f = f' := (huniq f hf).trans (huniq f' hf').symm
  intro t
  rw [he]
  exact ⟨(F t).val.2, graphMem.mpr (F t).property, hFN t⟩

end GraphVolterra


section Installed

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- The coefficient of the actual interaction-picture flight, including
the factor from the Schrödinger equation. -/
def pilotInteraction (a : Arm w L) (j : Fin a.P) (s : ℝ) : Op x.H :=
  (-Complex.I / c.hbar) •
    (unitaryOp (x.wait (L * a.start - s)) * a.H j s *
      unitaryOp (x.wait (s - L * a.start)))

/-- A bound on the closed graph for the actual interaction-picture
operator transports the incoming form domain through the installed flight. -/
theorem pilotFlight_root_propagates (a : Arm w L) (j : Fin a.P)
    {t : ℝ} (ht : t ∈ Icc (L * a.start) (L * a.stop))
    {ambient graphBound : ℝ → ℝ}
    (hAmbientI : IntervalIntegrable ambient volume (L * a.start) t)
    (hGraphI : IntervalIntegrable graphBound volume (L * a.start) t)
    (hAmbient : ∀ᵐ s ∂volume.restrict (Ioc (L * a.start) t), ‖pilotInteraction a j s‖ ≤ ambient s)
    (hGraph : ∀ᵐ s ∂volume.restrict (Ioc (L * a.start) t),
      PilotGraphOperatorBound x.D.energy (pilotInteraction a j s) (graphBound s))
    (hNonneg : ∀ᵐ s ∂volume.restrict (Ioc (L * a.start) t), 0 ≤ graphBound s)
    (hStrong : ∀ v, AEStronglyMeasurable (fun s => pilotInteraction a j s v)
      (volume.restrict (Ioc (L * a.start) t)))
    {v p : x.H.E} (hp : Graph x.D.energy.root v p) :
    ∀ s ∈ Icc (L * a.start) t, ∃ z, Graph x.D.energy.root (a.U j s v) z ∧
      max ‖v‖ ‖z‖ ≤ (2 * Real.exp (2 * ∫ r in L * a.start..s, graphBound r)) * max ‖v‖ ‖p‖ := by
  let α := L * a.start
  have hα : α ≤ t := ht.1
  let I := Icc α t
  let F (s : ℝ) := x.wait (α - s) (a.U j s v)
  have hFint := (a.flight j t ht v).1
  have hF : ContinuousOn F I := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hFint left_mem_uIcc
    rw [uIcc_of_le hα] at hc
    exact (continuousOn_const.add (continuousOn_const.smul hc)).congr
      fun s hs => (a.flight j s ⟨hs.1, hs.2.trans ht.2⟩ v).2
  let f : C(I, x.H.E) := ⟨fun s => F s, continuousOn_iff_continuous_domRestrict.mp hF⟩
  have hf (s : I) : f s = v + ∫ r in α..s, pilotInteraction a j r (extend hα f r) := by
    calc
      f s = v + (-Complex.I / c.hbar) •
          (∫ r in α..s, x.wait (α-r) (a.H j r (a.U j r v))) :=
        (a.flight j s ⟨s.property.1, s.property.2.trans ht.2⟩ v).2
      _ = _ := by
        rw [← intervalIntegral.integral_smul]
        congr 1
        apply intervalIntegral.integral_congr
        intro r hr
        have hr' : r ∈ I := by
          rw [uIcc_of_le s.property.1] at hr
          exact ⟨hr.1, hr.2.trans s.property.2⟩
        change _ = pilotInteraction a j r (extend hα f r)
        rw [show extend hα f r = F r from extend_apply hα f ⟨r, hr'⟩]
        change _ = (-Complex.I / c.hbar) •
          x.wait (α-r) (a.H j r (x.wait (r-α) (F r)))
        rw [show x.wait (r-α) (F r) = a.U j r v from xwait_inverse α r _]
  have h := pilot_root_volterra x.D.energy hα (pilotInteraction a j)
    hAmbientI hGraphI hAmbient hGraph hNonneg hStrong f hp hf
  intro s hs
  obtain ⟨q, hq, hqN⟩ := h ⟨s,hs⟩
  obtain ⟨z,hz,hzN⟩ := physicalWait_root_norm (s-α) hq
  change Graph x.D.energy.root (x.wait (s-α) (F s)) z at hz
  rw [show x.wait (s-α) (F s) = a.U j s v from xwait_inverse α s _] at hz
  refine ⟨z, hz, ?_⟩
  change max ‖F s‖ ‖q‖ ≤ _ at hqN
  simpa only [F, LinearIsometryEquiv.norm_map, hzN] using hqN

/-- The laboratory force estimate and the ambient operator bound give the
interaction-picture estimate, as both spectral waits preserve the root norm. -/
theorem pilotInteraction_graph_of_force (a : Arm w L) (j : Fin a.P) (s : ℝ)
    {ambient force : ℝ} (hA : ‖pilotInteraction a j s‖ ≤ ambient) (hForceNonneg : 0 ≤ force)
    (hForce : ∀ {v p : x.H.E}, Graph x.D.energy.root v p →
      ∃ z, Graph x.D.energy.root (a.H j s v) z ∧ ‖z‖ ≤ force * (‖v‖ + ‖p‖)) :
    PilotGraphOperatorBound x.D.energy (pilotInteraction a j s)
      (ambient + 2 * ‖-Complex.I / (c.hbar : ℂ)‖ * force) := by
  let α := L * a.start
  let k : ℂ := -Complex.I / c.hbar
  have hAmb : 0 ≤ ambient := (norm_nonneg _).trans hA
  intro v p hp
  obtain ⟨q,hq,hqN⟩ := physicalWait_root_norm (s-α) hp
  obtain ⟨z,hz,hzN⟩ := hForce hq
  obtain ⟨u,hu,huN⟩ := physicalWait_root_norm (α-s) hz
  refine ⟨k • u, graphMem.mpr (x.D.energy.root.graph.smul_mem k (graphMem.mp hu)), ?_⟩
  rw [norm_smul, huN, max_le_iff]
  constructor
  · refine ((pilotInteraction a j s).le_of_opNorm_le hA v).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_max_left _ _) (norm_nonneg _) (by positivity)
  · have h₁ : ‖z‖ ≤ force * (‖v‖ + ‖p‖) := by
      simpa only [LinearIsometryEquiv.norm_map, hqN] using hzN
    have h₂ : ‖v‖ + ‖p‖ ≤ 2 * max ‖v‖ ‖p‖ := by
      linarith [le_max_left ‖v‖ ‖p‖, le_max_right ‖v‖ ‖p‖]
    calc
      _ ≤ ‖k‖ * (force * (‖v‖ + ‖p‖)) := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
      _ ≤ ‖k‖ * (force * (2 * max ‖v‖ ‖p‖)) := by gcongr
      _ = 2 * ‖k‖ * force * max ‖v‖ ‖p‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (le_trans (norm_nonneg _) (le_max_left _ _))
        exact le_add_of_nonneg_left hAmb

end Installed


section Registered

open QG.ScalarModel.Null
open QG.ScalarModel.Stations (Record)
open QG.Canonical.Null QG.Witness QG.Canonical.StationSources

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
variable {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {C : ℝ}

/-- The installed rim flight supplies the reached-column source
criterion on the same stock. The uniform propagation factor is the
exponential of the integrated true-energy graph envelope to this stop. -/
theorem pilotPlan_rimSectorSource_of_propagation (T : PilotPlan w P N L C)
    (i : Fin 6) (r : Record) {f : TT} {y p : Space3}
    (hsite : T.sites i r = .rim f y p) (hL : 0 < L)
    (j : Fin (T.arms i r).P) (stock : State x.H) (incoming : stock.mean x.D.energy ≠ ⊤)
    {t M : ℝ} (ht : t ∈ Icc (L * (T.arms i r).start) (L * (T.arms i r).stop))
    (hM : 0 ≤ M) {ambient : ℝ → ℝ}
    (hAmbientI : IntervalIntegrable ambient volume (L * (T.arms i r).start) t)
    (hAmbient : ∀ᵐ s ∂volume.restrict (Ioc (L * (T.arms i r).start) t),
      ‖pilotInteraction (T.arms i r) j s‖ ≤ ambient s)
    (hStrong : ∀ v, AEStronglyMeasurable (fun s => pilotInteraction (T.arms i r) j s v)
      (volume.restrict (Ioc (L * (T.arms i r).start) t)))
    (hW : ∀ᵐ s ∂volume.restrict (Ioc (L * (T.arms i r).start) t),
      PilotWeylRootBound w (dilate L ((T.arms i r).axis (s / L))) M)
    (hEnvelopeI : IntervalIntegrable (rimForceEnvelope (T.arms i r) T.design j M) volume
      (L * (T.arms i r).start) t) :
    PilotSectorSourceFormBound (T.arms i r) j stock t := by
  let a := T.arms i r
  let α := L * a.start
  let force := rimForceEnvelope a T.design j M
  let k : ℂ := -Complex.I / c.hbar
  let graphBound (s : ℝ) := ambient s + 2 * ‖k‖ * force s
  let rate := 4 * Real.exp (2 * ∫ s in α..t, graphBound s)
  have hFn (s : ℝ) : 0 ≤ force s := by
    unfold force rimForceEnvelope
    have := stoneFourierCost_nonneg (rimClip T.design a)
    positivity
  have hGraphI : IntervalIntegrable graphBound volume α t :=
    hAmbientI.add (hEnvelopeI.const_mul (2 * ‖k‖))
  have hGraphN : ∀ᵐ s ∂volume.restrict (Ioc α t), 0 ≤ graphBound s :=
    hAmbient.mono fun s hs => add_nonneg ((norm_nonneg _).trans hs)
      (mul_nonneg (by positivity) (hFn s))
  have hGraph : ∀ᵐ s ∂volume.restrict (Ioc α t),
      PilotGraphOperatorBound x.D.energy (pilotInteraction a j s) (graphBound s) := by
    filter_upwards [hAmbient, hW] with s hs hw
    exact pilotInteraction_graph_of_force a j s hs (hFn s) (fun hp =>
      pilotPlan_rimForce_root_bound T i r hsite hL j s hw hp)
  apply pilotPlan_rimSectorSource_of_reached T i r hsite hL j stock incoming hM hW
    (propagation := fun _ => rate) ?_ (hEnvelopeI.1.mul_const rate)
  intro n q hq
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := α) (b := t))] with s hs
  obtain ⟨z, hz, hzN⟩ := pilotFlight_root_propagates a j ht hAmbientI hGraphI
    hAmbient hGraph hGraphN hStrong hq s ⟨hs.1.le, hs.2⟩
  refine ⟨z, hz, ?_⟩
  have hint := intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2 hGraphN hGraphI
  have hExp : Real.exp (2 * ∫ r in α..s, graphBound r) ≤ Real.exp (2 * ∫ r in α..t, graphBound r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hint (by norm_num))
  calc
    ‖stock.vec n‖ + ‖z‖ ≤ 2 * max ‖stock.vec n‖ ‖z‖ := by
      linarith [le_max_left ‖stock.vec n‖ ‖z‖, le_max_right ‖stock.vec n‖ ‖z‖]
    _ ≤ 2 * ((2 * Real.exp (2 * ∫ r in α..s, graphBound r)) * max ‖stock.vec n‖ ‖q‖) :=
      mul_le_mul_of_nonneg_left hzN (by norm_num)
    _ ≤ 2 * ((2 * Real.exp (2 * ∫ r in α..t, graphBound r)) * (‖stock.vec n‖ + ‖q‖)) := by
      gcongr
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    _ = _ := by unfold rate; ring

end Registered

end QG.Scalar.Laboratory.NativePilotAdmission
