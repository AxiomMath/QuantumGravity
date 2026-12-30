import QG.Scalar.BlackHoles.Binding.Occupation.NativeAmbient

/-! The common native front reference built directly from the read and ambient laws. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.IncidentCalibration (OnInputs)
open QG.Scalar.Barriers (incidentFrontMeasure incidentFrontLaw_absolutelyContinuous)
open QG.Scalar.Microscopic.ReleasedClockResolution (NativeKeySupport)

namespace QG.Scalar.Binding.NativePreplacement

open private measurable_frontRedated measurable_frontReverse
  from QG.Scalar.BlackHoles.Barriers.Apertures.IncidentFrontMeasure
open private row_ae row_dyad_pos from QG.Scalar.BlackHoles.Binding.Occupation.NativeAmbient

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {e : ℝ} {ρ : Measure Mat3} {C : Front.Centre}
    (read : QG.Canonical.BH.Front.Read B e ρ C)

private def denseLaw (n : ℕ) : Measure Front.Fine := read.L.law (read.enter (denseSeq x.H.E n))

private def denseSum : Measure Front.Fine := Measure.sum (denseLaw read)

private instance denseSum_sfinite : SFinite (denseSum read) := by
  let (n : ℕ) : IsFiniteMeasure (denseLaw read n) := read.L.finite _
  unfold denseSum
  infer_instance

/-- A finite reference equivalent to the sum of the read's dense entered laws. -/
def base : Measure Front.Fine :=
  (exists_isFiniteMeasure_absolutelyContinuous (denseSum read)).choose

private theorem base_spec :
    IsFiniteMeasure (base read) ∧ denseSum read ≪ base read ∧ base read ≪ denseSum read :=
  (exists_isFiniteMeasure_absolutelyContinuous (denseSum read)).choose_spec

instance base_finite : IsFiniteMeasure (base read) := (base_spec read).1

/-- Null sets for the dense entered laws are null for every entered vector. -/
theorem entered_base_dominated (v : x.H.E) : read.L.law (read.enter v) ≪ base read := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hNull => ?_
  have hAllNull : ∀ n, denseLaw read n S = 0 := by
    have hSum : denseSum read S = 0 := (base_spec read).2.1 hNull
    rwa [denseSum, Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero] at hSum
  have hDense (n : ℕ) : read.L.P S (read.enter (denseSeq x.H.E n)) = 0 := by
    have h := read.L.mass (read.enter (denseSeq x.H.E n)) S hS
    change (denseLaw read n).real S = _ at h
    rw [Measure.real, hAllNull n, ENNReal.toReal_zero] at h
    simpa using h.symm
  have hAll : (fun z => read.L.P S (read.enter z)) = fun _ => 0 :=
    (denseRange_denseSeq x.H.E).equalizer
      ((read.L.P S).continuous.comp read.enter.continuous) continuous_const (funext hDense)
  let _ := read.L.finite (read.enter v)
  have hZero : (read.L.law (read.enter v)).real S = 0 := by
    simpa [congrFun hAll v] using read.L.mass (read.enter v) S hS
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ S), ← Measure.real, hZero, ENNReal.ofReal_zero]

private theorem entered_window (v : x.H.E) :
    ∀ᵐ q ∂read.L.law (read.enter v), q.1 ∈ NativeWindow.window := by
  have h : ∀ᵐ l ∂(B.Y.μ 0 v).restrict {l | selected l}, l ∈ NativeWindow.window :=
    (NativeWindow.actual B 0 v).filter_mono (ae_mono Measure.restrict_le_self)
  rw [← read.marginal 0 v] at h
  have h' := (ae_map_iff measurable_fst.aemeasurable NativeWindow.window_measurable).mp h
  exact (ae_map_iff (measurable_frontRedated 0).aemeasurable
    (measurable_fst NativeWindow.window_measurable)).mp h'

private theorem windowed_dominates {μ ν : Measure Front.Fine} (h : ν ≪ μ)
    (htags : ∀ᵐ q ∂ν, q.1 ∈ NativeFront.tags B)
    (hwindow : ∀ᵐ q ∂ν, q.1 ∈ NativeWindow.window) :
    ν ≪ (NativeFront.carrier B μ).restrict (Prod.fst ⁻¹' NativeWindow.window) := by
  have hr := (NativeFront.carrier_dominates h htags).restrict (Prod.fst ⁻¹' NativeWindow.window)
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ q ∂ν, q ∈ Prod.fst ⁻¹' NativeWindow.window
    from hwindow)] at hr
  exact hr

open NativeAmbient (Row Eligible encode ambient exists_eligible_on_dyad)

variable (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z))

/-- The finite native carrier is fixed by the entered read and added rows before placement. -/
def measure : Measure Front.Fine :=
  (NativeFront.carrier B (base read + ambient B σ hσ)).restrict (Prod.fst ⁻¹' NativeWindow.window)

instance finite : IsFiniteMeasure (measure read σ hσ) := by
  unfold measure
  infer_instance

theorem reverse : MeasurePreserving Front.reverse (measure read σ hσ) (measure read σ hσ) :=
  (NativeFront.carrier_reverse B (base read + ambient B σ hσ)).restrict_preimage
    (measurable_fst NativeWindow.window_measurable)

theorem entered_dominated (v : x.H.E) : read.L.law (read.enter v) ≪ measure read σ hσ :=
  windowed_dominates ((entered_base_dominated read v).add_right (ambient B σ hσ))
    (NativeFront.entered read v) (entered_window read v)

theorem row_dominated {j : ℕ} {b z : ℝ} (hk : Eligible B j b z) :
    (σ j b z).map (encode j b z) ≪ measure read σ hσ := by
  apply windowed_dominates ((NativeAmbient.row_dominated B σ hσ hk).add_right' (base read))
  · exact row_ae σ (NativeFront.tags_measurable B) fun u => ((NativeAmbient.eligible_iff B u).mp hk).1
  · exact row_ae σ NativeWindow.window_measurable fun u => ((NativeAmbient.eligible_iff B u).mp hk).2

theorem dyad_pos (hne : ∀ j b z, Eligible B j b z → σ j b z ≠ 0) (j : ℕ) :
    0 < measure read σ hσ {q : Front.Fine | q.1.1 = j} := by
  obtain ⟨b, _, hk⟩ := exists_eligible_on_dyad B j
  exact (row_dominated read σ hσ hk).pos_mono (row_dyad_pos σ j b 0 (hne j b 0 hk))

theorem base_incident_dominated (a : QG.Canonical.BH.Inputs B) : base a.read ≪ incidentFrontMeasure a :=
  (base_spec a.read).2.2.trans (Measure.absolutelyContinuous_sum_left fun n =>
    incidentFrontLaw_absolutelyContinuous a (denseSeq x.H.E n))

/-- The same measure is dominated by the windowed anchor once the input exists. -/
theorem anchor_dominated (a : QG.Canonical.BH.Inputs B) :
    measure a.read σ hσ ≪ NativeWindow.anchor a (ambient B σ hσ) := by
  have h := (base_incident_dominated a).add (Measure.AbsolutelyContinuous.refl (ambient B σ hσ))
  exact (h.add (h.map measurable_frontReverse)).restrict (Prod.fst ⁻¹' NativeFront.tags B)
    |>.restrict (Prod.fst ⁻¹' NativeWindow.window)

theorem placement_anchor_dominated (a : QG.Canonical.BH.Inputs B)
    (hplacement : (a.released.placement (r 0)).labelMeasure = measure a.read σ hσ) :
    (a.released.placement (r 0)).labelMeasure ≪ NativeWindow.anchor a (ambient B σ hσ) := by
  rw [hplacement]
  exact anchor_dominated σ hσ a

/-- Identifying the common placement measure at one radius supplies the native key support.
-/
theorem nativeKeySupport (a : QG.Canonical.BH.Inputs B) (S : OnInputs a)
    (hplacement : (a.released.placement (r 0)).labelMeasure = measure a.read σ hσ)
    {j : ℕ} (hj : B.clock.s.floor ≤ j) : NativeKeySupport a hj :=
  NativeFront.nativeKeySupport S ((placement_anchor_dominated σ hσ a hplacement).trans
    (NativeWindow.dominated a (ambient B σ hσ))) hj

end QG.Scalar.Binding.NativePreplacement
