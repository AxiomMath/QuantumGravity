import QG.Scalar.Integration.ClockCoordinates.RegisteredLineReferenceRows
import QG.Scalar.BlackHoles.Binding.Occupation.NativePreplacement

/-! The native fine-label reference from the original read spectrum and row laws. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Integration.RegisteredLineReference

open QG.Scalar.Binding.NativeAmbient (Row encode)
open private measurable_frontReverse from QG.Scalar.BlackHoles.Barriers.Apertures.IncidentFrontMeasure
open private row_ae row_dyad_pos from QG.Scalar.BlackHoles.Binding.Occupation.NativeAmbient

set_option autoImplicit false

variable {H K : Hilbert} (L : Spectral K Front.Fine) (enter : Between H K)

private def denseLaw (n : ℕ) : Measure Front.Fine := L.law (enter (denseSeq H.E n))

private def denseSum : Measure Front.Fine := Measure.sum (denseLaw L enter)

private instance denseSum_sfinite : SFinite (denseSum L enter) := by
  let (n : ℕ) : IsFiniteMeasure (denseLaw L enter n) := L.finite _
  unfold denseSum
  infer_instance

private def base : Measure Front.Fine :=
  (exists_isFiniteMeasure_absolutelyContinuous (denseSum L enter)).choose

private theorem base_spec :
    IsFiniteMeasure (base L enter) ∧ denseSum L enter ≪ base L enter ∧
      base L enter ≪ denseSum L enter :=
  (exists_isFiniteMeasure_absolutelyContinuous (denseSum L enter)).choose_spec

private instance base_finite : IsFiniteMeasure (base L enter) := (base_spec L enter).1

private theorem entered_base_dominated (v : H.E) : L.law (enter v) ≪ base L enter := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hNull => ?_
  have hAllNull : ∀ n, denseLaw L enter n S = 0 := by
    have hSum : denseSum L enter S = 0 := (base_spec L enter).2.1 hNull
    rwa [denseSum, Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero] at hSum
  have hDense (n : ℕ) : L.P S (enter (denseSeq H.E n)) = 0 := by
    have h := L.mass (enter (denseSeq H.E n)) S hS
    change (denseLaw L enter n).real S = _ at h
    rw [Measure.real, hAllNull n, ENNReal.toReal_zero] at h
    simpa using h.symm
  have hAll : (fun z => L.P S (enter z)) = fun _ => 0 :=
    (denseRange_denseSeq H.E).equalizer
      ((L.P S).continuous.comp enter.continuous) continuous_const (funext hDense)
  let _ := L.finite (enter v)
  have hZero : (L.law (enter v)).real S = 0 := by
    simpa [congrFun hAll v] using L.mass (enter v) S hS
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ S), ← Measure.real, hZero, ENNReal.ofReal_zero]

private def carrier (s : Schedule) (μ : Measure Front.Fine) : Measure Front.Fine :=
  (μ + μ.map Front.reverse).restrict (Prod.fst ⁻¹' tags s)

private theorem carrier_reverse (s : Schedule) (μ : Measure Front.Fine) :
    MeasurePreserving Front.reverse (carrier s μ) (carrier s μ) := by
  let ν := μ + μ.map Front.reverse
  have hrev : MeasurePreserving Front.reverse ν ν := by
    refine ⟨measurable_frontReverse, ?_⟩
    unfold ν
    rw [Measure.map_add _ _ measurable_frontReverse,
      Measure.map_map measurable_frontReverse measurable_frontReverse]
    have hinv : Front.reverse ∘ Front.reverse = id := funext Front.reversal
    rw [hinv, Measure.map_id, add_comm]
  exact hrev.restrict_preimage (measurable_fst (tags_measurable s))

private theorem windowed_dominates (s : Schedule) {μ ν : Measure Front.Fine} (h : ν ≪ μ)
    (htags : ∀ᵐ q ∂ν, q.1 ∈ tags s) (hwindow : ∀ᵐ q ∂ν, q.1 ∈ QG.Scalar.Binding.NativeWindow.window) :
    ν ≪ (carrier s μ).restrict (Prod.fst ⁻¹' QG.Scalar.Binding.NativeWindow.window) := by
  have hμ : μ ≤ μ + μ.map Front.reverse := Measure.le_add_right le_rfl
  have hcut := (h.trans (Measure.absolutelyContinuous_of_le hμ)).restrict (Prod.fst ⁻¹' tags s)
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ q ∂ν, q ∈ Prod.fst ⁻¹' tags s from htags)] at hcut
  have h' := hcut.restrict (Prod.fst ⁻¹' QG.Scalar.Binding.NativeWindow.window)
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ q ∂ν,
    q ∈ Prod.fst ⁻¹' QG.Scalar.Binding.NativeWindow.window from hwindow)] at h'
  exact h'

variable (s : Schedule) (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j b z, Eligible s j b z → SFinite (σ j b z))

/-- Symmetrize the entered and row references, then apply the native tag and aperture cuts. -/
def measure : Measure Front.Fine :=
  (carrier s (base L enter + ambient s σ hσ)).restrict (Prod.fst ⁻¹' QG.Scalar.Binding.NativeWindow.window)

instance finite : IsFiniteMeasure (measure L enter s σ hσ) := by
  unfold measure carrier
  infer_instance

theorem reverse :
    MeasurePreserving Front.reverse (measure L enter s σ hσ) (measure L enter s σ hσ) :=
  (carrier_reverse s (base L enter + ambient s σ hσ)).restrict_preimage
    (measurable_fst QG.Scalar.Binding.NativeWindow.window_measurable)

theorem native :
    ∀ᵐ q ∂measure L enter s σ hσ, Eligible s q.1.1 (BH.total q.1) q.1.2.2.1 := by
  have htag : ∀ᵐ q ∂carrier s (base L enter + ambient s σ hσ), q.1 ∈ tags s :=
    ae_restrict_mem (measurable_fst (tags_measurable s))
  have hwin : ∀ᵐ q ∂measure L enter s σ hσ, q.1 ∈ QG.Scalar.Binding.NativeWindow.window :=
    ae_restrict_mem (measurable_fst QG.Scalar.Binding.NativeWindow.window_measurable)
  filter_upwards [htag.filter_mono ae_restrict_le, hwin] with q ht hw
  exact (eligible_iff s q.1).mpr ⟨ht, hw⟩

/-- The cuts keep an entered law if its fine labels are eligible almost everywhere. -/
theorem entered_dominated (v : H.E)
    (h : ∀ᵐ q ∂L.law (enter v), Eligible s q.1.1 (BH.total q.1) q.1.2.2.1) :
    L.law (enter v) ≪ measure L enter s σ hσ :=
  windowed_dominates s ((entered_base_dominated L enter v).add_right (ambient s σ hσ))
    (h.mono fun q hq => ((eligible_iff s q.1).mp hq).1)
    (h.mono fun q hq => ((eligible_iff s q.1).mp hq).2)

theorem row_dominated {j : ℕ} {b z : ℝ} (hk : Eligible s j b z) :
    (σ j b z).map (encode j b z) ≪ measure L enter s σ hσ := by
  apply windowed_dominates s ((ambient_row_dominated s σ hσ hk).add_right' (base L enter))
  · exact row_ae σ (tags_measurable s) fun u => ((eligible_iff s (encode j b z u).1).mp hk).1
  · exact row_ae σ QG.Scalar.Binding.NativeWindow.window_measurable fun u =>
      ((eligible_iff s (encode j b z u).1).mp hk).2

theorem dyad_pos (hne : ∀ j b z, Eligible s j b z → σ j b z ≠ 0) (j : ℕ) :
    0 < measure L enter s σ hσ {q : Front.Fine | q.1.1 = j} := by
  obtain ⟨b, _, hk⟩ := exists_eligible_on_dyad s j
  exact (row_dominated L enter s σ hσ hk).pos_mono (row_dyad_pos σ j b 0 (hne j b 0 hk))

/-- Specializing the unplaced inputs gives exactly the original installed measure. -/
theorem measure_eq_nativePreplacement
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F} {e : ℝ} {ρ : Measure Mat3}
    {C : Front.Centre} (read : QG.Canonical.BH.Front.Read B e ρ C)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j b z, QG.Scalar.Binding.NativeAmbient.Eligible B j b z → SFinite (σ j b z)) :
    measure read.L read.enter B.clock.s σ hσ = QG.Scalar.Binding.NativePreplacement.measure read σ hσ :=
  rfl

end QG.Scalar.Integration.RegisteredLineReference
