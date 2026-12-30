import QG.Canonical.BlackHoles.ClockReadings
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SpectralBlockSum
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The terminal clock on the full sorted carrier, including the failure section. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical.BH.IdleLaw

namespace QG.Scalar.Evaporation.SortedSectionClock

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  (T : Table B) (settings : Finset (Live B)) (fail : Hilbert)

/-- The canonical terminal section keeps the complete joint old and new fibre. -/
abbrev Section (s : Live B) :=
  Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ)

abbrev sectionHilbert (s : Live B) : Hilbert where
  E := Section T s
  separable := by
    let : IsProbabilityMeasure (T.atKey s).frame.μ := (T.atKey s).frame.uniform.1
    let : MeasurableSpace.CountablyGenerated Mat3 :=
      inferInstanceAs (MeasurableSpace.CountablyGenerated (Axis → Axis → ℝ))
    let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    unfold Section terminalMeasure
    infer_instance

abbrev Index := Option {s : Live B // s ∈ settings}

abbrev block : Index settings → Hilbert
  | none => fail
  | some s => sectionHilbert T s

/-- The Hilbert sum has one coordinate per retained setting and one full
failure coordinate. It is available for an empty menu as well. -/
abbrev carrier : Hilbert where
  E := lp (fun k => (block T settings fail k).E) 2
  separable :=
    (lpPiLpₗᵢ (fun k => (block T settings fail k).E) ℂ).isometry.isEmbedding.separableSpace

/-- Evaluation of a retained or failure coordinate. -/
def coordinate (k : Index settings) :
    (carrier T settings fail).E →L[ℂ] (block T settings fail k).E :=
  lp.evalCLM ℂ (fun k => (block T settings fail k).E) 2 k

/-- Isometric inclusion of one coordinate into the full carrier. -/
def insert (k : Index settings) :
    (block T settings fail k).E →L[ℂ] (carrier T settings fail).E :=
  lp.singleContinuousLinearMap ℂ (fun k => (block T settings fail k).E) 2 k

@[simp] theorem coordinate_insert (k : Index settings) (v : (block T settings fail k).E) :
    coordinate T settings fail k (insert T settings fail k v) = v :=
  lp.single_apply_self (E := fun j => (block T settings fail j).E) 2 k v

theorem coordinate_insert_of_ne {k l : Index settings} (h : l ≠ k)
    (v : (block T settings fail k).E) :
    coordinate T settings fail l (insert T settings fail k v) = 0 :=
  lp.single_apply_ne (E := fun j => (block T settings fail j).E) 2 k v h

theorem eq_of_coordinates {u v : (carrier T settings fail).E}
    (h : ∀ k, coordinate T settings fail k u = coordinate T settings fail k v) : u = v :=
  lp.ext (funext h)

def failure : (carrier T settings fail).E →L[ℂ] fail.E :=
  coordinate T settings fail none

def view (s : Live B) : (carrier T settings fail).E →L[ℂ] Section T s :=
  if h : s ∈ settings then coordinate T settings fail (some ⟨s,h⟩) else 0

def seen (s : Live B) : Op (carrier T settings fail) :=
  if h : s ∈ settings then
    (insert T settings fail (some ⟨s,h⟩)).comp (coordinate T settings fail (some ⟨s,h⟩))
  else 0

theorem view_of_mem {s : Live B} (hs : s ∈ settings) :
    view T settings fail s = coordinate T settings fail (some ⟨s,hs⟩) :=
  dite_eq_left hs

@[simp] theorem view_of_notMem {s : Live B} (hs : s ∉ settings) :
    view T settings fail s = 0 :=
  dite_eq_right hs

theorem seen_of_mem {s : Live B} (hs : s ∈ settings) :
    seen T settings fail s = (insert T settings fail (some ⟨s,hs⟩)).comp
      (coordinate T settings fail (some ⟨s,hs⟩)) :=
  dite_eq_left hs

@[simp] theorem seen_of_notMem {s : Live B} (hs : s ∉ settings) :
    seen T settings fail s = 0 :=
  dite_eq_right hs

/-- Isometric inclusion of a retained terminal section. -/
def incl {s : Live B} (hs : s ∈ settings) :
    Iso (sectionHilbert T s) (carrier T settings fail) where
  toLinearMap := (insert T settings fail (some ⟨s,hs⟩)).toLinearMap
  norm_map' v := lp.norm_single (E := fun k => (block T settings fail k).E)
    (p := 2) (by norm_num) (some ⟨s,hs⟩) v

theorem incl_toContinuousLinearMap {s : Live B} (hs : s ∈ settings) :
    (incl T settings fail hs).toContinuousLinearMap = insert T settings fail (some ⟨s,hs⟩) := by
  ext v
  rfl

theorem incl_adjoint_eq_view {s : Live B} (hs : s ∈ settings) :
    (incl T settings fail hs).toContinuousLinearMap.adjoint = view T settings fail s := by
  rw [view_of_mem T settings fail hs]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact lp.inner_single_left (𝕜 := ℂ) (some ⟨s,hs⟩) u v

theorem projector_incl {s : Live B} (hs : s ∈ settings) :
    projector (incl T settings fail hs) = seen T settings fail s := by
  unfold projector
  rw [incl_adjoint_eq_view T settings fail hs, incl_toContinuousLinearMap T settings fail hs,
    seen_of_mem T settings fail hs, view_of_mem T settings fail hs]

/-- The setting projections are orthogonal, with zero projection off the menu. -/
theorem setting :
    (∀ s, Body.project (seen T settings fail s)) ∧
      Pairwise (fun s t => seen T settings fail s * seen T settings fail t = 0) := by
  constructor
  · intro s
    by_cases hs : s ∈ settings
    · rw [seen_of_mem T settings fail hs]
      constructor
      · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        intro u v
        change ⟪lp.single 2 (some ⟨s,hs⟩) (coordinate T settings fail (some ⟨s,hs⟩) u), v⟫_ℂ =
          ⟪u, lp.single 2 (some ⟨s,hs⟩) (coordinate T settings fail (some ⟨s,hs⟩) v)⟫_ℂ
        rw [lp.inner_single_left, lp.inner_single_right]
        rfl
      · apply ContinuousLinearMap.ext
        intro v
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
        rw [coordinate_insert T settings fail (some ⟨s,hs⟩)]
    · simp [Body.project, seen_of_notMem T settings fail hs]
  · intro s t hst
    by_cases hs : s ∈ settings
    · by_cases ht : t ∈ settings
      · rw [seen_of_mem T settings fail hs, seen_of_mem T settings fail ht]
        apply ContinuousLinearMap.ext
        intro v
        have hne : (some ⟨s,hs⟩ : Index settings) ≠ some ⟨t,ht⟩ :=
          fun h => hst (congrArg Subtype.val (Option.some.inj h))
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          coordinate_insert_of_ne T settings fail hne, map_zero, zero_apply]
      · simp [seen_of_notMem T settings fail ht]
    · simp [seen_of_notMem T settings fail hs]

theorem norm_seen_eq_view (s : Live B) (v : (carrier T settings fail).E) :
    ‖seen T settings fail s v‖ = ‖view T settings fail s v‖ := by
  by_cases hs : s ∈ settings
  · rw [seen_of_mem T settings fail hs, view_of_mem T settings fail hs]
    exact lp.norm_single (p := 2) (by norm_num) _ _
  · simp [seen_of_notMem T settings fail hs, view_of_notMem T settings fail hs]

/-- The full squared norm is the sum of the failure norm and all retained weights. -/
theorem norm_sq_eq (v : (carrier T settings fail).E) :
    ‖v‖ ^ 2 = ‖failure T settings fail v‖ ^ 2 +
      ∑ s ∈ settings, ‖view T settings fail s v‖ ^ 2 := by
  calc
    ‖v‖ ^ 2 = ∑' k, ‖coordinate T settings fail k v‖ ^ 2 := by
      change ‖v‖ ^ 2 = ∑' k, ‖v k‖ ^ 2
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
    _ = _ := by
      rw [tsum_fintype, Fintype.sum_option, ← Finset.attach_eq_univ]
      congr 1
      rw [← Finset.sum_attach settings (fun s => ‖view T settings fail s v‖ ^ 2)]
      apply Finset.sum_congr rfl
      intro s _
      rw [view_of_mem T settings fail s.property]

private theorem failureSpectrum_exists (dummy : Four) :
    ∃ S : Spectral fail Four, ∀ U, MeasurableSet U → ∀ u : fail.E,
      S.P U u = if dummy ∈ U then u else 0 := by
  apply QG.Spectral.diagonalSpectral (fun u : fail.E => u) (fun _ => dummy)
  · rw [QG.Recognition.totalSpan]
    exact dense_univ.mono (fun u _ => Submodule.subset_span ⟨u, rfl⟩)
  · intro _ _ h
    exact (h rfl).elim

private theorem sectionSpectrum_exists (s : Live B) :
    ∃ S : Spectral (sectionHilbert T s) Four, ∀ U, MeasurableSet U → ∀ u : Section T s,
      ∀ᵐ p ∂terminalMeasure (T.atKey s).frame.μ,
        (show Section T s from S.P U u) p = if p.1 ∈ U then u p else 0 := by
  obtain ⟨S, hS, _⟩ := QG.Scalar.Microscopic.ClockAnalysisDilation.coefficientSpectral
    (K := sectionHilbert T s) (H := (T.atKey s).join.total)
    (μ := terminalMeasure (T.atKey s).frame.μ) (LinearIsometryEquiv.refl ℂ _)
    Prod.fst measurable_fst
  refine ⟨S, fun U hU u => ?_⟩
  have ha := hS U hU u
  change ⇑(S.P U u : Section T s) =ᵐ[terminalMeasure (T.atKey s).frame.μ]
    (Prod.fst ⁻¹' U).indicator u at ha
  filter_upwards [ha] with p hp
  simpa only [Set.indicator, Set.mem_preimage] using hp

private def blockClock (dummy : Four) : ∀ k, Spectral (block T settings fail k) Four
  | none => (failureSpectrum_exists fail dummy).choose
  | some s => (sectionSpectrum_exists T s).choose

/-- The joint clock reads the full age and centre on retained sections, and
assigns the supplied dummy label to the whole failure section. -/
def clock (dummy : Four) : Spectral (carrier T settings fail) Four :=
  QG.Scalar.Binding.SpectralBlockSum.blockSpectrum (LinearIsometryEquiv.refl ℂ _)
    (blockClock T settings fail dummy)

private theorem coordinate_cut (dummy : Four) {U : Set Four} (hU : MeasurableSet U)
    (v : (carrier T settings fail).E) (k : Index settings) :
    coordinate T settings fail k ((clock T settings fail dummy).P U v) =
      (blockClock T settings fail dummy k).P U (coordinate T settings fail k v) :=
  QG.Scalar.Binding.SpectralBlockSum.blockSpectrum_cut (LinearIsometryEquiv.refl ℂ _)
    (blockClock T settings fail dummy) hU v k

/-- The exact measurable cut required by the canonical sorted read. -/
theorem restore (dummy : Four) (U : Set Four) (hU : MeasurableSet U)
    (s : Live B) (v : (carrier T settings fail).E) :
    ∀ᵐ p ∂terminalMeasure (T.atKey s).frame.μ,
      view T settings fail s ((clock T settings fail dummy).P U v) p =
        if p.1 ∈ U then view T settings fail s v p else 0 := by
  by_cases hs : s ∈ settings
  · rw [view_of_mem T settings fail hs]
    rw [coordinate_cut T settings fail dummy hU v (some ⟨s,hs⟩)]
    exact (sectionSpectrum_exists T s).choose_spec U hU
      (coordinate T settings fail (some ⟨s,hs⟩) v)
  · simp only [view_of_notMem T settings fail hs, zero_apply]
    filter_upwards [Lp.coeFn_zero (E := (T.atKey s).join.total.E)
      (p := 2) (μ := terminalMeasure (T.atKey s).frame.μ)] with p hp
    change (0 : Section T s) p = 0 at hp
    rw [hp]
    split <;> rfl

/-- On the full failure coordinate the clock cut is the identity or zero
according to whether the event contains the dummy label. -/
theorem failure_cut (dummy : Four) {U : Set Four} (hU : MeasurableSet U)
    (v : (carrier T settings fail).E) :
    failure T settings fail ((clock T settings fail dummy).P U v) =
      if dummy ∈ U then failure T settings fail v else 0 := by
  unfold failure
  rw [coordinate_cut T settings fail dummy hU]
  exact (failureSpectrum_exists fail dummy).choose_spec U hU _

end QG.Scalar.Evaporation.SortedSectionClock
