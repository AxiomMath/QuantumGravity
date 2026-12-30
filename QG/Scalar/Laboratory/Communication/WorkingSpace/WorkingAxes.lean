import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseLabels
import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleUnits
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisLabels

/-! The reference estimates on the addressed quadratures and the exact
physical and ordinary ladder presentations on those addresses. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Recognition Boson Canonical.InstalledSupply

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m : ℕ}

/-- Restrict the reference estimate to the addressed part of the spare frame. -/
theorem Equipment.eventually_referenceWorkingAxes (E₀ : Equipment w₀ 1 n)
    (F₀ : Canonical.Spares.Frame E₀.D m) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      let q' := fun i : StageIndex n => referenceQ x (physicalS j) F₀.q (.inl i)
      let p' := fun i : StageIndex n => referenceP x (physicalS j) F₀.q F₀.p (.inl i)
      AxisBudget j k q' ∧ AxisBudget j k p' ∧
        AxisBudget j k E₀.modes.q ∧ AxisBudget j k E₀.modes.p ∧
        AxisError j q' E₀.modes.q ∧ AxisError j p' E₀.modes.p := by
  have hq (i : StageIndex n) : ReferenceLabel
      (fun j => referenceQ x (physicalS j) F₀.q (.inl i)) (E₀.modes.q i) := by
    rw [← (F₀.first i).1]
    exact (ReferenceLabel.axes x F₀.pairs (E₀.spare_weighted F₀) (.inl i)).1
  have hp (i : StageIndex n) : ReferenceLabel
      (fun j => referenceP x (physicalS j) F₀.q F₀.p (.inl i)) (E₀.modes.p i) := by
    rw [← (F₀.first i).2]
    exact (ReferenceLabel.axes x F₀.pairs (E₀.spare_weighted F₀) (.inl i)).2
  filter_upwards [eventually_axisBudget hq k, eventually_axisBudget hp k] with j hqj hpj
  exact ⟨hqj.1, hpj.1, hqj.2.1, hpj.2.1, hqj.2.2, hpj.2.2⟩

theorem physicalLadders_of_dilatedAxes {ι : Type} (T : OscFrame w ι) {j : ℕ}
    {q p : ι → Amp} (hq : T.q = dilate (physicalS j) ∘ q)
    (hp : T.p = dilate (physicalS j) ∘ p) : PhysicalLadders w j q p T.toColumns := by
  refine ⟨by rw [← hq, ← hp]; exact T.skew, ?_⟩
  intro i a u
  have hQi := congrFun hq i
  have hPi := congrFun hp i
  simpa only [LinearIsometryEquiv.coe_refl, id_eq, hQi, hPi, Function.comp_apply] using T.numbers i a u

/-- The ordinary ladder graph on the original columns is shared by all
fields on this realization. -/
theorem Equipment.freeLadders_of_field (E₀ : Equipment w₀ 1 n) (w : Field x) :
    FreeLadders w E₀.modes.q E₀.modes.p E₀.D.toColumns := by
  refine ⟨E₀.modes.skew, ?_⟩
  intro i a u
  have hq₀ := Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w₀ (E₀.modes.skew.1 i).1
  have hp₀ := Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w₀ (E₀.modes.skew.1 i).2
  have hq := Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w (E₀.modes.skew.1 i).1
  have hp := Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w (E₀.modes.skew.1 i).2
  obtain ⟨hQa, hPa⟩ := E₀.D.ladder i a u
  exact ⟨(hq.2 _ _).mp ((hq₀.2 _ _).mpr hQa), (hp.2 _ _).mp ((hp₀.2 _ _).mpr hPa)⟩

/-- The corresponding ordinary spectral projections are shared as well. -/
theorem Equipment.freeEvents_eq (E₀ : Equipment w₀ 1 n) (w : Field x)
    {f : Amp} (hf : Amplitude f) {V : Set ℝ} (hV : MeasurableSet V) :
    (w₀.freeΦ f).P V = (w.freeΦ f).P V := by
  rw [← boundedInd _ hV, ← boundedInd _ hV]
  apply ContinuousLinearMap.ext
  intro v
  have h := Fields.stone_law (Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w₀ hf)
    (Fields.field_ordinary x E₀.a E₀.B E₀.b E₀.hx w hf)
    (LinearIsometryEquiv.refl ℂ x.H.E) (fun _ _ => rfl)
  exact (transferBounded h (indBB hV) v).symm

end QG.Scalar.Measurements.Laboratory
