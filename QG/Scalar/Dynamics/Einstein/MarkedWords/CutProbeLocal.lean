import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbe
import QG.Scalar.Fields.Operators.HighField
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT

/-! Exterior locality for the cutoff probe and the high maximum-TT event. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Canonical.BodyPlacement
open QG.Canonical.InstalledSupply (lowEdge)
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private shearKick_commutes_of_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private spin_event_support_iff from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection
open private impulseMaxTT_ignoresActive from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT

set_option autoImplicit false

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

/-- For large dyads, the cutoff leg and the entire contracted shear lie
inside the low-frequency ball. -/
theorem probePiece_local {c : Constants} (z : Label) :
    ∀ᶠ d : ℝ in atTop, ∀ (a : ProbePoint) {H : Set Space3}, MeasurableSet H →
      H ⊆ {k | ‖k‖ ≤ d^(2/25:ℝ)} →
      let U := (lateShear c).W completedSectors whiteBasis (H.indicator (probeLeg c z a))
      ∀ {V : Set Space3},
      {k | frequency c k ≤ d^(3/20 : ℝ)} ⊆ V →
      ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) →
      ∀ v, U (completedSectors.displacement f v) =
        completedSectors.displacement f (U v) := by
  have hLength : 0 ≤ c.length := by
    unfold Constants.length
    exact Real.sqrt_nonneg _
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/20-2/25)).eventually_ge_atTop c.length,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/20)).eventually_ge_atTop (lowEdge (base c))]
    with d hd hGrow hEdge a H hH hSub U V hV f hf hfV v
  have hRadius : c.length*d^(2/25 : ℝ) ≤ d^(3/20 : ℝ) := calc
    _ ≤ d^(3/20-2/25 : ℝ)*d^(2/25 : ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hd.le _)
    _ = _ := by rw [← Real.rpow_add hd, sub_add_cancel]
  have hLeg : ∀ᵐ k ∂volume, k ∉ V → H.indicator (probeLeg c z a) k = 0 := by
    apply ae_of_all
    intro k hk
    apply indicator_of_notMem
    intro h
    exact hk (hV ((mul_le_mul_of_nonneg_left (hSub h) hLength).trans hRadius))
  have hHigh : HighFieldSupport (base c) f :=
    hfV.mono fun k hk h => hk (hV (h.le.trans hEdge))
  refine shearKick_commutes_of_support (amplitude_indicator (probeLeg_valid z a) hH) hf hLeg hfV (fun u => ?_) v
  rw [(lateShear c).swap₁]
  exact shear_contraction_high (x := base c) (lateShear c) completedSectors whiteBasis rfl hHigh _ _

theorem cutProbe_local {c : Constants} (z : Label) :
    ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint, ∀ {V : Set Space3},
      {k | frequency c k ≤ d^(3/20 : ℝ)} ⊆ V →
      ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) →
      ∀ v, cutProbe c z d a (completedSectors.displacement f v) =
        completedSectors.displacement f (cutProbe c z d a v) := by
  filter_upwards [probePiece_local (c := c) z] with d hd a
  exact hd a (measurableSet_le measurable_norm measurable_const) Subset.rfl

private theorem probePiece_event {c : Constants} (z : Label) :
    ∀ᶠ d : ℝ in atTop, ∀ (a : ProbePoint) {H : Set Space3}, MeasurableSet H →
      H ⊆ {k | ‖k‖ ≤ d^(2/25:ℝ)} →
      let U := (lateShear c).W completedSectors whiteBasis (H.indicator (probeLeg c z a))
      ∀ P : SpinShellObservable Prop,
      P.ignoresActive {k | frequency c k ≤ d^(3/20 : ℝ)} →
      ∀ {D : Set Prop}, MeasurableSet D →
        Function.Commute ((P.spectral completedSectors).P D) U := by
  filter_upwards [probePiece_local (c := c) z] with d hLocal a H hH hSub U P hP D hD v
  let V : Set Space3 := {k | frequency c k ≤ d^(3/20 : ℝ)}
  have hV : MeasurableSet V :=
    measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
  have hHousing := impulse_housing_eq (base c) completedSectors rfl
  have hComm (f : Amp) (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0)
      (u : completedHilbert.E) :
      U ((housingSectors (base c)).displacement f u) =
        (housingSectors (base c)).displacement f (U u) := by
    rw [hHousing]
    exact hLocal a hH hSub (Subset.rfl : V ⊆ V) f hf hfV u
  have h := (impulse_spin_event_of_local (x := base c) hV U hComm P hP hD v).1
  rw [hHousing] at h
  exact h

private theorem cutProbe_event {c : Constants} (z : Label) :
    ∀ᶠ d : ℝ in atTop, ∀ (a : ProbePoint) (P : SpinShellObservable Prop),
      P.ignoresActive {k | frequency c k ≤ d^(3/20 : ℝ)} →
      ∀ {D : Set Prop}, MeasurableSet D →
        Function.Commute ((P.spectral completedSectors).P D) (cutProbe c z d a) := by
  filter_upwards [probePiece_event (c := c) z] with d hd a
  exact hd a (measurableSet_le measurable_norm measurable_const) Subset.rfl

/-- Each exterior spin-shell event is preserved by the cutoff probe. -/
theorem cutProbe_exterior {c : Constants} (z : Label) :
    ∀ᶠ d : ℝ in atTop, ∀ (a : ProbePoint) (P : SpinShellObservable Prop),
      P.ignoresActive {k | frequency c k ≤ d^(3/20 : ℝ)} →
      ∀ v, Supported (base c) v (fun _ k σ => P.value k σ) →
        Supported (base c) (cutProbe c z d a v) (fun _ k σ => P.value k σ) := by
  filter_upwards [cutProbe_event (c := c) z] with d hEvent a P hP v hv
  have hD : MeasurableSet ({True} : Set Prop) := measurableSet_singleton _
  have hSupport (u : completedHilbert.E) :
      Supported (base c) u (fun _ k σ => P.value k σ) ↔
        (P.spectral completedSectors).P ({True} : Set Prop)ᶜ u = 0 := by
    simpa only [mem_singleton_iff, eq_iff_iff, iff_true] using!
      spin_event_support_iff (x := base c) P completedSectors rfl hD u
  exact (hSupport _).mpr ((hEvent a P hP hD.compl v).trans
    (by rw [(hSupport _).mp hv, map_zero]))

/-- The cutoff probe preserves either truth value of each maximum-TT test
in a frequency window above the active band. -/
theorem probePiece_tt {c : Constants} (z : Label) :
    ∀ᶠ d : ℝ in atTop, ∀ (a : ProbePoint) {H : Set Space3}, MeasurableSet H →
      H ⊆ {k | ‖k‖ ≤ d^(2/25:ℝ)} →
      let U := (lateShear c).W completedSectors whiteBasis (H.indicator (probeLeg c z a))
      ∀ v, ShiftOuterTT c (d^(3/20 : ℝ)) v (U v) := by
  filter_upwards [probePiece_event (c := c) z] with d hEvent a H hH hCut U v
  have hTransport : RetainedTTTransport (x := base c) (d^(3/20 : ℝ)) U :=
    sharp_retained_tt_transport_of_commutes (x := base c) completedSectors rfl _
      (fun I hI hSub D hD => hEvent a hH hCut (impulseMaxTTObservable c I hI)
        (impulseMaxTT_ignoresActive hI (fun _ hk _ he => hk.trans_lt (hSub he))) hD)
  exact fun {I} hI hSub p => hTransport I hI hSub p

theorem cutProbe_tt {c : Constants} (z : Label) :
    ∀ᶠ d : ℝ in atTop, ∀ a v, ShiftOuterTT c (d^(3/20 : ℝ)) v (cutProbe c z d a v) := by
  filter_upwards [probePiece_tt (c := c) z] with d hd a
  exact hd a (measurableSet_le measurable_norm measurable_const) Subset.rfl

end QG.Scalar.Dynamics.Radiation
