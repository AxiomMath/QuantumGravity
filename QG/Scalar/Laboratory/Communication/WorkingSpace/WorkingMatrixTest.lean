import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingAxes
import QG.Scalar.Laboratory.Communication.WorkingSpace.LowOpening
import QG.Scalar.Laboratory.Communication.WorkingSpace.LowCommutant
import QG.Scalar.Laboratory.Communication.Offers.ScaledSpares
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowTests

/-! A single working matrix unit has a first-order row test with rapid error. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Boson Canonical.InstalledSupply OccupationSeries
open private matrixUnit_on_column from QG.Scalar.Laboratory.Communication.WorkingSpace.BlockUnits

set_option autoImplicit false

private theorem workingMatrix_carry_of_columns {H : Hilbert} {ι : Type}
    (D D' : Columns H (ι → ℕ)) (J : Unitary H H) (V : D.rem.E → D'.rem.E)
    (hV : ∀ a v, J (D.V a v) = D'.V a (V v)) (a b : ι → ℕ) :
    carry J (matrixUnit D a b) = matrixUnit D' a b := by
  have h : carry J (matrixUnit D a b) * unitaryOp J =
      matrixUnit D' a b * unitaryOp J := by
    apply onTotal (QG.Scalar.Laboratory.labColumnTotal D)
    rintro ⟨d, v⟩
    change carry J (matrixUnit D a b) (J (D.V d v)) = matrixUnit D' a b (J (D.V d v))
    rw [carryAt, hV d v, matrixUnit_on_column, matrixUnit_on_column]
    by_cases hb : b = d
    · rw [ite_eq_left hb, ite_eq_left hb, hV]
    · rw [ite_eq_right hb, ite_eq_right hb, map_zero]
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u, rfl⟩ := J.surjective v
  exact DFunLike.congr_fun h u

private theorem workingMatrix_norm_le {H : Hilbert} {ι : Type}
    (D : Columns H (ι → ℕ)) (a b : ι → ℕ) : ‖matrixUnit D a b‖ ≤ 1 := by
  rw [matrixUnit]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (D.V a).norm_toContinuousLinearMap_le).trans
    (D.V b).norm_toContinuousLinearMap_le

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m : ℕ}

/-- At every sufficiently large scale, the corrected working axes supply
a commuting contractive row test for the given matrix unit. The graph
order is one on both the physical and the ordinary inputs. -/
theorem eventually_workingMatrixTest (E₀ : Equipment w₀ 1 n)
    (F₀ : Canonical.Spares.Frame E₀.D m) (w : Field x) (b : StageIndex n → ℕ) :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop,
      ∀ (E : Equipment w (physicalS j) n), E.D = ScaledSpares.stageOrdinary E₀ E →
        ∀ {ε : ℝ} (U : Canonical.Timing.StockBand E.modes j ε) {F : Canonical.Spares.Frame U.D m} {order : ℕ}
          (P : Frame U F order),
          P.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q →
          P.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p →
          ∀ G : Unitary x.H x.H, QG.Scalar.Laboratory.LabWorkingGauge E.modes G →
            let Q := carry (E₀.B.scaling (physicalS j)) (matrixUnit E₀.D.toColumns b 0)
            RowTest x E₀.B j 1 (δ j) (carry G Q) Q := by
  obtain ⟨δ, hRapid, hUnits⟩ := eventually_unitDifferences E₀.a E₀.B E₀.b E₀.hx w (StageIndex n)
  let weight := wt b ^ differenceDegree (StageIndex n)
  refine ⟨fun j => δ j * weight, hRapid.mul_right (PolynomialPrice.const weight), ?_⟩
  filter_upwards [E₀.eventually_referenceWorkingAxes F₀ 5, hUnits] with j hAxes hUnit
  obtain ⟨hRefQ, hRefP, hRawQ, hRawP, hErrQ, hErrP⟩ := hAxes
  obtain ⟨_, hCompare⟩ := hUnit
  intro E hD ε U F order P hPq hPp G hG
  let qRef := fun i : StageIndex n => referenceQ x (physicalS j) F₀.q (.inl i)
  let pRef := fun i : StageIndex n => referenceP x (physicalS j) F₀.q F₀.p (.inl i)
  obtain ⟨A', hAq, hAp, hLowQ, hLowP, _⟩ :=
    installed_working_frame_exists E₀.a E₀.B E₀.b E₀.hx P
  have hL : PhysicalLadders w j qRef pRef A'.toColumns := by
    apply physicalLadders_of_dilatedAxes A'
    · simp only [hAq, hPq, qRef, Function.comp_def]
    · simp only [hAp, hPp, pRef, Function.comp_def]
  obtain ⟨hScaleQ, hScaleP⟩ := StageScaling.axes_dilate E.hS E₀.axes E.axes
  have hR := physicalLadders_of_dilatedAxes E.modes hScaleQ hScaleP
  have hPhysical := (hCompare hRefQ hRefP hRawQ hRawP hErrQ hErrP
    A'.toColumns E.modes.toColumns hL).1 hR b 0
  have hOrdinary := (hCompare hRefQ hRefP hRawQ hRawP hErrQ hErrP
    A'.toColumns E₀.D.toColumns hL).2 (E₀.freeLadders_of_field w) b 0
  let J := E₀.B.scaling (physicalS j)
  let Q := carry J (matrixUnit E₀.D.toColumns b 0)
  have hPhysicalRow : carry G Q = matrixUnit E.modes.toColumns b 0 := by
    have hScaled : Q = matrixUnit (ScaledSpares.stageOrdinary E₀ E).toColumns b 0 :=
      workingMatrix_carry_of_columns E₀.D.toColumns (ScaledSpares.stageOrdinary E₀ E).toColumns
        J id (fun a v => (ScaledSpares.stageOrdinary_apply E₀ E a v).symm) b 0
    rw [hScaled, ← hD]
    obtain ⟨V, hV⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := E.D) hG
    exact workingMatrix_carry_of_columns E.D.toColumns E.modes.toColumns G V hV b 0
  have hPull : pullOp J Q = matrixUnit E₀.D.toColumns b 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change J.symm (carry J (matrixUnit E₀.D.toColumns b 0) (J v)) = _
    rw [carryAt, J.symm_apply_apply]
  change RowTest x E₀.B j 1 (δ j * weight) (carry G Q) Q
  refine ⟨matrixUnit A'.toColumns b 0,
    low_matrixUnit_bandCommutes E₀.a E₀.B E₀.b E₀.hx w A'.skew hLowQ hLowP A'.toColumns A'.numbers b 0,
    workingMatrix_norm_le A'.toColumns b 0, ?_, ?_⟩
  · rw [hPhysicalRow]
    intro v C hv
    change ‖matrixUnit E.modes.toColumns b 0 v - matrixUnit A'.toColumns b 0 v‖ ≤ _
    rw [norm_sub_rev]
    simpa only [LinearIsometryEquiv.coe_refl, id_eq, wt_zero, one_pow, mul_one, weight] using hPhysical hv
  · change RowDifference _ _ 1 (δ j * weight) (matrixUnit A'.toColumns b 0) (pullOp J Q)
    rw [hPull]
    simpa only [wt_zero, one_pow, mul_one, weight] using hOrdinary

end QG.Scalar.Measurements.Laboratory
