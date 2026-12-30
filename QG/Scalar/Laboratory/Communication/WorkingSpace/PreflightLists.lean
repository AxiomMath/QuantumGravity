import QG.Scalar.Laboratory.Communication.Probes.SignedDates
import QG.Scalar.Laboratory.Communication.Probes.Placement
import QG.Scalar.Laboratory.Controls.LabCloseColumns
import QG.Recognition.Amplification

/-! Announce the whole family of dated columns on the elementary space
before choosing the installed projection. Dates and signed durations
vary independently, and the row set includes all adjoint products. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Recognition
open private Sections readFrame readFrame_apply dialOp from QG.Scalar.Laboratory.Communication.Controllers.Interaction
open private QG.Scalar.Laboratory.labPacket_memLp from QG.Scalar.Laboratory.Controls.LabCloseColumns

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {j : ℕ}

private def incidentPacket (x : Realized c) (E : Envelopes) (j : ℕ) :
    x.H.E →L[ℂ] Sections x :=
  let T : ℂ →L[ℂ] x.H.E →L[ℂ] x.H.E := ContinuousLinearMap.lsmul ℂ ℂ
  (T.flip.compLpL₂ 2 volume).flip ((QG.Scalar.Laboratory.labPacket_memLp E j).toLp _)

private theorem incidentPacket_ae (E : Envelopes) (v : x.H.E) :
    ⇑(incidentPacket x E j v) =ᵐ[volume] fun X => packet E j X • v := by
  let T : ℂ →L[ℂ] x.H.E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h := QG.Scalar.Laboratory.labPacket_memLp E j
  exact (T.coeFn_compLpL (p := 2) (μ := volume) (h.toLp _)).trans
    (h.coeFn_toLp.mono fun X hX => congrArg T hX)

private def onStock {H : Hilbert} (τ : State H) : Op H →L[ℂ] Idle H ℕ :=
  let z : Idle H ℕ := ⟨τ.vec, memℓp_gen (by simpa using τ.trace_one.summable)⟩
  let F : Op H →ₗ[ℂ] Idle H ℕ := {
    toFun := fun C => amplify ℕ C z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  F.mkContinuous ‖z‖ fun C => by
    rw [mul_comm]
    exact ((amplify ℕ C).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (amplifyBound ℕ C) (norm_nonneg _))

private def mixedList (D : Labels x j) (hj : 2 ≤ j) (E : Envelopes)
    (d : Op x.H) (τ : State x.H) (p : Op x.H × ℝ × ℝ) : Idle x.H ℕ :=
  onStock τ ((readFrame D hj).adjoint.comp ((dialFlow x j d p.2.2).comp
    ((p.1.compLpL 2 volume).comp
      ((dialFlow x j d (p.2.1 + physicalS j)).comp (incidentPacket x E j)))))

private theorem dialFlow_continuous (x : Realized c) (j : ℕ) (d : Op x.H) :
    Continuous (dialFlow x j d) := by
  let : NormedAlgebra ℚ (Sections x →L[ℂ] Sections x) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Sections x →L[ℂ] Sections x)
  exact NormedSpace.exp_continuous.comp
    (show Continuous (fun a : ℝ => (-Complex.I * (a / physicalS j : ℝ)) • dialOp x j d) by fun_prop)

private theorem mixedList_continuous (D : Labels x j) (hj : 2 ≤ j) (E : Envelopes)
    (d : Op x.H) (τ : State x.H) : Continuous (mixedList D hj E d τ) := by
  have hR : Continuous (fun C : Op x.H => C.compLpL 2 (volume : Measure Forty)) :=
    ((ContinuousLinearMap.id ℂ (Op x.H)).compLpL₂ 2 volume).continuous
  have ht := dialFlow_continuous x j d
  exact (onStock τ).continuous.comp (continuous_const.clm_comp
    ((ht.comp continuous_snd.snd).clm_comp ((hR.comp continuous_fst).clm_comp
      ((ht.comp (continuous_snd.fst.add continuous_const)).clm_comp continuous_const))))

variable {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}

def afterRow (U : Canonical.Timing.StockBand A j ε) (τ : State x.H)
    (R : Op x.H) (t h : ℝ) : ℕ → Forty → x.H.E :=
  flight U (fun i X => R (Canonical.Timing.lowColumn U τ t i X)) h

private theorem mixedList_high (U : Canonical.Timing.StockBand A j ε)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hj : 2 ≤ j) (τ : State x.H)
    (R : Op x.H) (t h : ℝ) (i : ℕ) :
    highColumn U.labels (afterRow U τ R t h i)
      (mixedList U.labels hj U.E U.d τ (R,t,h) i) := by
  let a := t + physicalS j
  let v := incidentPacket x U.E j (τ.vec i)
  let u := dialFlow x j U.d a v
  let r := R.compLpL 2 (volume : Measure Forty) u
  let y := dialFlow x j U.d h r
  have hAE : ⇑y =ᵐ[volume] afterRow U τ R t h i := by
    filter_upwards [dialFlow_eq_lowWait U hB h r, R.coeFn_compLpL u,
      dialFlow_eq_lowWait U hB a v, incidentPacket_ae (j := j) U.E (τ.vec i)]
      with X hy hr hu hv
    change v X = _ at hv
    change u X = _ at hu
    change r X = _ at hr
    change y X = _ at hy
    rw [hy, hr, hu, hv, map_smul]
    rfl
  refine ⟨(Lp.memLp y).ae_eq hAE, fun z => ?_⟩
  change ⟪z, (readFrame U.labels hj).adjoint y⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [readFrame_apply U.labels hj z, hAE] with X hX hy
  rw [hX, hy]

end QG.Scalar.Measurements.Laboratory
