import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimRead

/-! Regular representatives and action normalization for the original low reads. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex angular polarA movePoints radialMap readScalar Dlow)
open QG.Canonical.Null (Diamond Bondi Strict completeIn polarGauge rawEven evenData φu c₁ lowW)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open private lowRim_read_div from QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimRead

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- The original low cut read expressed in action units. -/
def stationFluxLowRead (D : Diamond e b z) (positive : Bool) (H : Harmonics)
    (v : Source) (j : ModeIndex) : ℝ → ℝ :=
  let y (r : ℝ) := rawEven D H v j r 1
  if ¬positive then y else if j.degree = 0 then Dlow (fun r => r * φu D r) y
  else Dlow (fun r => -lowW D r / c₁ D r) (Dlow (c₁ D) y)

private theorem stationFluxLow_scalar {j : ModeIndex} (hj : j.degree < 2) : j.type = .scalar := by
  by_contra h
  exact (not_le_of_gt hj) (j.high h)

private theorem stationFluxLowRead_div (D : Diamond e b z) {H : Harmonics} {v : Source}
    (positive : Bool) (j : ModeIndex) (r : ℝ) :
    (if ¬positive then (fun s => rawEven D H v j s 1 / Real.sqrt c.hbar) else
      if j.degree = 0 then Dlow (fun s => s * φu D s) (fun s => rawEven D H v j s 1 / Real.sqrt c.hbar)
      else Dlow (fun s => -lowW D s / c₁ D s)
        (Dlow (c₁ D) (fun s => rawEven D H v j s 1 / Real.sqrt c.hbar))) r =
      stationFluxLowRead D positive H v j r / Real.sqrt c.hbar := by
  by_cases hp : ¬(positive : Prop)
  · simp [stationFluxLowRead,hp]
  by_cases hj : j.degree = 0
  · simp [stationFluxLowRead,hp,hj,lowRim_read_div]
  · simp only [stationFluxLowRead,hp,hj,ite_false]
    have he : Dlow (c₁ D) (fun s => rawEven D H v j s 1 / Real.sqrt c.hbar) =
        fun s => Dlow (c₁ D) (fun t => rawEven D H v j t 1) s / Real.sqrt c.hbar :=
      funext (lowRim_read_div _ _ _)
    rw [he,lowRim_read_div]

/-- The action read is the corresponding even profile on the physical
radius, with the original Planck normalization. -/
theorem stationFluxLowRead_eq_evenData (D : Diamond e b z)
    {positive : Bool} {H : Harmonics} {v : Source} {F : QG.ScalarModel.Null.Profile}
    (hF : evenData D H positive v F) {j : ModeIndex} (hj : j.degree < 2)
    {r : ℝ} (hr : r ∈ Ioc 0 D.rim) :
    stationFluxLowRead D positive H v j r = Real.sqrt c.hbar * F j (D.affine r) := by
  have h := hF j (by rw [stationFluxLow_scalar hj]; decide)
  rw [ite_eq_right (not_le_of_gt hj)] at h
  have hRead := h r hr
  rw [stationFluxLowRead_div D positive j r] at hRead
  exact ((eq_div_iff (Real.sqrt_pos.mpr c.quantum).ne').mp hRead).symm.trans (mul_comm _ _)

private theorem stationFluxLow_raw_rep (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
      ∃ Y : ℝ → Duo, Y 0 = 0 ∧ (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) ∧
        ∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D H v j := by
  intro D J R A hR hA ξ v hGauge H j hj
  obtain ⟨E,hE,hMatch⟩ := P.traceScalarExtension hχ hz hR hA hGauge
  let Y (r : ℝ) : Duo := ![0, r * readScalar H j (fun n => E ((0,r),n))]
  have hPol : polarA c (angular j) = 0 := by
    rcases (show j.degree = 0 ∨ j.degree = 1 by omega) with h | h <;> norm_num [polarA,angular,h]
  refine ⟨Y,?_,?_,?_⟩
  · ext i
    fin_cases i <;> simp [Y]
  · intro r hr m
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_id.mul (P.traceAngularScalar_smoothAt hE H j hr m)
  · intro r hr
    have hNear := (D.chart.1.preimage (continuous_const.prodMk continuous_id)).mem_nhds
      (show r ∈ (fun s : ℝ => ((0 : ℝ),s)) ⁻¹' D.patch from D.chart.2.1 hr)
    filter_upwards [hNear] with s hs
    have hScalar : readScalar H j (fun n => E ((0,s),n)) =
        readScalar H j (fun n => v.2 (radialMap D.q (0,s) n)) := by
      unfold readScalar
      exact integral_congr_ae (ae_of_all _ fun n =>
        congrArg (· * H.atMode j n.val) (hMatch (0,s) hs n.val (mem_sphere_zero_iff_norm.mp n.property)))
    ext i
    fin_cases i
    · simp [Y,rawEven,hPol]
    · simp [Y,rawEven,hScalar]

private theorem stationFluxLow_rim_zero (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
      ∀ {Y : ℝ → Duo}, (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        (∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D H v j) →
        stationFluxLowRead D true H v j D.rim = 0 := by
  intro D hStrict J R A hJ hR hA ξ v hGauge hBondi H j hj Y hY hEq
  have h0 := P.signedGreen_lowRimRead hχ hz hStrict hJ hR hA hGauge hBondi H j hj hY hEq
  have hDiv := stationFluxLowRead_div D (H := H) (v := v) true j D.rim
  have hZero : stationFluxLowRead D true H v j D.rim / Real.sqrt c.hbar = 0 := by
    rw [← hDiv]
    by_cases hm : j.degree = 0 <;> simpa [hm] using h0
  exact (div_eq_zero_iff.mp hZero).resolve_right (Real.sqrt_pos.mpr c.quantum).ne'

end QG.Scalar.Laboratory
