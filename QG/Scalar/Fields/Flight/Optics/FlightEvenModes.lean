import QG.Scalar.Fields.Flight.Optics.FlightModalDecay
import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularEven

/-! Ninth-power angular decay for the radial jets of both original even coordinates. -/

noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Measurements.Stations QG.Scalar.Laboratory

open private evenMultiplier evenMultiplier_bound rawEven_coefficients
  from QG.Scalar.Measurements.NullFaces.Flux.FaceAngularEven

set_option autoImplicit false

theorem flight_even_modes {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} (P : SeedDiamondRawInputs e z τ b)
    {K : FlatFaceRayPoint → Tensor} {E : FlatFaceRayPoint → ℝ}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n))
    (hE : ∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val))
    (H : Harmonics) :
    ∃ M ≥ (0:ℝ), ∀ j r, r ∈ Icc 0 P.rim → ∀ i : Fin 2, ∀ m : ℕ, m ≤ 7 →
      |iteratedDeriv m (fun s => seedTraceRawEven P K E H j s i) r| ≤
        M / ((j.degree:ℝ)+1)^9 := by
  obtain ⟨f,g,hf,hg,hEq⟩ := rawEven_coefficients P hK hE
  obtain ⟨A,hA,hGa⟩ := flight_modal_decay P.rim_pos H hg
  obtain ⟨B,hB,hFa⟩ := flight_modal_decay P.rim_pos H hf
  refine ⟨1 / Real.sqrt c.gamma * A + B, by positivity, ?_⟩
  intro j r hr i m hm
  let C := evenMultiplier c j
  let U := faceAngularCoefficient H g j
  let V := faceAngularCoefficient H f j
  have hU : ContDiffAt ℝ m U r := (hGa j r hr).1.of_le (by exact_mod_cast hm)
  have hV : ContDiffAt ℝ m V r := (hFa j r hr).1.of_le (by exact_mod_cast hm)
  have hOriginal (i : Fin 2) :
      ContDiffAt ℝ m (fun s => seedTraceRawEven P K E H j s i) r :=
    contDiffAt_pi.mp (P.traceRawEven_smoothAt hK hE H j hr m) i
  have hTransfer {u w : ℝ → ℝ} (hEqOn : EqOn u w (Icc 0 P.rim))
      (hu : ContDiffAt ℝ m u r) (hw : ContDiffAt ℝ m w r) :
      iteratedDeriv m u r = iteratedDeriv m w r := by
    have hUnique := uniqueDiffOn_Icc P.rim_pos
    rw [← iteratedDerivWithin_eq_iteratedDeriv hUnique hu hr,
      ← iteratedDerivWithin_eq_iteratedDeriv hUnique hw hr]
    exact iteratedDerivWithin_congr hEqOn hr
  fin_cases i
  · change |iteratedDeriv m (fun s => seedTraceRawEven P K E H j s 0) r| ≤ _
    have hFirst : EqOn (fun s => seedTraceRawEven P K E H j s 0)
        (fun s => C * U s) (Icc 0 P.rim) :=
      fun s hs => congrFun (hEq H j s hs) (0 : Fin 2)
    rw [hTransfer hFirst (hOriginal 0) (contDiffAt_const.mul hU),
      iteratedDeriv_const_mul C hU, abs_mul]
    have hMultiplier : |C| ≤ 1 / Real.sqrt c.gamma :=
      by simpa only [C, Real.norm_eq_abs] using evenMultiplier_bound c j
    calc
      _ ≤ (1 / Real.sqrt c.gamma) * (A / ((j.degree:ℝ)+1)^9) :=
        mul_le_mul hMultiplier ((hGa j r hr).2 m hm) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)
  · change |iteratedDeriv m (fun s => seedTraceRawEven P K E H j s 1) r| ≤ _
    have hSecond : EqOn (fun s => seedTraceRawEven P K E H j s 1) V (Icc 0 P.rim) :=
      fun s hs => congrFun (hEq H j s hs) (1 : Fin 2)
    rw [hTransfer hSecond (hOriginal 1) hV]
    exact ((hFa j r hr).2 m hm).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end QG.Scalar.Fields
