import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularCut

/-! The angular sum of the Wronskian on the two original signed Green cuts. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Bondi polarGauge tangentBlock)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stationFlux_angle_continuousOn stationFlux_radial_continuousOn stationFlux_line_hasDerivAt
  stationFluxAngle_scalar_hasDerivAt stationFluxAngle_tensor_hasDerivAt
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularRadial
open private stationFluxScalar stationFluxShear stationFluxScaledScalar stationFluxScaledShear
  stationFluxMode_eq_angularRead stationFluxRadii stationFluxRadii_open
  stationFluxCut_regular stationFluxCut_scaled_regular
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularCut
open private FocusingTensorFiber.of_hasDerivAt from QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialVariation
open private matrixEntryCLM from QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation

set_option autoImplicit false
set_option maxHeartbeats 1500000

local instance stationFluxAngularSolidFinite : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance stationFluxAngularCompact : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}

private theorem stationFluxMode_hasDerivAt
    (D : QG.Canonical.Null.Diamond e b z) (v : Source) {r : ℝ} (hr : r ∈ stationFluxRadii D)
    (hs : ∀ t ∈ stationFluxRadii D, ∀ n : Angle, ContDiffAt ℝ 2 (stationFluxScaledScalar D v) (t,n.val))
    (hT : ∀ t ∈ stationFluxRadii D, ∀ n : Angle, ContDiffAt ℝ 2 (stationFluxScaledShear D v) (t,n.val))
    (j : ModeIndex) :
    HasDerivAt (stationFluxMode D v j)
      (stationFluxAngularRead (fun n => deriv (fun t => stationFluxScaledScalar D v (t,n)) r)
        (fun n => deriv (fun t => stationFluxScaledShear D v (t,n)) r) j) r := by
  rw [show stationFluxMode D v j = _ from funext (stationFluxMode_eq_angularRead D v j)]
  by_cases hj : j.type = .scalar
  · simpa only [stationFluxAngularRead, hj, ite_true] using
      stationFluxAngle_scalar_hasDerivAt (stationFluxRadii_open D) hr hs modes j
  · simpa only [stationFluxAngularRead, hj, ite_false] using
      stationFluxAngle_tensor_hasDerivAt (stationFluxRadii_open D) hr hT modes hj

private theorem stationFlux_cut_pair_integrable
    {s u : Space3 → ℝ} {T U : Space3 → Mat3}
    (hs : Continuous (fun n : Angle => s n.val)) (hu : Continuous (fun n : Angle => u n.val))
    (hT : ∀ i j, Continuous (fun n : Angle => T n.val i j))
    (hU : ∀ i j, Continuous (fun n : Angle => U n.val i j)) :
    Integrable (fun n : Angle => s n.val * u n.val + dot3 (T n.val) (U n.val)) solid :=
  ((hs.mul hu).add (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hT i j).mul (hU i j))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem stationFlux_unscale (D : QG.Canonical.Null.Diamond e b z) (u v : Source)
    {r : ℝ} (hr : 0 < r) (n : Angle)
    (hu : ContDiffAt ℝ 2 (stationFluxScalar D u) (r,n.val) ∧
      ContDiffAt ℝ 2 (stationFluxShear D u) (r,n.val))
    (hv : ContDiffAt ℝ 2 (stationFluxScalar D v) (r,n.val) ∧
      ContDiffAt ℝ 2 (stationFluxShear D v) (r,n.val)) :
    let s := stationFluxScalar D u
    let t := stationFluxScalar D v
    let U := stationFluxShear D u
    let V := stationFluxShear D v
    let S := stationFluxScaledScalar D u
    let T := stationFluxScaledScalar D v
    let A := stationFluxScaledShear D u
    let B := stationFluxScaledShear D v
    let dr (f : ℝ × Space3 → ℝ) := deriv (fun a => f (a,n.val)) r
    let dR (f : ℝ × Space3 → Mat3) := deriv (fun a => f (a,n.val)) r
    S (r,n.val) * dr T + dot3 (A (r,n.val)) (dR B) -
      (dr S * T (r,n.val) + dot3 (dR A) (B (r,n.val))) =
      r^2 * (s (r,n.val) * dr t - dr s * t (r,n.val)) +
        (dot3 (U (r,n.val)) (dR V) - dot3 (dR U) (V (r,n.val))) / (2 * c.gamma * r^2) := by
  intro s t U V S T A B dr dR
  let α (a : ℝ) := (c.kappa * a)⁻¹
  have hα : DifferentiableAt ℝ α r :=
    ((differentiableAt_const c.kappa).fun_mul differentiableAt_id).inv (mul_ne_zero (QG.Geometry.kappa_pos c).ne' hr.ne')
  have hs (f : Source) (hf : ContDiffAt ℝ 2 (stationFluxScalar D f) (r,n.val)) :
      dr (stationFluxScaledScalar D f) =
        stationFluxScalar D f (r,n.val) + r * dr (stationFluxScalar D f) := by
    have hd := (stationFlux_line_hasDerivAt (hf.differentiableAt (by norm_num))).differentiableAt
    change deriv (fun a => a * stationFluxScalar D f (a,n.val)) r =
      stationFluxScalar D f (r,n.val) + r * deriv (fun a => stationFluxScalar D f (a,n.val)) r
    rw [show deriv (fun a => a * stationFluxScalar D f (a,n.val)) r = _ from
      ((hasDerivAt_id' r).fun_mul hd.hasDerivAt).deriv, one_mul]
  have hA (f : Source) (hf : ContDiffAt ℝ 2 (stationFluxShear D f) (r,n.val)) :
      dR (stationFluxScaledShear D f) = deriv α r • stationFluxShear D f (r,n.val) +
        α r • dR (stationFluxShear D f) := by
    have hd := (stationFlux_line_hasDerivAt (hf.differentiableAt (by norm_num))).differentiableAt
    change deriv (fun a => α a • stationFluxShear D f (a,n.val)) r =
      deriv α r • stationFluxShear D f (r,n.val) + α r • deriv (fun a => stationFluxShear D f (a,n.val)) r
    exact (deriv_fun_smul hα hd).trans (add_comm _ _)
  have hScale : α r * α r = (2 * c.gamma * r^2)⁻¹ := by
    dsimp [α]
    rw [← mul_inv, ← pow_two, mul_pow, QG.Geometry.kappa_sq]
  rw [show dr T = _ from hs v hv.1, show dr S = _ from hs u hu.1,
    show dR A = _ from hA u hu.2, show dR B = _ from hA v hv.2]
  change (r * _) * (_ + r * _) + dot3 (α r • _) (_ + _) -
    ((_ + r * _) * (r * _) + dot3 (_ + _) (α r • _)) = _
  rw [QG.Geometry.dot3_add_right, QG.Geometry.dot3_add_left]
  simp only [QG.Scalar.Barriers.dot3_scale, hScale, div_eq_inv_mul]
  ring

/-- The solid-angle symplectic integrand is the sum of the scalar, polar
and odd modal Wronskians on the actual Bondi moves of both signed Green pairs.
The derivatives are taken in the original radius, including at the rim. -/
theorem SeedDiamondRawInputs.signedGreen_stationFluxMode_hasSum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 →
        ∀ r ∈ Ioc 0 D.rim,
          let ψu (s : ℝ) (n : Space3) := u.2 (radialMap D.q (0,s) n)
          let ψv (s : ℝ) (n : Space3) := v.2 (radialMap D.q (0,s) n)
          let Tu (s : ℝ) := tangentBlock D u.1 (0,s)
          let Tv (s : ℝ) := tangentBlock D v.1 (0,s)
          HasSum (fun j : ModeIndex =>
            stationFluxMode D u j r * deriv (stationFluxMode D v j) r -
              deriv (stationFluxMode D u j) r * stationFluxMode D v j r)
            (∫ n : Angle,
              r^2 * (ψu r n.val * deriv (fun s => ψv s n.val) r -
                deriv (fun s => ψu s n.val) r * ψv r n.val) +
              (dot3 (Tu r n.val) (deriv (fun s => Tv s n.val) r) -
                dot3 (deriv (fun s => Tu s n.val) r) (Tv r n.val)) / (2 * c.gamma * r^2) ∂solid) := by
  intro D Ju Ru Au Jv Rv Av hRu hAu hRv hAv ξ η u v hGaugeU hGaugeV hBondiU hBondiV r hr ψu ψv Tu Tv
  let I := stationFluxRadii D
  have hI := stationFluxRadii_open D
  have hrI : r ∈ I := D.chart.2.1 hr
  have hu := stationFluxCut_regular P hχ hz hRu hAu hGaugeU hBondiU
  have hv := stationFluxCut_regular P hχ hz hRv hAv hGaugeV hBondiV
  have hScaled (w : Source) (hw : ∀ a ∈ I, ∀ n : Angle,
      ContDiffAt ℝ 2 (stationFluxScalar D w) (a,n.val) ∧
      ContDiffAt ℝ 2 (stationFluxShear D w) (a,n.val) ∧
      FocusingTensorFiber n (stationFluxShear D w (a,n.val))) :
      let s := stationFluxScaledScalar D w
      let T := stationFluxScaledShear D w
      let ds (n : Space3) := deriv (fun a => s (a,n)) r
      let dT (n : Space3) := deriv (fun a => T (a,n)) r
      (Continuous (fun n : Angle => s (r,n.val))) ∧
        (Continuous (fun n : Angle => ds n.val)) ∧
        (∀ i j, Continuous (fun n : Angle => T (r,n.val) i j)) ∧
        (∀ i j, Continuous (fun n : Angle => dT n.val i j)) ∧
        (∀ n : Angle, FocusingTensorFiber n (T (r,n.val))) ∧
        (∀ n : Angle, FocusingTensorFiber n (dT n.val)) ∧
        ∀ j : ModeIndex,
          deriv (stationFluxMode D w j) r = stationFluxAngularRead ds dT j := by
    intro s T ds dT
    have hs (t : ℝ) (ht : t ∈ I) (n : Angle) : ContDiffAt ℝ 2 s (t,n.val) :=
      (stationFluxCut_scaled_regular D w ht n (hw t ht n)).1
    have hT (t : ℝ) (ht : t ∈ I) (n : Angle) : ContDiffAt ℝ 2 T (t,n.val) :=
      (stationFluxCut_scaled_regular D w ht n (hw t ht n)).2.1
    have hTf (t : ℝ) (ht : t ∈ I) (n : Angle) : FocusingTensorFiber n (T (t,n.val)) :=
      (stationFluxCut_scaled_regular D w ht n (hw t ht n)).2.2
    have hCont {E : Type} [TopologicalSpace E] {F : Angle × ℝ → E}
        (hF : ContinuousOn F (univ ×ˢ I)) : Continuous (fun n : Angle => F (n,r)) :=
      hF.comp_continuous (continuous_id.prodMk continuous_const) fun n => ⟨mem_univ n,hrI⟩
    refine ⟨hCont (stationFlux_angle_continuousOn fun t ht n => (hs t ht n).continuousAt),
      hCont (stationFlux_radial_continuousOn hs),
      fun i j => (matrixEntryCLM i j).continuous.comp
        (hCont (stationFlux_angle_continuousOn fun t ht n => (hT t ht n).continuousAt)),
      fun i j => (matrixEntryCLM i j).continuous.comp (hCont (stationFlux_radial_continuousOn hT)),
      hTf r hrI, ?_, fun j => (stationFluxMode_hasDerivAt D w hrI hs hT j).deriv⟩
    intro n
    have hd := (stationFlux_line_hasDerivAt ((hT r hrI n).differentiableAt (by norm_num))).differentiableAt
    exact FocusingTensorFiber.of_hasDerivAt n hd.hasDerivAt
      (Filter.mem_of_superset (hI.mem_nhds hrI) fun t ht => hTf t ht n)
  obtain ⟨hsu,hdsu,hTu,hdTu,hFu,hdFu,hDu⟩ := hScaled u hu
  obtain ⟨hsv,hdsv,hTv,hdTv,hFv,hdFv,hDv⟩ := hScaled v hv
  let A (n : Space3) := stationFluxScaledShear D u (r,n)
  let B (n : Space3) := stationFluxScaledShear D v (r,n)
  let dA (n : Space3) := deriv (fun a => stationFluxScaledShear D u (a,n)) r
  let dB (n : Space3) := deriv (fun a => stationFluxScaledShear D v (a,n)) r
  let S (n : Space3) := stationFluxScaledScalar D u (r,n)
  let T (n : Space3) := stationFluxScaledScalar D v (r,n)
  let dS (n : Space3) := deriv (fun a => stationFluxScaledScalar D u (a,n)) r
  let dT (n : Space3) := deriv (fun a => stationFluxScaledScalar D v (a,n)) r
  have hFirst := stationFluxAngularRead_hasSum S dT A dB hsu hdsv hTu hdTv hFu hdFv
  have hSecond := stationFluxAngularRead_hasSum dS T dA B hdsu hsv hdTu hTv hdFu hFv
  have hSum := hFirst.sub hSecond
  rw [← integral_sub (stationFlux_cut_pair_integrable (s := S) (u := dT) (T := A) (U := dB)
    hsu hdsv hTu hdTv) (stationFlux_cut_pair_integrable (s := dS) (u := T) (T := dA) (U := B)
    hdsu hsv hdTu hTv)] at hSum
  convert hSum using 1
  · funext j
    rw [hDu,hDv,stationFluxMode_eq_angularRead D u,stationFluxMode_eq_angularRead D v]
  · apply integral_congr_ae
    exact ae_of_all _ fun n =>
      (stationFlux_unscale D u v hr.1 n ⟨(hu r hrI n).1,(hu r hrI n).2.1⟩
        ⟨(hv r hrI n).1,(hv r hrI n).2.1⟩).symm

end QG.Scalar.Laboratory
