import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixedRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

/-! The higher even angular equation projected onto the trace-free harmonic Hessian. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private flatFaceSolid_hasFDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimSolidDerivative
open private seedMasterRead_jet seedMasterRead_ray_hasDerivAt seedMasterRead_radial_ray_germ
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRead
open private flatFaceSpherePartial_smoothOn flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private seedTrace_hessian_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Lapse harmonic read on the quotient chart. -/
def seedMasterReadLapse (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (p : QuotientPoint) : ℝ :=
  readScalar H j (fun n => seedRicciLapse D v (p,n))

/-- Normalized even shear coefficient on the quotient chart. -/
def seedMasterReadShear (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (p : QuotientPoint) : ℝ :=
  (∫ n : Angle, dot3 (seedSphereBlock D v (p,n.val)) (sphereHess (H.atMode j) n.val) ∂solid) /
    (angular j * (angular j - 2))

theorem seedMasterReadLapse_zero (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (r : ℝ) :
    seedMasterReadLapse D H j v (0,r) = seedProjectedLapse D H j v r := rfl

private theorem seedMasterEven_angular_ge {j : ModeIndex} (hj : 2 ≤ j.degree) :
    6 ≤ angular j := by
  have h : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  dsimp [angular]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (j.degree : ℝ) + 3 by positivity)]

private theorem seedMasterEven_shear_integral (D : Diamond e b z)
    (H : Harmonics) (j : ModeIndex) (v : Metric4) (p : QuotientPoint) :
    (∫ n : Angle, dot3 (seedSphereBlock D v (p,n.val)) (sphereHess (H.atMode j) n.val) ∂solid) =
      (angular j * (angular j - 2)) * seedMasterReadShear D H j v p := by
  unfold seedMasterReadShear
  by_cases hj : 2 ≤ j.degree
  · have ha := seedMasterEven_angular_ge hj
    have hN : angular j * (angular j - 2) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hN]
  · simp [seedSphere_low_hess H j (Nat.lt_of_not_ge hj), dot3]

theorem seedMasterReadShear_zero (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Source) {r : ℝ} (hr : 0 < r) (hj : 2 ≤ j.degree) :
    seedMasterReadShear D H j v.1 (0,r) = seedProjectedShear D H j v r := by
  have ha := seedMasterEven_angular_ge hj
  have hN : angular j * (angular j - 2) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  apply (div_eq_iff hN).mpr
  rw [seedSphere_block_read D H j v hr.ne', ← (seedSphere_shape_coefficients D H j v r).1, mul_comm]

private theorem seedMasterEven_angular_integral {F : QuotientPoint × Space3 → ℝ}
    {p : QuotientPoint} (hF : ∀ n : Angle, ContDiffAt ℝ 1 F (p,n.val)) :
    angularSliceDeriv (fun q => ∫ n : Angle, F (q,n.val) ∂solid) p =
      ∫ n : Angle, seedMasterRead_jet F (1,0) (p,n.val) ∂solid := by
  let J := ContinuousLinearMap.inl ℝ QuotientPoint Space3
  let L (n : Angle) := (fderiv ℝ F (p,n.val)).comp J
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have hC : Continuous L := continuous_iff_continuousAt.mpr fun n => by
    have hAt : ContinuousAt (fun q => (fderiv ℝ F q).comp J) (p,n.val) :=
      (((hF n).fderiv_right (m := 0) (by simp)).clm_comp contDiffAt_const).continuousAt
    exact hAt.comp (f := fun w : Angle => (p,w.val))
      (continuous_const.prodMk continuous_subtype_val).continuousAt
  have hI : Integrable L solid :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := ((flatFaceSolid_hasFDerivAt hF).comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  change angularSliceDeriv (fun q => ∫ n : Angle, F (q,n.val) ∂solid) p =
    (∫ n : Angle, L n ∂solid) (1,0) at h
  rw [h, ContinuousLinearMap.integral_apply hI]
  rfl

private theorem seedMasterEven_radial_read {F G : QuotientPoint × Space3 → ℝ}
    {f : QuotientPoint → ℝ} {p : QuotientPoint} {U : Set QuotientPoint}
    (hU : U ∈ 𝓝 p) (N : ℝ) (hG : ∀ n : Angle, ContDiffAt ℝ 1 G (p,n.val))
    (hRay : ∀ q ∈ U, ∀ n : Angle, F (q,n.val) = G (q,n.val))
    (hRead : ∀ q ∈ U, f q = (∫ n : Angle, G (q,n.val) ∂solid) / N) :
    (∫ n : Angle, radialSliceDeriv (fun q => F (q,n.val)) p ∂solid) / N =
      radialSliceDeriv f p := by
  have hNear : ∀ᶠ s in 𝓝 p.2, (p.1,s) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hU
  have hEq : (fun s => f (p.1,s)) =ᶠ[𝓝 p.2]
      fun s => (∫ n : Angle, G ((p.1,s),n.val) ∂solid) / N :=
    hNear.mono fun s hs => hRead (p.1,s) hs
  change _ = deriv (fun s => f (p.1,s)) p.2
  rw [hEq.deriv_eq, deriv_div_const, (flatRicciCut_integral_hasDerivAt hG).deriv]
  apply congrArg (· / N)
  exact integral_congr_ae (.of_forall fun n =>
    seedMasterRead_radial_ray_germ hU (hG n) fun q hq => hRay q hq n)

/-- Differentiate a normalized spherical coefficient twice on the areal chart.
The two integrable source terms depend on the parity of the test tensor. -/
private theorem seedMaster_integrate_wave (D : Diamond e b z) {p : QuotientPoint}
    (hp : p ∈ D.patch) (hV : ContDiffAt ℝ 1 D.V p)
    {Y : QuotientPoint × Space3 → ℝ} {X : QuotientPoint → ℝ} {N L M : ℝ}
    (hN : N ≠ 0) (hX : ∀ q, X q = (∫ n : Angle, Y (q,n.val) ∂solid) / N)
    (hY : ∀ q ∈ D.patch, ∀ n : Angle, ContDiffAt ℝ 2 Y (q,n.val))
    {G W : Angle → ℝ} (hGradInt : Integrable G solid) (hm'Int : Integrable W solid)
    (hGradRead : (∫ n, G n ∂solid) = L * N) (hShiftRead : (∫ n, W n ∂solid) = M * N)
    (hEquation : ∀ n : Angle,
      2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * Y (q,n.val))) p =
        radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv (fun s => Y (s,n.val)) q) p +
        D.k p * G n - W n) :
    2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * X q)) p =
      radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv X q) p + D.k p * L - M := by
  have hPatch := D.chart.1.mem_nhds hp
  let F (s : QuotientPoint × Space3) := s.1.2 * Y s
  let T := seedMasterRead_jet F (1,0)
  let B (s : QuotientPoint × Space3) := (s.1.2 * D.V s.1) * flatRicciCutDerivative Y s
  have hRadius {s : QuotientPoint × Space3} {k : ℕ} :
      ContDiffAt ℝ k (fun s : QuotientPoint × Space3 => s.1.2) s :=
    contDiffAt_snd.comp s contDiffAt_fst
  have hF (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) :
      ContDiffAt ℝ 2 F (q,n.val) := hRadius.mul (hY q hq n)
  have hT (n : Angle) : ContDiffAt ℝ 1 T (p,n.val) :=
    ((hF p hp n).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hB (n : Angle) : ContDiffAt ℝ 1 B (p,n.val) :=
    (hRadius.mul (hV.comp _ contDiffAt_fst)).mul
      (((hY p hp n).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  let time (n : Angle) := radialSliceDeriv (angularSliceDeriv (fun q => F (q,n.val))) p
  let flux (n : Angle) :=
    radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv (fun s => Y (s,n.val)) q) p
  have hTray (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) :
      angularSliceDeriv (fun s => F (s,n.val)) q = T (q,n.val) :=
    (seedMasterRead_ray_hasDerivAt ((hF q hq n).differentiableAt two_ne_zero)
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hBray (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) :
      q.2 * D.V q * radialSliceDeriv (fun s => Y (s,n.val)) q = B (q,n.val) :=
    congrArg (q.2 * D.V q * ·)
      (seedMasterRead_ray_hasDerivAt ((hY q hq n).differentiableAt two_ne_zero)
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv
  have hTimeRead : (∫ n : Angle, time n ∂solid) / N =
      radialSliceDeriv (angularSliceDeriv (fun q => q.2 * X q)) p := by
    refine seedMasterEven_radial_read
      (F := fun s => angularSliceDeriv (fun q => F (q,s.2)) s.1)
      hPatch N hT hTray fun q hq => ?_
    have he : (fun q => q.2 * X q) = fun q => (∫ n : Angle, F (q,n.val) ∂solid) / N := by
      funext q
      rw [hX q]
      change q.2 * ((∫ n : Angle, Y (q,n.val) ∂solid) / N) =
        (∫ n : Angle, q.2 * Y (q,n.val) ∂solid) / N
      rw [integral_const_mul, mul_div_assoc]
    rw [he]
    change deriv (fun s => (∫ n : Angle, F ((s,q.2),n.val) ∂solid) / N) q.1 = _
    rw [deriv_div_const]
    exact congrArg (· / N) (seedMasterEven_angular_integral (fun n => (hF q hq n).of_le (by decide)))
  have hFluxRead : (∫ n : Angle, flux n ∂solid) / N =
      radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv X q) p := by
    refine seedMasterEven_radial_read (F := fun s =>
      s.1.2 * D.V s.1 * radialSliceDeriv (fun q => Y (q,s.2)) s.1)
      hPatch N hB hBray fun q hq => ?_
    rw [show X = _ from funext hX]
    change q.2 * D.V q * deriv (fun s => (∫ n : Angle, Y ((q.1,s),n.val) ∂solid) / N) q.2 =
      (∫ n : Angle, (q.2 * D.V q) * flatRicciCutDerivative Y (q,n.val) ∂solid) / N
    rw [deriv_div_const, (flatRicciCut_integral_hasDerivAt (fun n => (hY q hq n).of_le (by decide))).deriv,
      integral_const_mul, mul_div_assoc]
  have hLine (n : Space3) {k : ℕ} : ContDiffAt ℝ k (fun w : Space3 => (p,w)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hFluxInt : Integrable flux solid := by
    refine (flatFace_integrableSphere_of_continuousAt (f := fun n =>
      flatRicciCutDerivative B (p,n)) fun n => ?_).congr ?_
    · exact (((hB n).fderiv_right (m := 0) (by simp)).clm_apply
        (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).continuousAt.comp
        (hLine n.val (k := 0)).continuousAt
    · exact .of_forall fun n =>
        (seedMasterRead_radial_ray_germ (F := fun s =>
          s.1.2 * D.V s.1 * radialSliceDeriv (fun q => Y (q,s.2)) s.1)
          hPatch (hB n) (fun q hq => hBray q hq n)).symm
  have hIntegral : (∫ n : Angle, time n ∂solid) * (2 * p.2) =
      (∫ n : Angle, flux n ∂solid) +
        D.k p * (∫ n : Angle, G n ∂solid) -
        (∫ n : Angle, W n ∂solid) := by
    rw [mul_comm, ← integral_const_mul]
    calc
      _ = ∫ n : Angle, (flux + fun w : Angle => D.k p * G w) n -
          W n ∂solid :=
        integral_congr_ae (.of_forall hEquation)
      _ = (∫ n : Angle, flux n + D.k p * G n ∂solid) -
          (∫ n : Angle, W n ∂solid) :=
        integral_sub (hFluxInt.add (hGradInt.const_mul _)) hm'Int
      _ = _ := by
        rw [integral_add hFluxInt (hGradInt.const_mul _), integral_const_mul]
  rw [(div_eq_iff hN).mp hTimeRead, (div_eq_iff hN).mp hFluxRead, hGradRead, hShiftRead]
    at hIntegral
  apply mul_right_cancel₀ hN
  linear_combination hIntegral

private def seedMasterEven_symmHess (H : Harmonics) (j : ModeIndex) (v : Vector3)
    (n : Space3) : ℝ :=
  dot3 (Matrix.of fun i k => flatFaceSpherePartial (v k) i n + flatFaceSpherePartial (v i) k n)
    (sphereHess (H.atMode j) n)

private theorem seedMasterEven_adjoint (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {v : Vector3} (hv : ∀ n : Angle, ∀ i : Axis, ContDiffAt ℝ 1 (v i) n.val) :
    Integrable (fun n : Angle => seedMasterEven_symmHess H j v n.val) solid ∧
      (∫ n : Angle, seedMasterEven_symmHess H j v n.val ∂solid) =
        (angular j - 2) * ∫ n : Angle, ∑ i : Axis, v i n.val * sphereGradient (H.atMode j) n.val i ∂solid := by
  let U := ⋂ i : Axis, {n : Space3 | ContDiffAt ℝ 1 (v i) n}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_iff_mem_nhds.mpr fun n hn => (show ContDiffAt ℝ 1 (v i) n from hn).eventually (by simp)
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => mem_iInter.mpr (hv ⟨n,hn⟩)
  have hVec (i : Axis) : ContDiffOn ℝ 1 (v i) U := fun _ hn =>
    (show ContDiffAt ℝ 1 (v i) _ from mem_iInter.mp hn i).contDiffWithinAt
  refine ⟨flatFace_integrableSphere_of_continuousAt fun n => ?_, ?_⟩
  · have hNe : n.val ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
    have hPart (i k : Axis) : ContDiffAt ℝ 0 (flatFaceSpherePartial (v k) i) n.val :=
      (flatFaceSpherePartial_smoothOn hU (m := 0) (hVec k) i).contDiffAt
        (hU.mem_nhds (hSphere n.property))
    unfold seedMasterEven_symmHess dot3
    simp only [Matrix.of_apply]
    exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
      ((hPart i k).add (hPart k i)).mul (seedTrace_hessian_smoothAt H j 0 hNe i k)).continuousAt
  · simpa only [seedMasterEven_symmHess, mul_comm (sphereGradient (H.atMode j) _ _)] using
      flatFaceSphereHess_symmGradient_adjoint hU hSphere H j hj hVec

/-- Project the pointwise angular equation on the original signed Green pair
against the trace-free Hessian of a higher even harmonic. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterEven
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex),
        2 ≤ j.degree →
        (∀ {n : Space3}, ‖n‖ = 1 →
          let T := sphereHess (H.atMode j) n
          let y (q : QuotientPoint) := dot3 (seedSphereBlock D v.1 (q,n)) T
          let grad (i : Axis) := flatFaceSpherePartial (fun w => seedRicciLapse D v.1 (p,w)) i
          let m' (i : Axis) (w : Space3) := flatRicciCutDerivative (seedSphereShift D v.1 i) (p,w)
          2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * y q)) p =
            radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv y q) p +
            D.k p * dot3 (Matrix.of fun i k =>
              flatFaceSpherePartial (grad k) i n + flatFaceSpherePartial (grad i) k n) T -
            dot3 (Matrix.of fun i k =>
              flatFaceSpherePartial (m' k) i n + flatFaceSpherePartial (m' i) k n) T) →
        let X := seedMasterReadShear D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let U := seedMasterReadShift D H j v.1
        2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * X q)) p =
          radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv X q) p +
          D.k p * ℓ p - radialSliceDeriv (fun q => q.2^2 * U q) p := by
  intro D J R A hR hA ξ v hGauge _hBondi p hp H j hj hEquation X ℓ U
  let a := angular j
  let N := a * (a - 2)
  have ha := seedMasterEven_angular_ge hj
  have ha0 : a ≠ 0 := by dsimp [a]; linarith
  have hN : N ≠ 0 := mul_ne_zero ha0 (by dsimp [a]; linarith)
  have hPatch := D.chart.1.mem_nhds hp
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hReg (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) (k : ℕ) :=
    (P.seedSphere_signed_regular hχ hz hR hA hGauge q hq n.val (hUnit n) k).1
  have hFields (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) (k : ℕ) :=
    seedSphere_fields_contDiffAt D v.1 (p := (q,n.val)) hq (hReg q hq n k)
      (P.seedSphere_V_contDiffAt hχ hz q hq k)
  let Y (s : QuotientPoint × Space3) :=
    dot3 (seedSphereBlock D v.1 s) (sphereHess (H.atMode j) s.2)
  have hY (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) (k : ℕ) :
      ContDiffAt ℝ k Y (q,n.val) := by
    have hNe : n.val ≠ 0 := norm_ne_zero_iff.mp ((hUnit n).trans_ne one_ne_zero)
    unfold Y dot3
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ =>
      (seedSphere_block_contDiffAt D v.1 (p := (q,n.val)) hq (hReg q hq n k) i l).mul
        ((seedTrace_hessian_smoothAt H j k hNe i l).comp (q,n.val) contDiffAt_snd)
  let lapse (n : Space3) := seedRicciLapse D v.1 (p,n)
  let grad := flatFaceSpherePartial lapse
  let m' (i : Axis) (n : Space3) := flatRicciCutDerivative (seedSphereShift D v.1 i) (p,n)
  have hLine (n : Space3) {k : ℕ} : ContDiffAt ℝ k (fun w : Space3 => (p,w)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  let Vℓ := {n : Space3 | ContDiffAt ℝ 2 lapse n}
  have hOpenℓ : IsOpen Vℓ := isOpen_iff_mem_nhds.mpr fun _ hs =>
    (show ContDiffAt ℝ 2 lapse _ from hs).eventually (by simp)
  have hSphereℓ : sphere (0 : Space3) 1 ⊆ Vℓ := fun n hn =>
    ((hFields p hp ⟨n,hn⟩ 2).1.comp n (hLine n))
  have hL : ContDiffOn ℝ 2 lapse Vℓ := fun _ hn =>
    (show ContDiffAt ℝ 2 lapse _ from hn).contDiffWithinAt
  have hGrad (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (grad i) n.val :=
    (flatFaceSpherePartial_smoothOn hOpenℓ (m := 1) hL i).contDiffAt
      (hOpenℓ.mem_nhds (hSphereℓ n.property))
  have hm' (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (m' i) n.val :=
    ((((hFields p hp n 2).2.2 i).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp n.val (hLine n.val)
  obtain ⟨hGradInt,hGradAdj⟩ := seedMasterEven_adjoint H j hj hGrad
  obtain ⟨hm'Int,hm'Adj⟩ := seedMasterEven_adjoint H j hj hm'
  have hGradRead : (∫ n : Angle, seedMasterEven_symmHess H j grad n.val ∂solid) = ℓ p * N := by
    rw [hGradAdj, seedSphere_gradient_read hOpenℓ hSphereℓ H j (hL.of_le (by decide))]
    change (a - 2) * (a * ℓ p) = _
    dsimp [N]
    ring
  have hShift (n : Angle) : ContDiffAt ℝ 1 (seedSphereShiftRead D H j v.1) (p,n.val) :=
    seedSphere_shiftRead_contDiffAt D H j v.1 (p := (p,n.val)) (k := 1) (hUnit n) (by decide) (hFields p hp n 1).2.2
  have hShiftEq : (fun s => (p.1,s).2^2 * U (p.1,s)) =ᶠ[𝓝 p.2]
      fun s => (∫ n : Angle, seedSphereShiftRead D H j v.1 ((p.1,s),n.val) ∂solid) / a := by
    have hNear : ∀ᶠ s in 𝓝 p.2, (p.1,s) ∈ D.patch :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hPatch
    filter_upwards [hNear] with s hs
    have hr : s ≠ 0 := (D.chart.2.2.2 (p.1,s) hs).2.1.ne'
    change s^2 * ((∫ n : Angle, seedSphereShiftRead D H j v.1 ((p.1,s),n.val) ∂solid) /
      (s^2 * a)) = _
    rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
  have hShiftRead : (∫ n : Angle, seedMasterEven_symmHess H j m' n.val ∂solid) =
      radialSliceDeriv (fun q => q.2^2 * U q) p * N := by
    unfold radialSliceDeriv
    rw [hShiftEq.deriv_eq, deriv_div_const, (flatRicciCut_integral_hasDerivAt hShift).deriv, hm'Adj]
    have hEq : (∫ n : Angle, flatRicciCutDerivative (seedSphereShiftRead D H j v.1) (p,n.val) ∂solid) =
        ∫ n : Angle, ∑ i : Axis, m' i n.val * sphereGradient (H.atMode j) n.val i ∂solid :=
      integral_congr_ae (.of_forall fun n => seedSphere_shiftRead_cut D H j v.1 (p := (p,n.val)) (hUnit n)
        (fun i => ((hFields p hp n 1).2.2 i).differentiableAt_one))
    rw [hEq]
    change (a - 2) * _ = (_ / a) * (a * (a - 2))
    rw [← mul_assoc, div_mul_cancel₀ _ ha0, mul_comm]
  exact seedMaster_integrate_wave D hp (P.seedSphere_V_contDiffAt hχ hz p hp 1)
    (Y := Y) (X := X) hN (fun _ => rfl) (fun q hq n => hY q hq n 2)
    hGradInt hm'Int hGradRead hShiftRead (fun n => hEquation (hUnit n))

end QG.Scalar.Laboratory
