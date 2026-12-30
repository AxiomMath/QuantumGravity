import QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

/-! The signed shear and scalar coefficients give the literal raw even read. -/

noncomputable section

open Set Filter MeasureTheory Matrix QG.ScalarModel
open QG.ScalarModel.Null (Completion Param Seed Duo ModeIndex Harmonics QuotientPoint
  radialMap angular polarA readScalar sphereHess)
open QG.Canonical.Null (Diamond tangentBlock rawEven)
open scoped Topology ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedTraceRawEven (P : SeedDiamondRawInputs e z τ b) (K : FlatFaceRayPoint → Tensor)
    (E : FlatFaceRayPoint → ℝ) (H : Harmonics) (j : ModeIndex) (r : ℝ) : Duo :=
  ![polarA c (angular j) * r *
      (r^2 * seedTraceAngularShear P K H j r / (angular j * (angular j-2))),
    r * readScalar H j (fun n => E ((0,r),n))]

theorem SeedDiamondRawInputs.traceRawEven_smoothAt
    (P : SeedDiamondRawInputs e z τ b) {K : FlatFaceRayPoint → Tensor} {E : FlatFaceRayPoint → ℝ}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n))
    (hE : ∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val))
    (H : Harmonics) (j : ModeIndex) {r : ℝ} (hr : r ∈ Icc 0 P.rim) (m : ℕ) :
    ContDiffAt ℝ m (seedTraceRawEven P K E H j) r := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (contDiffAt_const.mul contDiffAt_id).mul
      (((contDiffAt_id.pow 2).mul (P.traceAngularShear_smoothAt hK H j hr m)).div_const _)
  · exact contDiffAt_id.mul (P.traceAngularScalar_smoothAt hE H j hr m)

theorem SeedDiamondRawInputs.traceRawEven_vertex
    (P : SeedDiamondRawInputs e z τ b) {K : FlatFaceRayPoint → Tensor} {E : FlatFaceRayPoint → ℝ}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n))
    (H : Harmonics) (j : ModeIndex) :
    seedTraceRawEven P K E H j 0 = 0 ∧ deriv (fun r => seedTraceRawEven P K E H j r 0) 0 = 0 := by
  refine ⟨by ext i; fin_cases i <;> simp [seedTraceRawEven],?_⟩
  have hShear := (P.traceAngularShear_smoothAt hK H j
    (show (0 : ℝ) ∈ Icc 0 P.rim from ⟨le_rfl,P.rim_pos.le⟩) 1).differentiableAt_one
  let K₁ (r : ℝ) := polarA c (angular j) * (seedTraceAngularShear P K H j r /
    (angular j * (angular j-2)))
  have hK₁ : DifferentiableAt ℝ K₁ 0 := (hShear.div_const _).const_mul _
  have hD := ((hasDerivAt_id' (0 : ℝ)).pow 3).fun_mul hK₁.hasDerivAt
  have hFunction : (fun r => seedTraceRawEven P K E H j r 0) = fun r => r^3 * K₁ r := by
    funext r
    change polarA c (angular j) * r *
      (r^2 * seedTraceAngularShear P K H j r / (angular j * (angular j-2))) = _
    simp only [K₁,div_eq_mul_inv]
    ring
  have hDeriv := hD.deriv
  simp only [Pi.pow_apply] at hDeriv
  rw [hFunction,hDeriv]
  norm_num

/-- On the original positive patch the scaled angular read agrees as a
germ with the literal radial read. In particular the ordinary derivative
agrees at the marked rim. -/
theorem SeedDiamondRawInputs.traceRawEven_agrees
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (v : Source) (K : FlatFaceRayPoint → Tensor) (E : FlatFaceRayPoint → ℝ)
    (hK : ∀ a ∈ (P.realize hχ hz).patch, ∀ n : Space3, ‖n‖ = 1 →
      v.1 (radialMap (P.realize hχ hz).q a n) = a.2^2 • K (a,n))
    (hE : ∀ a ∈ (P.realize hχ hz).patch, ∀ n : Space3, ‖n‖ = 1 →
      E (a,n) = v.2 (radialMap (P.realize hχ hz).q a n))
    (H : Harmonics) (j : ModeIndex) {r : ℝ} (hr : r ∈ Ioc 0 P.rim) :
    seedTraceRawEven P K E H j =ᶠ[𝓝 r] rawEven (P.realize hχ hz) H v j := by
  let D := P.realize hχ hz
  have ha : ((0 : ℝ),r) ∈ D.patch := D.chart.2.1 hr
  have hNear := (D.chart.1.preimage (continuous_const.prodMk continuous_id)).mem_nhds
    (show r ∈ (fun s : ℝ => ((0 : ℝ),s)) ⁻¹' D.patch from ha)
  filter_upwards [hNear] with s hs
  change ((0 : ℝ),s) ∈ D.patch at hs
  have hP : ((0 : ℝ),s) ∈ P.U ×ˢ (P.S ∩ Ioi 0) := hs
  have hS : ((0 : ℝ),s) ∈ P.U ×ˢ P.S := ⟨hP.1,hP.2.1⟩
  have hPos : 0 < s := hP.2.2
  have hI : (∫ n : Angle, dot3 (tangentBlock D v.1 (0,s) n.val)
      (sphereHess (H.atMode j) n.val) ∂solid) = s^4 * seedTraceAngularShear P K H j s := by
    rw [seedTraceAngularShear,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      change dot3 (tangentBlock D v.1 (0,s) n.val) (sphereHess (H.atMode j) n.val) =
        s^4 * dot3 (seedTraceScreenBlock P.q K ((0,s),n.val)) (sphereHess (H.atMode j) n.val)
      have hScale : tangentBlock D v.1 (0,s) n.val =
          s^4 • seedTraceScreenBlock P.q K ((0,s),n.val) :=
        P.traceScreenBlock_scale hχ hz K v hS n.val (hK (0,s) hs n.val hn)
      rw [hScale]
      simp only [dot3,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have hScalar : readScalar H j (fun n => E ((0,s),n)) =
      readScalar H j (fun n => v.2 (radialMap D.q (0,s) n)) := by
    unfold readScalar
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      change E ((0,s),n.val) * H.atMode j n.val =
        v.2 (radialMap D.q (0,s) n.val) * H.atMode j n.val
      rw [hE (0,s) hs n.val (mem_sphere_zero_iff_norm.mp n.property)]
  ext i
  fin_cases i
  · change polarA c (angular j) * s *
      (s^2 * seedTraceAngularShear P K H j s / (angular j * (angular j-2))) =
      polarA c (angular j) * s * ((∫ n : Angle, dot3 (tangentBlock D v.1 (0,s) n.val)
        (sphereHess (H.atMode j) n.val) ∂solid) / (s^2*angular j*(angular j-2)))
    rw [hI, mul_assoc (s^2), show s^4 * seedTraceAngularShear P K H j s =
      s^2 * (s^2 * seedTraceAngularShear P K H j s) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hPos.ne')]
  · change s * readScalar H j (fun n => E ((0,s),n)) =
      s * readScalar H j (fun n => v.2 (radialMap D.q (0,s) n))
    rw [hScalar]

end QG.Scalar.Laboratory
