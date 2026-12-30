import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddMix

/-! The original odd invariant on a compact source computed from the actual Bondi shift. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular oddHarmonic
  polarFrame movePoints radialMap)
open QG.Canonical.Null (polarGauge Bondi Diamond oddK oddProfile tangentMix tangentBlock)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private oddEnergy_projection oddEnergy_integrand oddEnergy_tensorWeight_smooth
  from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private oddEnergy_mixedPartials from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergyCurl
open private seedFluxOdd_mix seedFluxOdd_angle SeedDiamondRawInputs.signedGreen_oddMix_move
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddMix
open private seedSphere_oddShiftRead_contDiffAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddRead

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The radial-null row vanishes after the move. Its old quotient
derivative cancels the angular displacement in the clock row. -/
theorem SeedDiamondRawInputs.signedGreen_oddProfile_shift
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let m := (A-R).1
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.type = .odd → ∀ r ∈ Ioc 0 D.rim,
        oddProfile D H m j r =
          -(r^3 * Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar)) *
            deriv (seedProjectedOddShift D H j v.1) r / D.k (0,r) := by
  intro D J R A hR hA ξ m v hGauge hBondi H j hj r hr
  let a : QuotientPoint := (0,r)
  let X := P.polarLieCoordinate ξ
  let W := seedFluxOdd_angle H j X
  let U (b : QuotientPoint) := seedProjectedOddShear D H j m b / b.2^2
  let S := seedProjectedOddShift D H j v.1
  let k := fun w b => oddK D H m j w b / b.2^2
  have hp : a ∈ D.patch := D.chart.2.1 hr
  have hq : a ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hX := P.polarLieCoordinate_smooth_cut hχ hz hp 2
    (fun n => hGauge.1 a hp n.val (mem_sphere_zero_iff_norm.mp n.property) 2)
  have hW : ContDiffAt ℝ 2 W a :=
    seedTrace_integral_smoothAt (E := oddEnergy_integrand H j (fun q i => (X q).2 i)) 2
      (fun n => ContDiffAt.sum fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (a,n.val) (hX n).snd).mul
          (((seedOddCurl_contDiffAt H j i n.val).of_le (by decide : (2 : ℕ∞ω) ≤ 3)).comp (a,n.val)
            contDiffAt_snd))
  have hU : ContDiffAt ℝ 2 U a := by
    have hT : ContDiffAt ℝ 2 (fun b =>
        ∫ n : Angle, dot3 (tangentBlock D m b n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) a := by
      apply seedTrace_integral_smoothAt (E := fun p => dot3 (tangentBlock D m p.1 p.2)
        (oddHarmonic (H.atMode j) p.2)) 2
      intro n
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ =>
        ((P.oddEnergy_smoothRows hχ hz hR hA (a,n.val) hq 2).2 i l).mul
          ((oddEnergy_tensorWeight_smooth H j n i l).comp (a,n.val) contDiffAt_snd)
    exact (hT.div_const _).div (contDiffAt_snd.pow 2) (pow_ne_zero 2 hr.1.ne')
  have hS : DifferentiableAt ℝ S r := by
    have hAng : angular j ≠ 0 := by
      have hj' : (2 : ℝ) ≤ j.degree := by exact_mod_cast j.high (by simp [hj])
      unfold angular
      have : 0 < (j.degree : ℝ) := by linarith
      positivity
    have hZ (n : Angle) : ContDiffAt ℝ 2 (seedSphereOddShiftRead D H j v.1) (a,n.val) := by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      have hm := (P.seedSphere_signed_regular hχ hz hR hA hGauge a hp n.val hn 2).1
      exact seedSphere_oddShiftRead_contDiffAt D H j v.1
        (seedSphere_fields_contDiffAt D v.1 (p := (a,n.val)) hp hm
          (P.seedSphere_V_contDiffAt hχ hz a hp 2)).2.2
    have hI := (seedTrace_integral_smoothAt 2 hZ).differentiableAt two_ne_zero
    rw [show S = _ from funext (seedProjectedOddShift_eq D H j v.1)]
    exact (hI.comp r ((differentiableAt_const (c := (0:ℝ))).prodMk differentiableAt_id)).div
      ((differentiableAt_id.pow 2).mul_const _) (mul_ne_zero (pow_ne_zero 2 hr.1.ne') hAng)
  have hAt (b : QuotientPoint) (hb : b ∈ D.patch) (w : QuotientPoint)
      (hw : w = (1,0) ∨ w = (0,1)) :
      k w b = seedFluxOdd_mix D H j v.1 b w / (b.2^2*angular j) -
        fderiv ℝ W b w / angular j - fderiv ℝ U b w := by
    have h := SeedDiamondRawInputs.signedGreen_oddMix_move P hχ hz hR hA hGauge H j hj b hb w hw
    change seedFluxOdd_mix D H j v.1 b w = seedFluxOdd_mix D H j m b w +
      b.2^2 * fderiv ℝ W b w at h
    rw [h]
    change (seedFluxOdd_mix D H j m b w / angular j - b.2^2 * fderiv ℝ U b w) / b.2^2 = _
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp [(D.chart.2.2.2 _ hb).2.1.ne']
    ring
  obtain ⟨s,hWr,hWu⟩ := oddEnergy_mixedPartials hW
  obtain ⟨t,hUr,hUu⟩ := oddEnergy_mixedPartials hU
  have hkr : HasDerivAt (fun y => k (1,0) (0,y)) (-deriv S r - s/angular j - t) r := by
    apply ((hS.hasDerivAt.neg.fun_sub (hWr.div_const (angular j))).fun_sub hUr).congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 r, ((0 : ℝ),y) ∈ D.patch :=
      (continuous_const.prodMk continuous_id).continuousAt (D.chart.1.mem_nhds hp)
    filter_upwards [hNear] with y hy
    rw [hAt _ hy _ (.inl rfl)]
    simp only [Pi.neg_apply,S,seedProjectedOddShift,seedFluxOdd_mix,neg_div,neg_neg]
  have hku : HasDerivAt (fun y => k (0,1) (y,r)) (-(s/angular j) - t) 0 := by
    apply ((hWu.div_const (angular j)).neg.fun_sub hUu).congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 (0 : ℝ), (y,r) ∈ D.patch :=
      (continuous_id.prodMk continuous_const).continuousAt (D.chart.1.mem_nhds hp)
    filter_upwards [hNear] with y hy
    have hZero : seedFluxOdd_mix D H j v.1 (y,r) (0,1) = 0 := by
      unfold seedFluxOdd_mix
      apply integral_eq_zero_of_ae
      exact .of_forall fun n => Finset.sum_eq_zero fun i _ => by
        rw [(hBondi _ hy _ (mem_sphere_zero_iff_norm.mp n.property)).2.1 i,zero_mul]
    rw [hAt _ hy _ (.inr rfl),hZero,zero_div,zero_sub,Pi.neg_apply]
  dsimp only [k] at hkr hku
  dsimp only [oddProfile]
  rw [hkr.deriv,hku.deriv]
  dsimp only [S]
  ring

end QG.Scalar.Laboratory
