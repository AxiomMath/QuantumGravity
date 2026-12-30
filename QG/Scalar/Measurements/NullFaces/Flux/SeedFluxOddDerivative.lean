import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddProfile
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxShear
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

/-! First-order relation between the measured odd shear and the invariant curl. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param ModeIndex movePoints radialMap angular polarA)
open QG.Canonical.Null (polarGauge Bondi oddProfile)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private highEnergy_a from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedFluxOdd_scale (c : Constants) (a : ℝ) (ha : 2 < a) :
    Real.sqrt c.hbar * Real.sqrt (a/(a-2)) / Real.sqrt (c.gamma*c.hbar) * (a-2) = polarA c a := by
  have hd : 0 < a-2 := sub_pos.mpr ha
  have h : 0 < a := by linarith
  have hγ := QG.Geometry.gamma_pos c
  have hℏ := c.quantum
  unfold polarA
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hℏ.le,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

/-- On the open ray in action units, (r T)' = r S' − S for the
invariant T and the raw angular component S. -/
theorem SeedDiamondRawInputs.signedGreen_oddFluxDerivative
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (j : ModeIndex), j.type = .odd →
        let S := stationFluxMode D v j
        let T (r : ℝ) := Real.sqrt c.hbar * oddProfile D modes (A-R).1 j r
        ∀ r ∈ Ioo 0 D.rim, DifferentiableAt ℝ S r ∧ DifferentiableAt ℝ T r ∧
          r * deriv T r + T r = r * deriv S r - S r := by
  intro D J R A hR hA ξ v hG hB j hj S T r hr
  let a := angular j
  let F (s : ℝ) := seedProjectedOddShear D modes j v.1 (0,s) / s^2
  let U (s : ℝ) := s^4 * deriv (seedProjectedOddShift D modes j v.1) s / D.k (0,s)
  let l := Real.sqrt c.hbar * Real.sqrt (a/(a-2)) / Real.sqrt (c.gamma*c.hbar)
  have ha : 2 < a := lt_of_lt_of_le (by norm_num : (2:ℝ) < 6)
    (highEnergy_a j (j.high (by simp [hj])))
  have hd : 0 < a-2 := sub_pos.mpr ha
  have ha' : 0 < a := by linarith
  have hr' := Ioo_subset_Ioc_self hr
  have hp := D.chart.2.1 hr'
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hG
  have hB' := seedSphere_oddBlockJet_hasDerivAt D modes j v.1 hr.1.ne' ha'.ne' hd.ne'
    (fun n i k => seedSphere_block_contDiffAt D v.1 (p := ((0,r),n.val)) hp
      (hReg (0,r) hp n.val (mem_sphere_zero_iff_norm.mp n.property) 1).1 i k)
  have hF : DifferentiableAt ℝ F r := by
    have hm : 2 * a * (a-2) ≠ 0 := by positivity
    exact (hB'.differentiableAt.div_const (2*a*(a-2))).congr_of_eventuallyEq
      (.of_forall fun s => (mul_div_cancel_left₀ (F s) hm).symm)
  have hU : HasDerivAt U (r^2 * (a-2) * deriv F r) r :=
    P.signedGreen_projectedOddMixed hχ hz hR hA hG hB modes j hj hr'
  have hNear : ∀ᶠ s in 𝓝 r, s ∈ Ioo 0 D.rim := Ioo_mem_nhds hr.1 hr.2
  have hS : S =ᶠ[𝓝 r] (fun s => -polarA c a * (s * F s)) := by
    filter_upwards [hNear] with s hs
    rw [show S s = _ from stationFluxMode_eq_oddH2 D v hj hs.1.ne']
    change -polarA c a * seedProjectedOddShear D modes j v.1 (0,s) / s = _
    dsimp only [F]
    field_simp [hs.1.ne']
  have hSr := (((hasDerivAt_id' r).fun_mul hF.hasDerivAt).const_mul
    (-polarA c a)).congr_of_eventuallyEq hS
  have hT : (fun s => s * T s) =ᶠ[𝓝 r] (fun s => -l * U s) := by
    filter_upwards [hNear] with s hs
    dsimp only [T,U,l,a]
    rw [P.signedGreen_oddProfile_shift hχ hz hR hA hG hB modes j hj s (Ioo_subset_Ioc_self hs)]
    ring
  have hTr := (hU.const_mul (-l)).congr_of_eventuallyEq hT
  have hTd : DifferentiableAt ℝ T r := by
    apply (hTr.differentiableAt.div differentiableAt_id hr.1.ne').congr_of_eventuallyEq
    exact hNear.mono fun s hs => (mul_div_cancel_left₀ (T s) hs.1.ne').symm
  refine ⟨hSr.differentiableAt,hTd,?_⟩
  have he := ((hasDerivAt_id' r).fun_mul hTd.hasDerivAt).unique hTr
  have hl : l * (a-2) = polarA c a := seedFluxOdd_scale c a ha
  rw [hSr.deriv,hS.eq_of_nhds,← hl]
  linear_combination he

end QG.Scalar.Laboratory
