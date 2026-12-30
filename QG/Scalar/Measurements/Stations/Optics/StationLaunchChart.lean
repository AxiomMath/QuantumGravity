import QG.Scalar.Measurements.Stations.Optics.StationLaunchOptical
import QG.Scalar.Measurements.Stations.Optics.StationLaunchInverse
import QG.Scalar.Measurements.Stations.Optics.StationOpticalWaves

/-! The optical-to-Bondi map from the actual probe is a smooth embedding
on the punctured open half of the small cone. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1300000

def stationLaunchCone (b : ℝ) : Set QuotientPoint :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < b}

theorem stationLaunchCone_open (b : ℝ) : IsOpen (stationLaunchCone b) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem StationOpticalSlice.launchChart {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ ε b d : ℝ}
    {ψ α v : QuotientPoint → ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε ψ α v F) (P : SeedDiamondRawInputs e z τ d)
    (hb : b < ε) {Q : QuotientPoint → QuotientPoint}
    (hQ : MapsTo Q (stationLaunchCone b) (P.U ×ˢ P.S))
    (hr : ∀ p ∈ stationLaunchCone b, 0 < (Q p).2)
    (he : ∀ p ∈ stationLaunchCone b, P.q (Q p) = F p) :
    InjOn Q (stationLaunchCone b) ∧
      (∀ p ∈ stationLaunchCone b, ContDiffAt ℝ ∞ Q p) ∧
      ∀ p ∈ stationLaunchCone b, Function.Bijective (fderiv ℝ Q p) := by
  have hsq : stationLaunchCone b ⊆ stationOpticalSquare ε := by
    intro p hp
    obtain ⟨hs,hx,hb'⟩ := hp
    exact ⟨⟨(neg_lt_zero.mpr A.width).trans hs,by linarith⟩,
      ⟨(neg_lt_zero.mpr A.width).trans hx,by linarith⟩⟩
  have hi : InjOn Q (stationLaunchCone b) := by
    intro p hp q hq h
    exact A.launchInj (hsq hp) (hsq hq) (by rw [← he p hp,h,he q hq])
  have hU := P.open_u.prod P.open_s
  have hP (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) :
      ContDiffAt ℝ ∞ P.q (Q p) := P.smooth.contDiffAt (hU.mem_nhds (hQ hp))
  have hSmooth (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) :
      ContDiffAt ℝ ∞ Q p := by
    have hInv := (stationLaunchInverse (hU.mem_nhds (hQ hp)) P.injective (hP p hp)
      (P.bondiChart_bijective_derivative (hQ hp) (hr p hp))).2.1
    rw [he p hp] at hInv
    refine (hInv.comp p (A.smooth.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hsq hp)))).congr_of_eventuallyEq ?_
    filter_upwards [(stationLaunchCone_open b).mem_nhds hp] with q hq
    rw [Function.comp_apply,← he q hq]
    exact (P.injective.leftInvOn_invFunOn (hQ hq)).symm
  refine ⟨hi,hSmooth,?_⟩
  intro p hp
  have hG : P.q ∘ Q =ᶠ[𝓝 p] F :=
    ((stationLaunchCone_open b).eventually_mem hp).mono he
  have hDer := ((hP p hp).differentiableAt (by simp)).hasFDerivAt.comp p
    ((hSmooth p hp).differentiableAt (by simp)).hasFDerivAt
  have hEq := hG.fderiv_eq (𝕜 := ℝ)
  rw [hDer.fderiv] at hEq
  have hInject : Function.Injective (fderiv ℝ Q p) := by
    intro a a' ha
    apply (A.launchDerivative (hsq hp)).1
    rw [← hEq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ha]
  exact ⟨hInject,LinearMap.injective_iff_surjective.mp hInject⟩

end QG.Scalar.Measurements.Stations
