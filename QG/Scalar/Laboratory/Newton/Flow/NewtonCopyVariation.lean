import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeGradientLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalRow
import QG.Scalar.Laboratory.Newton.Flow.NewtonRemovalLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonSaturationLimit

/-! Convergence of a saturated physical copy, including both actual
measured subtractions on the moving strong input. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology Polynomial

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

private abbrev E := ↥freeSpace

theorem newton_copy_variation (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ (a : ℝ) {t S : ℝ}, 0 < t → t ≤ r → K*t^7 ≤ S →
      ∀ (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (b ℓ : ℕ → ℝ)
        (hb : ∀ n, 0 < b n) (hbj : ∀ n, b n ≤ (j n : ℝ)^18) (hℓ : ∀ n, 1 ≤ ℓ n),
      Tendsto j atTop atTop → Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      ∀ (p : ℕ → ℝ[X]), (∀ n, ∀ i ≤ j n, ∀ z ∈ Set.Icc (-S) S,
        |iteratedDeriv i (p n).eval z - iteratedDeriv i id z| ≤ Real.exp (-8 * (j n : ℝ)^4) * S) →
      ∀ {q : ℝ}, 1 ≤ q → ∀ {u : ℕ → E} {x : E}, ‖x‖ < t → Tendsto u atTop (𝓝 x) →
        let f n z := newtonPlateauCopy c a (j n) (p n)
          (newtonPhysicalEdge c a (hj n) (hb n) (hbj n) (zero_lt_one.trans_le (hℓ n)) z q)
        NewtonFirstLimit u f (c.mass⁻¹^2 * (strongFree x ^ 2 * trialEinsteinPhysicalRemainder c x))
          (c.mass⁻¹^2 • newtonMassLimitGradient c x) := by
  obtain ⟨r₁,h₁,value⟩ := newton_edge_limit c
  obtain ⟨r₂,h₂,gradient⟩ := newton_edge_gradient_limit c
  obtain ⟨r,K,hr,hK,price⟩ := newton_edge_mass_price c
  refine ⟨min (min r₁ r₂) (min r (1/12)),K,
    lt_min (lt_min h₁ h₂) (lt_min hr (by norm_num)),hK,?_⟩
  intro a t S ht htr hS j hj b ℓ hb hbj hℓ hjt hbt hℓt p hp q hq u x hx hu f
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp (htr.trans (min_le_left _ _))
  obtain ⟨htr',ht₃⟩ := le_min_iff.mp (htr.trans (min_le_right _ _))
  let L n := newtonEdgeOperators c trialProfiles (j n) (hj n) hq (ℓ n)
    (zero_lt_one.trans_le (hℓ n))
  let β n := trialOrderedStageBeta a (j n)
  let F n := trialEinsteinCenterMass (L n) c (j n ^ 4 - 2) (β n)
  have hβ : Tendsto β atTop (𝓝 0) := (edge_parameters a hjt).2
  have hSlot : ∀ᶠ n in atTop, |F n (u n)| ≤ S ∧
      HasFDerivAt (F n) (trialWeakPhasePair (newtonGradient (F n) (u n))) (u n) := by
    filter_upwards [hβ.eventually_lt_const ht,hu.norm.eventually_lt_const hx] with n hn hm
    have bounds := price trialProfiles _ (hj n) hq _ (zero_lt_one.trans_le (hℓ n)) (hℓ n)
      (j n ^ 4 - 2) (by unfold β trialOrderedStageBeta; positivity) hn.le htr' (u n) hm.le
    obtain ⟨g,hg,_⟩ := bounds.2.1
    exact ⟨bounds.1.trans hS,by unfold F; rwa [newton_gradient_eq hg]⟩
  have main : NewtonFirstLimit u F (strongFree x ^ 2 * trialEinsteinPhysicalRemainder c x)
      (newtonMassLimitGradient c x) :=
    ⟨value trialProfiles a hq j hj ℓ hℓ hjt hℓt (hx.trans_le ht₁) hu,
      gradient trialProfiles a hq j hj ℓ hℓ hjt hℓt (hx.trans_le ht₂) hu,
      hSlot.mono fun _ e => e.2⟩
  have sat := main.saturation hjt p hp (hSlot.mono fun _ e => e.1)
  have guard := newton_removal_limit c hq j hj ℓ hℓ
    (w := fun _ _ => 1) (M := fun _ => 1) (b := β)
    (fun _ => measurable_const) (fun _ _ => abs_one.le)
    (by simpa only [mul_one,abs_zero] using hβ.abs) (hx.trans_le ht₃) hu
  let w n (k : Space3) := trialReserveWeight (j n) (b n) (omega c 1 k)
  have hw (n : ℕ) : Measurable (w n) :=
    (trialReserveWeight_measurable _ _).comp trialOmega_continuous.measurable
  have hwC (n : ℕ) (k : Space3) : |w n k| ≤ (b n)⁻¹ := by
    have h := trialReserveWeight_bound (hj n) (hb n) (hbj n) (omega c 1 k)
    exact (abs_of_nonneg h.1).trans_le h.2
  have reserve := newton_removal_limit c hq j hj ℓ hℓ
    (b := fun _ => 1) hw hwC (by simpa only [abs_one,one_mul] using
      (show Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero.comp hbt))
    (hx.trans_le ht₃) hu
  simp only [one_mul] at reserve
  unfold f newtonPlateauCopy newtonPhysicalEdge
  simp only [dite_eq_left hq]
  have copy := ((sat.sub guard).sub reserve).const_mul (c.mass⁻¹ ^ 2)
  simp only [sub_zero] at copy
  exact copy

end QG.Scalar.Laboratory
