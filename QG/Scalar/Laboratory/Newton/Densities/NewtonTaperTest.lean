import QG.Scalar.Laboratory.Newton.Densities.NewtonStationaryTest
import QG.Scalar.Laboratory.Newton.Flow.NewtonTaperTail
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestLocalizer

/-! Combine the nonlinear directional estimate with the actual
Taylor truncation and the physical lower cutoff. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Geometry.Dirichlet
open Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut remainderGrad strongFree_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

open private edgeTaper_measurable edgeTaper_zero edgePrimeTaper_measurable
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

private theorem taper_test (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {j : ℕ}, 3 ≤ j →
      ∀ {u S A : ℝ}, 0 < u → u ≤ S → S ≤ 1 →
      (1 ≤ c.length * u * Real.exp ((j:ℝ)^4)) →
      ∀ {z x : E}, ‖z‖ ≤ r → NewtonTestBound u S A x →
        |trialWeakPhasePair (remainderGrad c (j^4-2) z) x| ≤
          C * Real.sqrt u * A := by
  obtain ⟨r,P,hr,hP,test⟩ := newton_physical_test c
  obtain ⟨s,D,hs,hD,tail⟩ := newton_taper_tail c
  refine ⟨min r s,3*P+2*‖weakHilbert‖*D,lt_min hr hs,by positivity,?_⟩
  intro j hj u S A hu hUS hS hEdge z x hz hx
  let G := (trialEinsteinPhysicalGradient c).gradient
  let R := remainderGrad c (j^4-2) z - G z
  have hR : ‖R‖ ≤ D * Real.sqrt u := tail hj z (hz.trans (min_le_right _ _)) hu hEdge
  have hA := (norm_nonneg _).trans hx.2
  have hS₀ := hu.trans_le hUS
  have hWeak : weakNorm x ≤ A :=
    hx.1.trans (mul_le_of_le_one_left hA ((div_le_one hS₀).mpr hUS))
  obtain ⟨t,ht,hd⟩ := hx.dilate hu hUS hS
  have hG : |trialWeakPhasePair (G z) x| ≤ P * (3 * Real.sqrt u * A) :=
    (test z (hz.trans (min_le_left _ _)) ht x).trans (mul_le_mul_of_nonneg_left hd hP.le)
  have hPair : |trialWeakPhasePair R x| ≤ 2 * (‖weakHilbert‖ * (D * Real.sqrt u) * A) :=
    (weakPair_abs R x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((weakHilbert.le_opNorm R).trans
        (mul_le_mul_of_nonneg_left hR (norm_nonneg _))) hWeak (weakNorm_nonneg _) (by positivity))
      (by norm_num))
  rw [show remainderGrad c (j^4-2) z = G z + R by unfold R; abel,
    map_add,add_apply]
  exact (abs_add_le _ _).trans ((add_le_add hG hPair).trans_eq (by ring))

/-- Use the centered and screened physical localizer on the same
low-frequency test for the Taylor and free-energy pairings. -/
theorem newton_taper_test (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
      let L := newtonEdgeOperators c F j hj hq ℓ hℓ
      ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ∀ b : Space3,
        let z := L.localize b (newtonPoint y)
        let x := L.localize b (newtonPoint v)
        ‖z‖ ≤ r →
        |trialWeakPhasePair (remainderGrad c (j^4-2) z) x| ≤ C * Real.sqrt u * normAmp v ∧
        |trialWeakPhasePair z x| ≤ C * normAmp (weightAmp newtonInverseFrequency y) *
          Real.sqrt u * normAmp v := by
  obtain ⟨r,D,hr,hD,test⟩ := taper_test c
  obtain ⟨K,hK,localize⟩ := newton_test_localizer
  let C := max (D*K) (4*K^2)
  refine ⟨r,C,hr,(mul_pos hD hK).trans_le (le_max_left _ _),?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L u hu y v hy hw hv hs b z x hz
  have hv₀ : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hw₀ : 0 ≤ normAmp (weightAmp newtonInverseFrequency y) := Real.sqrt_nonneg _
  have hS := max_le hu.2 (inv_le_one_of_one_le₀ hℓ₁)
  have hUS := le_max_left u ℓ⁻¹
  obtain ⟨loc,adj⟩ := localize L hℓ₁ (edgeTaper_measurable c F j)
    (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)) (edgeTaper_zero c F j hj hq)
    (edgePrimeTaper_measurable c j)
    (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)) hu b
  have hx := loc hv hs
  constructor
  · by_cases h : 1 ≤ c.length * u * Real.exp ((j:ℝ)^4)
    · refine (test hj hu.1 hUS hS h hz hx).trans ?_
      rw [show D * Real.sqrt u * (K * normAmp v) = D*K * Real.sqrt u * normAmp v by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hv₀
    · have hzero : x = 0 := newton_taper_localize_zero c F hj hq hℓ hℓ₁ (lt_of_not_ge h) hv hs b
      rw [hzero,map_zero,abs_zero]
      have hC : 0 ≤ C := (mul_pos hD hK).le.trans (le_max_left _ _)
      positivity
  · obtain ⟨w,hAdj,hBound⟩ := adj hx
    rw [hAdj]
    refine (hBound.pair hu.1 hUS hS hy hw).trans ?_
    calc
      _ = 4*K^2 * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw₀) (Real.sqrt_nonneg _)) hv₀

end QG.Scalar.Laboratory
