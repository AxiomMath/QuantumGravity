import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingScreenEnvelope
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotPowers
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScreenDerivative

/-! The cutoff screen projection of a slot spectrum has a common compact envelope. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap Topology

set_option autoImplicit false

open private cutoff cutoff_smooth cutoff_range cutoff_one cutoff_zero_small cutoff_zero_large
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotPowers
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

private theorem spectrumScreen_cutoff_low (k : Space3) (hk : ‖k‖ ≤ 1/16) : cutoff k = 0 :=
  cutoff_zero_small k ((pow_le_pow_left₀ (norm_nonneg k) hk 2).trans (by norm_num))

private theorem spectrumScreen_project_smul (k : Space3) (a : ℂ) (v : Fibre) :
    radialMeshFibreProjection k (a • v) = a • radialMeshFibreProjection k v := by
  funext d
  simp only [radialMeshFibreProjection, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem spectrumScreen_real_smul (a : ℝ) (v : Fibre) : a • v = (a : ℂ) • v := by
  funext d
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

theorem pilotGrazingSpectrumScreen_scaled (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ χ : Space3 → ℝ, Continuous χ ∧ (∀ k, χ k ∈ Icc (0:ℝ) 1) ∧
      (∀ k, ‖k‖ ∈ Icc (1/4:ℝ) 4 → χ k = 1) ∧
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ {K : ℝ}, 16 ≤ K → ∀ (N q : ℕ) (y p : Space3),
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    ∃ G : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, G i j ∈ V) ∧
      let m := pilotGrazingSpectrum N q K y p G
      let b := weightedAmp (toEnergy c (pilotGrazingSpectrum N q K y p H)) (fun k => χ (K⁻¹ • k))
      (∀ k, Screen k (m k)) ∧ (∀ k, ‖k‖ < K/16 → m k = 0) ∧
      ∀ k, toEnergy c m k = Geometry.radialMeshFibreProjection k (b k) := by
  have hCompact : HasCompactSupport cutoff := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 5) fun k hk => ?_
    exact cutoff_zero_large k (le_of_lt (lt_of_not_ge
      (by simpa only [mem_closedBall, dist_zero_right] using hk)))
  have hOrigin : cutoff =ᶠ[𝓝 (0 : Space3)] 0 := by
    filter_upwards [ball_mem_nhds (0 : Space3) (by norm_num : (0:ℝ) < 1/16)] with k hk
    rw [mem_ball, dist_zero_right] at hk
    exact spectrumScreen_cutoff_low k hk.le
  obtain ⟨V, hV, hEnvelope⟩ := pilotGrazingScreenEnvelope
    (hU.insert (0 : 𝓢(Space3, ℂ))) cutoff_smooth hCompact hOrigin
  refine ⟨cutoff, cutoff_smooth.continuous, cutoff_range, cutoff_one, V, hV, ?_⟩
  intro K hK N q y p H hH
  let l := Real.sqrt K
  have hK₀ : 0 < K := (by norm_num : (0:ℝ) < 16).trans_le hK
  have hl : 1 ≤ l := Real.one_le_sqrt.mpr ((by norm_num : (1:ℝ) ≤ 16).trans hK)
  let F : Component → 𝓢(Space3, ℂ) := Sum.elim (fun d => H d.1 d.2) (fun _ => 0)
  have hF (a : Component) : F a ∈ insert 0 U := by
    rcases a with ⟨i,j⟩ | a
    · exact mem_insert_of_mem _ (hH i j)
    · exact mem_insert _ _
  obtain ⟨G, hG, hFourier⟩ := hEnvelope hl p F hF
  refine ⟨G, hG, ?_⟩
  let m := pilotGrazingSpectrum N q K y p G
  let s := pilotGrazingSpectrum N q K y p H
  have hEq (k : Space3) :
      m k = (cutoff (K⁻¹ • k) : ℂ) • radialMeshFibreProjection k (s k) := by
    let u : Space3 := l⁻¹ • (k-K • p)
    let a : ℂ := ((l⁻¹ ^ 3 : ℝ) : ℂ) * (N : ℂ)^q * grazingCarrierPhase (-k) y
    have hInv : l⁻¹ * l⁻¹ = K⁻¹ := by
      rw [← pow_two, inv_pow, show l^2 = K from Real.sq_sqrt hK₀.le]
    have hu : p + l⁻¹ • u = K⁻¹ • k := by
      dsimp only [u]
      rw [smul_smul, hInv, smul_sub, smul_smul, inv_mul_cancel₀ hK₀.ne', one_smul]
      abel
    have hFibre : s k = a • (fun d => faceFlatComplexFourier (F d) u) := by
      funext d
      rcases d with ⟨i,j⟩ | d
      · rfl
      · change (0 : ℂ) = a * faceFlatComplexFourier (0 : 𝓢(Space3, ℂ)) u
        simp only [← grazingComplexFourier_eq_faceFlat, map_zero, zero_apply, mul_zero]
    have hScale (v : Fibre) :
        radialMeshFibreProjection (K⁻¹ • k) v = radialMeshFibreProjection k v := by
      funext d
      simp only [radialMeshFibreProjection, radialMeshScreen_scale _ _ k (inv_ne_zero hK₀.ne')]
    funext d
    rcases d with ⟨i,j⟩ | ⟨⟩
    · change a * faceFlatComplexFourier (G i j) u =
        (cutoff (K⁻¹ • k) : ℂ) * radialMeshFibreProjection k (s k) (tt i j)
      have hGui := hFourier u i j
      dsimp only at hGui
      rw [hGui, hu, hScale, hFibre, spectrumScreen_project_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · change (0 : ℂ) = (cutoff (K⁻¹ • k) : ℂ) * radialMeshFibreProjection k (s k) sc
      rw [radialMeshFibreProjection_scalar, show s k sc = 0 from rfl, mul_zero]
  refine ⟨fun k => ?_, fun k hk => ?_, fun k => ?_⟩
  · change Screen k (m k)
    rw [hEq k]
    exact screen_smul _ (radialMeshFibreProjection_screen k (s k))
  · change m k = 0
    have hRadius : ‖K⁻¹ • k‖ ≤ 1/16 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK₀.le)]
      calc
        K⁻¹ * ‖k‖ ≤ K⁻¹ * (K/16) := mul_le_mul_of_nonneg_left hk.le (inv_nonneg.mpr hK₀.le)
        _ = 1/16 := by rw [← mul_div_assoc, inv_mul_cancel₀ hK₀.ne']
    rw [hEq k, spectrumScreen_cutoff_low _ hRadius, Complex.ofReal_zero, zero_smul]
  · change Real.sqrt (c.hbar * ‖k‖) • m k = radialMeshFibreProjection k
      (cutoff (K⁻¹ • k) • (Real.sqrt (c.hbar * ‖k‖) • s k))
    simp only [hEq k, spectrumScreen_real_smul, spectrumScreen_project_smul, smul_smul]
    rw [mul_comm]

theorem pilotGrazingSpectrumScreen (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ χ : Space3 → ℝ, Continuous χ ∧ (∀ k, χ k ∈ Icc (0:ℝ) 1) ∧
      (∀ k, ‖k‖ ∈ Icc (1/4:ℝ) 4 → χ k = 1) ∧
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ {K : ℝ}, 16 ≤ K → ∀ (N q : ℕ) (y p : Space3),
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    ∃ G : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, G i j ∈ V) ∧
      let m := pilotGrazingSpectrum N q K y p G
      let b := weightedAmp (toEnergy c (pilotGrazingSpectrum N q K y p H)) (fun k => χ (K⁻¹ • k))
      (∀ k, Screen k (m k)) ∧ (∀ k, ‖k‖ < 1 → m k = 0) ∧
      ∀ k, toEnergy c m k = Geometry.radialMeshFibreProjection k (b k) := by
  obtain ⟨χ, hχ, hRange, hOne, V, hV, hScreen⟩ := pilotGrazingSpectrumScreen_scaled c hU
  refine ⟨χ, hχ, hRange, hOne, V, hV, ?_⟩
  intro K hK N q y p H hH
  obtain ⟨G, hG, hScreenG, hZero, hEq⟩ := hScreen hK N q y p H hH
  have hRadius : (1 : ℝ) ≤ K/16 := (le_div_iff₀ (by norm_num)).2 (by simpa using hK)
  exact ⟨G, hG, hScreenG, fun k hk => hZero k (hk.trans_le hRadius), hEq⟩

end QG.Scalar.Measurements.Stations
