import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalRay
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledMotion

/-! Position, angular momentum and carrier detuning on the chosen endpoint bumps. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open scoped InnerProductSpace

set_option autoImplicit false

/-- Conservation gives the nonzero cross product on the entire ray,
including the launch and both endpoint intervals. -/
theorem SeedPilotAnnulus.grazingCrossBound {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B) :
    ∃ α > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ {t₀ : ℝ}, 0 < t₀ → t₀ ≤ J.T →
    ∀ θ ∈ closedBall center B.r, ∀ (y p : ℝ → Space3),
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p → ‖p 0‖ = 1 →
    1 - (⟪y 0,p 0⟫_ℝ/‖y 0‖)^2 = 1/N →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi) →
    ∀ t ∈ Icc 0 t₀, α*(N:ℝ)⁻¹ ≤ ‖grazingCross (y t) (p t)‖^2 := by
  have hHi : 0 < J.hi := (J.posRadius.trans J.rim.1).trans J.rim.2
  have hRatio : 0 < J.lo/J.hi := div_pos J.posRadius hHi
  let α := (J.lo*(J.lo/J.hi))^2
  have hα : 0 < α := pow_pos (mul_pos J.posRadius hRatio) _
  refine ⟨α,hα,?_⟩
  intro N hN t₀ ht₀ hT θ hθ y p hRay hLaunch hSine hAnn t htClosed
  have hAngular : (J.lo/J.hi)*Real.sqrt (1/(N:ℝ)) ≤ ‖grazingAngularPart (y t) (p t)‖ := by
    have hAngle := J.grazing_ray_angularBounds hθ ht₀.le hT
      (K := 1) (s := 1) zero_lt_one zero_lt_one hN hRay hAnn
      hLaunch (by simpa only [mul_one, one_pow] using hSine) t htClosed
    simpa only [mul_one] using hAngle.1
  have hR : J.lo ≤ ‖y t‖ := (hAnn t htClosed).1.le
  have hYne : y t ≠ 0 := norm_pos_iff.mp (J.posRadius.trans_le hR)
  have hProduct : (J.lo*(J.lo/J.hi))*Real.sqrt (1/(N:ℝ)) ≤
      ‖y t‖ * ‖grazingAngularPart (y t) (p t)‖ := by
    rw [mul_assoc]
    exact mul_le_mul hR hAngular
      (mul_nonneg hRatio.le (Real.sqrt_nonneg _)) (norm_nonneg _)
  calc
    _ = ((J.lo*(J.lo/J.hi))*Real.sqrt (1/(N:ℝ)))^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_div]
    _ ≤ (‖y t‖ * ‖grazingAngularPart (y t) (p t)‖)^2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg J.posRadius.le hRatio.le) (Real.sqrt_nonneg _))
        hProduct 2
    _ = _ := by rw [mul_pow, grazingCross_norm_sq_angular hYne]

theorem SeedPilotAnnulus.installedDetuning {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B)
    {F : Geometry.Dirichlet.StationaryEnergy c} (hLift : e.lift = F.lift) (hRadius : e.radius ≤ F.radius)
    (hτ : 0 < τ) {C₀ : ℝ}
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) :
    ∃ α > (0:ℝ), ∃ radius ≥ (1:ℝ), ∀ {N : ℕ}, 0 < N → ∀ {t₀ : ℝ}, 0 < t₀ → t₀ ≤ J.T →
    ∀ θ ∈ closedBall center B.r, ∀ (y p : ℝ → Space3),
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p → ‖p 0‖ = 1 →
    1 - (⟪y 0,p 0⟫_ℝ/‖y 0‖)^2 = 1/N →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    ∀ {D : PilotSettings.Design} {κ : Fin 6 → ℝ} {C : ℝ} (_A : PilotChosenSchedule D κ N t₀ C)
      (i : Fin 6), 2 ≤ i.val → D.width i ≤ 1/(1024*(|J.M|+1)) →
    ∀ side, let d := pilotChosenGrazingDate t₀ i side
    ∀ t ∈ bumpDates (D.endBump N i) d,
      let h := (1/32:ℝ)/(N:ℝ)
      t ∈ Ioo 0 t₀ ∧ ‖y t - y d‖ ≤ h/16 ∧
      α*(N:ℝ)⁻¹ ≤ ‖grazingCross (y t) (p t)‖^2 ∧
      ∀ K ≥ (0:ℝ), ‖K • p t - K • p d‖ ≤ radius*K*h/2 := by
  obtain ⟨radius, hRadiusOne, hMotion⟩ := J.installedMotion hLift hRadius hτ V hI
  obtain ⟨α,hα,cross⟩ := J.grazingCrossBound
  refine ⟨α, hα, radius, hRadiusOne, ?_⟩
  intro N hN t₀ ht₀ hT θ hθ y p hRay hLaunch hSine hAnn D κ C A i hi hWidth side d t ht h
  have hSlot : Icc (A.start i) (A.stop i) ⊆ Ioo 0 t₀ := by
    intro s hs
    exact ⟨(A.ready_pos.trans (A.ready_lt_start i)).trans_le hs.1,
      hs.2.trans_lt ((A.stop_lt_finish i).trans A.finish_lt)⟩
  have hd : d ∈ Icc 0 t₀ := Ioo_subset_Icc_self (hSlot (A.dateInside i hi side))
  have htOpen : t ∈ Ioo 0 t₀ := hSlot (A.bumpInside i hi side ht)
  have htClosed : t ∈ Icc 0 t₀ := Ioo_subset_Icc_self htOpen
  obtain ⟨hY, hP⟩ := hMotion hN hT θ hθ y p hRay hAnn D i hWidth d hd t ht htClosed
  have hCross := cross hN ht₀ hT θ hθ y p hRay hLaunch hSine (fun u hu => (hAnn u hu).1) t htClosed
  refine ⟨htOpen, ?_, hCross, ?_⟩
  · simpa only [dist_eq_norm] using hY
  · intro K hK
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hK, ← dist_eq_norm]
    calc
      _ ≤ K*(radius*h/2) := mul_le_mul_of_nonneg_left hP hK
      _ = _ := by ring

end QG.Scalar.Measurements.Stations
