import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalScale
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalCube

/-! Uniform geometric and Gram inputs on the complete endpoint list. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev pilotGrazingReciprocalSites (d K B : ℝ) (κ : Space3) :=
  grazingReciprocalSelection (2*Real.pi/d) (B*K*d) κ

/-- The same reciprocal list, centered cube and product test supply all
of the literal spatial inputs to the installed frame. -/
structure PilotGrazingReciprocalInput
    (χ : ContDiffBump (0 : Space3)) (N : ℕ)
    (δ κ₀ B lo hi α U C A ε : ℝ) (z κ : Space3) : Prop where
  N_pos : 0 < N
  ε_pos : 0 < ε
  d_pos : 0 < δ*ε^4
  d_le : δ*ε^4 ≤ 1
  d_eq : δ*ε^4 = δ/(N:ℝ)
  K_ge : 1 ≤ κ₀*(ε^9)⁻¹
  K_eq : κ₀*(ε^9)⁻¹ = κ₀*(N:ℝ)^(9/4:ℝ)
  scale : 1 ≤ (κ₀*(ε^9)⁻¹)*(δ*ε^4)^2
  small : ε^4 + Real.sqrt (ε^4) ≤ 1
  precision : 3*(C*Real.sqrt (ε^4) + A/((κ₀*(ε^9)⁻¹)*ε^4)) ≤ (lo^2*(1/4)*α^2)/2
  centre : z ∈ closedBall 0 (hi+1)
  centre_lo : lo ≤ ‖z‖
  centre_cut : χ.rOut ≤ ‖z‖
  annular : ∀ y ∈ grazingDilatedSupport pilotGrazingCubeSupport z (δ*ε^4), χ.rOut < ‖y‖
  cube : let d := δ*ε^4
    ∀ᵐ y ∂(volume : Measure Space3).restrict (grazingOriginalCube (pilotGrazingCubeCorner z d) d),
      y ∈ closedBall 0 (hi+1) ∧ ‖y-z‖ ≤ δ*ε^4 ∧ χ.rOut ≤ ‖y‖
  plateau : let d := δ*ε^4
    ∀ᵐ y ∂(volume : Measure Space3).restrict (grazingOriginalCube (pilotGrazingCubeCorner z d) d),
      (fun t => pilotGrazingCubeTest (d⁻¹ • (t-z))) =ᶠ[𝓝 y] (fun _ => 1)
  no_opposites : let d := δ*ε^4
    let K := κ₀*(ε^9)⁻¹
    ∀ i j : pilotGrazingReciprocalSites d K B κ, i.val ≠ -j.val
  cover : let d := δ*ε^4
    let K := κ₀*(ε^9)⁻¹
    ∀ i : pilotGrazingReciprocalSites d K B κ, ‖grazingReciprocalSite (2*Real.pi/d) i.val-κ‖ ≤ B*K*d
  radial : let d := δ*ε^4
    let K := κ₀*(ε^9)⁻¹
    let S := pilotGrazingReciprocalSites d K B κ
    let ξ := fun j : S × Bool => grazingReciprocalSite (2*Real.pi/d) (grazingSignedSite Subtype.val j)
    ∀ j, (1/4)*K ≤ ‖ξ j‖ ∧ ‖ξ j‖ ≤ 3*K
  angular : let d := δ*ε^4
    let K := κ₀*(ε^9)⁻¹
    let S := pilotGrazingReciprocalSites d K B κ
    let ξ := fun j : S × Bool => grazingReciprocalSite (2*Real.pi/d) (grazingSignedSite Subtype.val j)
    ∀ j, α*K*Real.sqrt (ε^4) ≤ ‖grazingAngularPart z (ξ j)‖ ∧
      ‖grazingAngularPart z (ξ j)‖ ≤ U*K*Real.sqrt (ε^4)
  rank : let d := δ*ε^4
    let K := κ₀*(ε^9)⁻¹
    let m := Fintype.card ((pilotGrazingReciprocalSites d K B κ) × Bool)
    0 < m ∧ (m:ℝ) ≤
      (((8*Real.pi/3)*(2*B/(2*Real.pi)+2)^3)*(κ₀*δ^2)^3)*(N:ℝ)^(3/4:ℝ)

/-- The smallness threshold is fixed before the endpoint and hence can
be used on both dates and across the entire predicted family. -/
theorem pilotGrazingReciprocal_eventuallyInput
    (χ : ContDiffBump (0 : Space3)) {δ κ₀ B lo hi α U C A : ℝ}
    (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hB : 0 < B) (hlo : 0 < lo) (hcut : χ.rOut < lo)
    (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop,
      let ε := (N:ℝ)^(-(1/4):ℝ)
      let K := κ₀*(ε^9)⁻¹
      ∀ z κ : Space3, ‖z‖ ∈ Ioo lo hi → K/2 ≤ ‖κ‖ → ‖κ‖ ≤ 2*K →
        (2*α)*K*Real.sqrt (1/(N:ℝ)) ≤ ‖grazingAngularPart z κ‖ →
        ‖grazingAngularPart z κ‖ ≤ (U-α)*K*Real.sqrt (1/(N:ℝ)) →
        PilotGrazingReciprocalInput χ N δ κ₀ B lo hi α U C A ε z κ := by
  have hWidth : Tendsto (fun N : ℕ => δ/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat δ
  have hMargin : 0 < (lo-χ.rOut)/2 := by linarith
  filter_upwards [pilotGrazingReciprocal_eventuallyScale (C := C) (A := A) hδ hκ₀ hB
    (show 0 < (lo^2*(1/4)*α^2)/2 by positivity) hα,hWidth.eventually_lt_const hMargin]
    with N hScale hInner
  intro ε K z κ hz hklo hkhi hAngLo hAngHi
  let d := δ*ε^4
  obtain ⟨hN,hε,hd,hK,hd₁,hKd,hdN,hKN,hSmall,hSqrt,hSpacing,hRad,hAng,hPrec⟩ := hScale
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hlo.trans hz.1)
  have hSpacingPos : 0 < 2*Real.pi/d := by positivity
  have hδCut : χ.rOut + 2*d < ‖z‖ := by
    change δ/(N:ℝ) < _ at hInner
    rw [← hdN] at hInner
    linarith [hz.1]
  have hδOuter : ‖z‖+d ≤ hi+1 := by linarith [hz.2]
  obtain ⟨hAnn,hCube⟩ := pilotGrazingCube_annular χ hd (le_refl (δ*ε^4)) hδCut hδOuter
  have hRadius : B*K*d ≤ K*(1/4) := by
    rw [show B*K*d = K*(B*d) by ring]
    exact mul_le_mul_of_nonneg_left hRad hKpos.le
  have hAngularRadius : B*K*d ≤ α*K*Real.sqrt (ε^4) := by
    rw [show B*K*d = K*(B*d) by ring,show α*K*Real.sqrt (ε^4) = K*(α*Real.sqrt (ε^4)) by ring]
    exact mul_le_mul_of_nonneg_left hAng hKpos.le
  rw [← hSqrt] at hAngLo hAngHi
  have hRadial : (1/4)*K + B*K*d ≤ ‖κ‖ ∧ ‖κ‖ + B*K*d ≤ 3*K :=
    ⟨by linarith,by linarith⟩
  have hAngular : α*K*Real.sqrt (ε^4) + B*K*d ≤ ‖grazingAngularPart z κ‖ ∧
      ‖grazingAngularPart z κ‖ + B*K*d ≤ U*K*Real.sqrt (ε^4) := by
    constructor <;> linarith [hAngularRadius,hAngLo,hAngHi]
  obtain ⟨hRadialAll,hAngularAll⟩ := grazingReciprocalSelection_signedRows hSpacingPos hz₀ hRadial hAngular
  have hCount := grazingReciprocalSelection_rank κ (Nat.cast_pos.mpr hN) hKpos hd hB.le hκ₀.le
    hKN.le hdN.le hKd hSpacing
  exact ⟨hN,hε,hd,hd₁,hdN,hK,hKN,hKd,hSmall,hPrec,
    mem_closedBall_zero_iff.mpr (by linarith [hz.2]),hz.1.le,(hcut.trans hz.1).le,hAnn,hCube,
    pilotGrazingCube_plateau hd,
    fun i j => grazingReciprocalSelection_noOpposites hSpacingPos (by linarith) i.property j.property,
    fun i => (grazingReciprocalSelection_mem hSpacingPos).mp i.property,hRadialAll,hAngularAll,hCount⟩

end QG.Scalar.Measurements.Stations
