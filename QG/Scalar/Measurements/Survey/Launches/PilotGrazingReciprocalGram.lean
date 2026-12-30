import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalInput
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalRay

/-! The raw Gram tested on the actual predicted ray and complete real list. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open Canonical Boson.Labels QG.Scalar.Laboratory.NativePilotAdmission
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000

abbrev PilotGrazingReciprocalInput.tensor
    {cut : ContDiffBump (0 : Space3)} {N : ℕ} {δ κ₀ radius lo hi α U C A ε : ℝ}
    {z κ : Space3} (input : PilotGrazingReciprocalInput cut N δ κ₀ radius lo hi α U C A ε z κ)
    (a : (pilotGrazingReciprocalSites (δ*ε^4) (κ₀*(ε^9)⁻¹) radius κ) × Bool) : TT :=
  grazingLiteralReciprocalTT cut pilotGrazingCubeTest pilotGrazingCubeSupport_compact
    pilotGrazingCubeTest_zero z input.d_pos (κ₀*(ε^9)⁻¹) (ε^4) input.annular Subtype.val a

/-- Select the literal reciprocal sites with any fixed Gram precision
constants on every registered ray and at every date of its annular flight. -/
theorem SeedPilotAnnulus.eventually_grazingReciprocalInput
    {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B)
    (cut : ContDiffBump (0 : Space3)) (hCut : cut.rOut < J.lo)
    {δ κ₀ radius sine : ℝ} (C A : ℝ)
    (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hRadius : 0 < radius) (hSine : 0 < sine) :
    let α := (J.lo/J.hi*sine)/2
    let U := J.hi/J.lo*sine + α
    ∀ᶠ N : ℕ in atTop,
      let ε := (N:ℝ)^(-(1/4):ℝ)
      let K := κ₀*(ε^9)⁻¹
      ∀ (θ : Param), θ ∈ closedBall center B.r →
      ∀ {t₀ : ℝ} {y p : ℝ → Space3}, 0 ≤ t₀ → t₀ ≤ J.T →
        ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
        ‖p 0‖ = K → 1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2 = sine^2/N →
        (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ K/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2*K) →
        ∀ t ∈ Icc 0 t₀,
          PilotGrazingReciprocalInput cut N δ κ₀ radius J.lo J.hi α U C A ε (y t) (p t) := by
  intro α U
  have hLo : 0 < J.lo := J.posRadius
  have hHi : 0 < J.hi := hLo.trans (J.rim.1.trans J.rim.2)
  have hα : 0 < α := by dsimp [α]; positivity
  filter_upwards [pilotGrazingReciprocal_eventuallyInput cut (C := C) (A := A) (U := U)
    hδ hκ₀ hRadius J.posRadius hCut hα,eventually_gt_atTop (0 : ℕ)] with N select hN
  intro ε K θ hθ t₀ y p ht₀ hDate ray launch sineEq bounds t ht
  have hK : 0 < K := by
    have hε : 0 < ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    dsimp only [K]
    positivity
  have hAngular := J.grazing_ray_angularBounds hθ ht₀ hDate hK hSine hN ray
    (fun s hs => (bounds s hs).1) launch sineEq t ht
  have hLower : (2*α)*K*Real.sqrt (1/(N:ℝ)) ≤ ‖grazingAngularPart (y t) (p t)‖ :=
    (show 2*α = J.lo/J.hi*sine by dsimp [α]; ring).symm ▸ hAngular.1
  have hUpper : ‖grazingAngularPart (y t) (p t)‖ ≤ (U-α)*K*Real.sqrt (1/(N:ℝ)) :=
    (show U-α = J.hi/J.lo*sine by dsimp [U]; ring).symm ▸ hAngular.2
  obtain ⟨hAnnulus,hRadLo,hRadHi⟩ := bounds t ht
  exact select (y t) (p t) hAnnulus hRadLo hRadHi hLower hUpper

/-- The raw Fourier Gram has a fixed strictly positive lower bound for
the full array of real cosine and sine tensors at every registered date. -/
theorem SeedPilotAnnulus.eventually_grazingReciprocalGram
    {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B)
    (cut : ContDiffBump (0 : Space3)) (hCut : cut.rOut < J.lo)
    {δ κ₀ radius sine : ℝ}
    (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hRadius : 0 < radius) (hSine : 0 < sine) :
    let α := (J.lo/J.hi*sine)/2
    let U := J.hi/J.lo*sine + α
    ∃ g > 0, ∃ C ≥ 0, ∃ A ≥ 0, ∀ᶠ N : ℕ in atTop,
      let ε := (N:ℝ)^(-(1/4):ℝ)
      let K := κ₀*(ε^9)⁻¹
      let d := δ*ε^4
      ∀ (θ : Param), θ ∈ closedBall center B.r →
      ∀ {t₀ : ℝ} {y p : ℝ → Space3}, 0 ≤ t₀ → t₀ ≤ J.T →
        ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
        ‖p 0‖ = K → 1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2 = sine^2/N →
        (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ K/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2*K) →
        ∀ t ∈ Icc 0 t₀,
          ∃ input : PilotGrazingReciprocalInput cut N δ κ₀ radius J.lo J.hi α U C A ε (y t) (p t),
          let S := pilotGrazingReciprocalSites d K radius (p t)
          ∀ a : S × Bool → ℝ,
            g*grazingSlotNorm a ≤ normAmp (fourierSlice (∑ j : S × Bool, a j • ((input.tensor j,0) : Slice))) := by
  intro α U
  have hLo : 0 < J.lo := J.posRadius
  have hHi : 0 < J.hi := hLo.trans (J.rim.1.trans J.rim.2)
  have hα : 0 < α := by dsimp [α]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨g,hg,C,hC,A,hA,gram⟩ := grazingLiteralReciprocalTT_rawGram cut δ J.posRadius
    (show 0 < (1/4:ℝ) by norm_num) hα (show 0 ≤ J.hi+1 by positivity) (show 0 ≤ (3:ℝ) by norm_num) hU
  refine ⟨g,hg,C,hC,A,hA,?_⟩
  filter_upwards [J.eventually_grazingReciprocalInput cut hCut C A hδ hκ₀ hRadius hSine] with N select
  intro ε K d θ hθ t₀ y p ht₀ hDate ray launch sineEq bounds t ht
  let I := select θ hθ ht₀ hDate ray launch sineEq bounds t ht
  refine ⟨I,?_⟩
  intro S
  exact gram (Subtype.val : S → Fin 3 → ℤ) Subtype.val_injective I.no_opposites
    (pilotGrazingCubeCorner (y t) d) I.d_pos I.K_ge (pow_pos I.ε_pos 4) I.small I.precision
    pilotGrazingCubeTest pilotGrazingCubeSupport_compact pilotGrazingCubeTest_zero (y t)
    I.annular I.centre I.centre_lo I.centre_cut I.cube I.plateau I.radial I.angular

end QG.Scalar.Measurements.Stations
