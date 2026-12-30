import QG.Scalar.Dynamics.Radiation.SoftModes.SoftColourWait
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftKick
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredGain

/-! The ideal clock of the closing pulse, in cut coordinates on the registered carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation Fields
open RadialRegistration
open private rareReturn_registered_radial_lowerGain
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

variable {c : Constants} {x : Realized c} {collision : CollisionData}

/-- Price before application to a kicked column. The cutoff controls
individual legs, and the ordinary graph on the right controls the total. -/
def SoftClockBound (x : Realized c) (Z : Unitary x.H x.H) : Prop :=
  ∀ ε > (0:ℝ), ∃ η ∈ Ioo (0:ℝ) (1/2), ∃ m : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100:ℝ) → ∀ {v z : x.H.E},
      RareReturnLegCap x (R*L^η/L) v → Graph (x.F.energy.power m) v z → ∀ T : ℝ,
      let U := x.J.trans x.energyMap
      ‖U.symm (x.F.free (L*T) (U v)) - Z.symm (x.F.free (L*T) (Z v))‖ ≤
        K*(1+|T|/c.hbar)*L^(-2+ε)*R^3*‖z‖

private theorem soft_clock_scale {L K h ε R w T : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hh : 0 ≤ h) (hw : 0 ≤ w) (hPrice : h ≤ 2*L^(-3+ε)*R^3) :
    K*(1+|L*T|/c.hbar)*h*w ≤ (2*K)*(1+|T|/c.hbar)*L^(-2+ε)*R^3*w := by
  have hL₀ := zero_lt_one.trans_le hL
  have ht : 1+|L*T|/c.hbar ≤ L*(1+|T|/c.hbar) := by
    rw [abs_mul,abs_of_pos hL₀,mul_add,mul_one,← mul_div_assoc]
    exact add_le_add hL le_rfl
  have hT := div_nonneg (abs_nonneg T) c.quantum.le
  have he : L*L^(-3+ε) = L^(-2+ε) := by
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀]; congr 1; ring
  calc
    _ ≤ K*(L*(1+|T|/c.hbar))*(2*L^(-3+ε)*R^3)*w :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ht hK) hPrice
        hh (by positivity)) hw
    _ = _ := by rw [← he]; ring

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both radial gains come from the same selected clock. The graph
orders of the colour and its adjoint are those of the factor map. -/
theorem soft_clock_of_registration (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hRadial : F.radial = factor selection.core rb)
    {axes : WeightedAxes} {orders : ℕ → ℕ} (plan : CutPlan F.finalLaws axes orders)
    (o : OperatingData completedHilbert)
    {N : ℕ} (C : WickVertexCubeFamily N) (ramp : WickShellRamp)
    {ρ : ℝ → ℝ} (windows : SplittingWindows N c) (hd : 25 ≤ windows.d)
    (Z : FactorMap (elementaryBoundary c)) (Q : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation C ramp ρ completedSectors Z.map)
    (hReg : F.regular.map = Z.map.trans Q)
    {r : ℝ} (hr : 0 < r) (hP : RareReturnPrefixSquareFixation F r)
    (hQ : ∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) → Q v = v) :
    SoftClockBound (QG.Scalar.Integration.finalCut F plan (operating selection.core o)) Z.map := by
  let ops := operating selection.core o
  let x := QG.Scalar.Integration.finalCut F plan ops
  let f := QG.Scalar.Integration.registeredFactors F plan ops
  let radial := rareReturnRegisteredRadial selection rb F hRadial plan o
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plan ops f rfl rfl).1.2.2
  have hGain (a : ℝ) (ha : 0 < a) (ha' : a < 1) (m : ℕ) :
      AppliedLowerGain radial completedSectors a 0 m :=
    (rareReturn_registered_radial_lowerGain selection rb F hRadial plan o).2.2 ha ha' 0 m
  have hUpper := rareReturn_registered_upperInsertionGain selection rb F hRadial plan o
  intro ε hε
  obtain ⟨η,hη,hη',loss,hloss,hloss',hCap⟩ :=
    softKick_support (x := x) C ramp windows hd completedSectors rfl Z.map hZ hε
  obtain ⟨m,K,hK,hBound⟩ := soft_clock_comparison (x := x) radial completedSectors rfl
    hAssigned F.radial.forward hGain hUpper Z.map Q hReg Z.forward Z.backward hr hP hQ 3 hloss hloss'
  refine ⟨η,⟨hη,hη'⟩,m,2*K,by positivity,?_⟩
  filter_upwards [hCap,hBound,eventually_ge_atTop (1:ℝ)] with L hCap hBound hL
  intro R hR hRup v z hv hz T U
  obtain ⟨hh,hhL,hF,hBack,hPrice⟩ := hCap R hR hRup
  obtain ⟨h₁,h₂⟩ := hF v hv
  have hp := hBound _ hh hhL h₁ h₂ hBack hz (L*T)
  norm_num only [Nat.cast_ofNat] at hp
  have hL₀ := zero_lt_one.trans_le hL
  exact hp.trans (soft_clock_scale hL hK
    (add_nonneg (Real.rpow_nonneg hh _) (Real.rpow_nonneg hL₀.le _)) (norm_nonneg _) hPrice)

end QG.Scalar.Dynamics.Radiation
