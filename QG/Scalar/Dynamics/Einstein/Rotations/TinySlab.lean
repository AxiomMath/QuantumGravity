import QG.Scalar.Dynamics.Einstein.Rotations.TinyTransfer
import QG.Scalar.Dynamics.Einstein.Rotations.TinyParticle
import QG.Scalar.Dynamics.Einstein.Rotations.TinyMoments
import QG.Scalar.Dynamics.Einstein.Rotations.TinyMean

/-! The first relative-energy regime, uniformly down to zero strength. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Witness Canonical Fields Scattering QG.Approximation QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {orders : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P orders) (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o

set_option backward.isDefEq.respectTransparency false in
/-- The entire tiny-strength alternative of the relative energy argument.
The exponent is chosen on a fixed finite plane, before the tolerance.
All factors act on the registered field on the restricted chart. -/
theorem tiny_relative_on_slab {pack : Packets (QG.Scalar.Integration.finalCut F p o)} {collision : CollisionData}
    (radial : RadialProduct.Data pack collision (QG.Scalar.Integration.registeredFactors F p o))
    (hGain : AppliedLowerGain radial completedSectors (1/2) 0 0)
    {N : ℕ} (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hWindow : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (Z : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation C ramp ρ completedSectors Z)
    (Q : FactorMap (elementaryBoundary c)) {d : ℝ} (hd : 0 < d)
    (hFix : ∀ v, boundedEnergy X₀ d v → Q.map v = v)
    (hReg : F.regular.map = Z.trans Q.map)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) (hLow : NewtonLowSquare (D.factors F p o) completedSectors J₀)
    {n : ℕ} (z : Fin n → Label) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
      ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, 0 < b → b ≤ L^(η-1) → smallData D.s (b • a) →
        |rawMean (X₀).D.energy (launch W (b • a) L) /
          (L * (X₀).Q.cutoff.chart.energy (b • a)) - 1| < ε := by
  let f := D.factors F p o
  have hAssign : Assigned X₀ f :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) o p.registeredApproximation
  have hMap (m : ℕ) := tiny_installed_graph (x := X₀) (f := f) C ramp hρ hρ₀ hρ₁ windows hWindow hCap
    completedSectors rfl Z hZ Q.map Q.forward hd hFix hAssign hBounds hReg hJ₀ hLow m
  have hFirst := tiny_installed_first (x := X₀) completedSectors rfl f.particle Z
    (tiny_rotation_move C ramp hρ hρ₀ hρ₁ windows Z hZ)
    (by simpa only [Nat.cast_ofNat] using hMap 3)
  have hJ : (X₀).J (X₀).o = (X₀).o := F.finalLaws.field.1
  have hP : f.particle (X₀).o = (X₀).o := F.particle.symmetry.1
  have hCompare := tiny_particle_first W (lateShear c) completedSectors whiteBasis rfl rfl
    hJ f.particle hP z hFirst
  let v (L : ℝ) (a : Label) (b : ℝ) :=
    ((X₀).F.scaling L).symm (f.particle.symm (launch W (b • a) L))
  have hQuarter : (1/4 : ℝ) - 1 = -3/4 := by norm_num
  obtain ⟨η, hη, _, hMean⟩ := tiny_mean_of_power_difference (x := X₀)
    completedSectors rfl z v (by norm_num : (0 : ℝ) < 1/4) (by rw [hQuarter]; exact hCompare)
  have hRadial := tiny_radial_form_on_slab D F p o radial hGain z
    (by norm_num : (0 : ℝ) < 1/4)
  have hBoth := hRadial (by
    intro m
    obtain ⟨k, K, hK, hAction⟩ := hMap m
    obtain ⟨q, B, hB, hMom⟩ := tiny_particle_moments W (lateShear c) completedSectors
      whiteBasis rfl rfl hJ f.particle hP m z
      ⟨k, K, hK, fun {_} hL {_ _} hy => (hAction hL hy).2⟩
    refine ⟨q, B, hB, ?_⟩
    rw [hQuarter]
    filter_upwards [eventually_ge_atTop (1 : ℝ), hMom] with L hL hM a ha hA b hb hbL _
    obtain ⟨y, hy, hyN⟩ := hM a ha hA b hb hbL
    exact ⟨y, hy, hyN.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hyN)
      (Real.one_le_rpow hL (by norm_num)))⟩)
  obtain ⟨ξ, hξ, _, hForm⟩ := hBoth
  have hMin : min η ξ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hη.1 hξ.1, (min_le_left _ _).trans_lt hη.2⟩
  have hDecay : Tendsto (fun L : ℝ => L^(min η ξ - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hMin.2)
  refine ⟨min η ξ, hMin, relative_small_form_on_slab D F p o z hDecay ?_⟩
  intro τ hτ
  filter_upwards [hMean τ hτ, hForm τ hτ, eventually_ge_atTop (1 : ℝ)]
    with L hM hT hL a ha hA b hb hbL hs
  exact ⟨hM a ha hA b hb (hbL.trans (Real.rpow_le_rpow_of_exponent_le hL
    (sub_le_sub_right (min_le_left _ _) _))),
    hT a ha hA b hb (hbL.trans (Real.rpow_le_rpow_of_exponent_le hL
      (sub_le_sub_right (min_le_right _ _) _))) hs⟩

end QG.Scalar.Dynamics.Einstein
