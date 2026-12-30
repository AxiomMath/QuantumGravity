import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredFitLeakage
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredFitPrice
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingPreRadialGraph
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredReverseJoint

/-! The rapid signed radial graph comparison on the literal reached
pre-radial column of the common registered word. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration

variable {c : Constants} {collision : CollisionData}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the actual bounded-count first kick, the radial part of the
signed outgoing free-energy graph has arbitrary inverse-scale order.
The comparison is against the exact generator image before the radial
map. The pre-radial error is selected continuously in the signed free
date and carries a uniform Hilbert bound. -/
theorem rareReturn_outgoing_registered_radial_comparison
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    {k : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration k C τ}
    {I : QG.Scalar.Integration.RegisteredOccupiedInputs D} (O : QG.Scalar.Integration.RegisteredOpeningColumns I)
    (H : O.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hRadial : (O.family H P).radial = factor selection.core rb)
    (hOrders : QG.Scalar.Integration.RegisteredProductOrders (O.family H P))
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (I.Q j w))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan (O.family H P).finalLaws axes m)
    (o : OperatingData completedHilbert)
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hStart : 25 ≤ windows.d) (Z : FactorMap (elementaryBoundary c))
    (Uo : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hReg : (O.family H P).regular.map = Z.map.trans Uo)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Uo z = z)
    (A : Shear c) {f : Amp} (hf : Annular f) {d η loss J₀ : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hJ : 0 < J₀) (hPlace : RareReturnRegisteredPlacementEnclosure P completedSectors J₀)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β) :
    let F := O.family H P
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let E := x.F.energy
    let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
      factors.binding).trans factors.placement).trans factors.regular)
    let U := x.J.trans x.energyMap
    ∀ j : ℕ, ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
      E.P (Iic (R*(L n)^η)) w = w →
      let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n) w
      ∃ y, Graph E.operator u y ∧ ∃ ePre : ℝ → x.H.E, Continuous ePre ∧
        ∀ s : ℝ, let v := E.P (Ioi d) (x.F.free s u)
        let yv := E.P (Ioi d) (x.F.free s y)
        let r := V yv + ePre s
        Graph E.operator (V v) r ∧ ‖ePre s‖ ≤ C₀*‖w‖ ∧
          ∃ e, Graph E.operator (U v) (factors.radial r + e) ∧
            ‖e‖ ≤ C₁/(L n)^j*‖w‖ := by
  intro F ops x factors E V U j
  let radial := rareReturnRegisteredRadial selection rb F hRadial plan o
  have hFactors : FactorBounds factors := F.controlsAt (cutPowerCore c) ops plan.registeredApproximation
  obtain ⟨B₀,hB₀⟩ := hβ
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (n : ℕ) : L n*(β n)^2 ≤ B := (hB₀ n).trans (le_max_left _ _)
  obtain ⟨C₀,hC₀,hPre⟩ := rareReturn_outgoing_pre_radial_signed_graph hFactors A
    completedSectors rfl hf (d := d) hB hη₁
  obtain ⟨δ,hδ,hδ',Q,hQ,hDefect⟩ := rareReturn_outgoing_registered_radial_defect_of_fit_price
    selection rb F hRadial plan o A hf hd hη hη₁ hLoss hLoss₁ L β hL ⟨B₀,hB₀⟩
      (rareReturn_registered_pre_radial_reverse_joint F hOrders plan ops) j
  obtain ⟨C₂,hC₂,hFit⟩ := rareReturn_outgoing_registered_fit_leakage O H P hHard plan ops radial
    K ramp windows hStart Z Uo hZ hReg hOuter A hf hB hη hη₁ hd hJ hPlace hδ.le hδ' (j+1)
  obtain ⟨C₁,hC₁,hDefect⟩ := hDefect C₂ hC₂
  refine ⟨C₀,hC₀,C₁,hC₁,?_⟩
  filter_upwards [hDefect, hL.eventually hFit,
    hL.eventually (eventually_ge_atTop (1 : ℝ))] with n hDefect hFit hL₁
  intro R hR hRup w hw u
  obtain ⟨y,hy,ePre,hePre,hPre'⟩ := hPre hL₁ hR hRup (hb n) hw
  obtain ⟨z,hz,hDefect'⟩ := hDefect R hR hRup w hw
  rw [graphUnique hz hy] at hDefect'
  refine ⟨y,hy,ePre,hePre,?_⟩
  intro s v yv r
  obtain ⟨hPreGraph,hPreNorm⟩ := hPre' s
  have hFit' := hFit hR hRup (hb n) s hw hy (max 3 (Q^2*((L n)^δ)^4))
  rw [Real.rpow_neg (zero_le_one.trans hL₁), Real.rpow_natCast] at hFit'
  have hFitPrice :
      ‖radial.upper.fit.X (x.F.number.P (Ioi (max 3 (Q^2*((L n)^δ)^4)))
        (E.P (Icc (c.mass*radial.M.B) (c.mass*(L n)^δ)) (V v)))‖ ≤
      C₂/(L n)^(j+1)*‖w‖ := by
    simpa only [div_eq_mul_inv] using hFit'
  exact ⟨hPreGraph,hPreNorm,hDefect' s (ePre s) hPreGraph hFitPrice⟩

end QG.Scalar.Fields
