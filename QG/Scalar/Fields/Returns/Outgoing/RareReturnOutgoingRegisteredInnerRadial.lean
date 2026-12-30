import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredInner
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredRadialComparison

/-! Compare the full signed outgoing generator with the inner-colour graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration
open private closing_energy_column closing_apply_graphControl
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

variable {c : Constants} {collision : CollisionData}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary generator of the literal installed outgoing column is the
radial transport of the exact inner-rotation generator image up to every
inverse-scale order, uniformly through the entire signed free orbit. The original input generator image also transfers
through the radial factor with rapid error at the requested order. -/
theorem rareReturn_outgoing_registered_inner_radial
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
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β)
    {p : ℝ} (hp : 0 ≤ p) :
    let F := O.family H P
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let E := x.F.energy
    let U := x.J.trans x.energyMap
    ∀ j : ℕ, ∃ K₀ ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
      E.P (Iic (R*(L n)^η)) w = w →
      let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n) w
      ∃ y, Graph E.operator u y ∧ ∀ s : ℝ,
        let v := E.P (Ioi d) (x.F.free s u)
        let v' := E.P (Ioi d) (x.F.free s y)
        ∃ z e : x.H.E, Graph E.operator (Z.map v) z ∧
          Graph E.operator (U v) (factors.radial z + e) ∧
          ‖e‖ ≤ K₀/(L n)^j*‖w‖ ∧
          E.graphBound p (U v' - factors.radial (Z.map v')) (K₀/(L n)^j*‖w‖) := by
  intro F ops x factors E U j
  obtain ⟨B₀,hB₀⟩ := hβ
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (n : ℕ) : L n*(β n)^2 ≤ B := (hB₀ n).trans (le_max_left _ _)
  obtain ⟨K₀,hK₀,hInner⟩ := rareReturn_outgoing_registered_inner_comparison O H P hHard K ramp
    windows hStart Z Uo hZ hReg hOuter A hf hB hη hη₁ hd hJ hPlace (p := 1) zero_le_one j
  have hFactors : FactorBounds factors := F.controlsAt (cutPowerCore c) ops plan.registeredApproximation
  have hAssigned : Assigned x factors := (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  obtain ⟨q, D₀, hq, hD₀, hApply⟩ := (hFactors factors.radial (by simp)).1 p hp
  obtain ⟨K₂,hK₂,hImage⟩ := rareReturn_outgoing_registered_inner_comparison O H P hHard K ramp
    windows hStart Z Uo hZ hReg hOuter A hf hB hη hη₁ hd hJ hPlace hq j
  obtain ⟨_, _, K₁,hK₁,hRadialEstimate⟩ := rareReturn_outgoing_registered_radial_comparison
    selection rb O H P hRadial hOrders hHard plan o K ramp windows hStart Z Uo hZ hReg hOuter
    A hf hd hη hη₁ hLoss hLoss₁ hJ hPlace L β hL ⟨B₀,hB₀⟩ j
  let C₀ := 2*K₀+K₁+D₀*K₂
  refine ⟨C₀,by positivity,?_⟩
  filter_upwards [hRadialEstimate, hL.eventually hInner, hL.eventually hImage,
    hL.eventually (eventually_ge_atTop (1 : ℝ))] with n hRadialEstimate hInner hImage hOne
  intro R hR hRup w hw u
  obtain ⟨y,hy,ePre,_,hWord⟩ := hRadialEstimate R hR hRup w hw
  refine ⟨y,hy,?_⟩
  intro s v v'
  let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement).trans factors.regular)
  let r := V (E.P (Ioi d) (x.F.free s y)) + ePre s
  obtain ⟨hPre,_,e,he,heN⟩ := hWord s
  obtain ⟨a,ha,haN⟩ := (hInner hR hRup (hb n) s hw hy).1
  let vOuter : x.H.E := V v
  let vInner : x.H.E := Z.map v
  change Graph (E.power 1) (vOuter - vInner) a at ha
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨q',hq',z,hz,hzN⟩ := closing_energy_column hE (p := 0) le_rfl
    (by simpa only [zero_add] using ha)
  rw [powerZero] at hz
  have hBound : ‖q'‖ ≤ 2*(K₀/(L n)^j*‖w‖) := by
    have hN := (hz.symm ▸ hzN : ‖q'‖ ≤ 2*‖a‖).trans (mul_le_mul_of_nonneg_left haN (by norm_num))
    rw [Real.rpow_neg (zero_le_one.trans hOne), Real.rpow_natCast] at hN
    simpa only [div_eq_mul_inv] using hN
  have hPreGraph : Graph E.operator vOuter r := hPre
  have hz' : Graph E.operator vInner (r-q') := by
    simpa only [sub_sub_cancel] using graphSub hPreGraph hq'
  refine ⟨r-q',factors.radial q'+e,hz',?_,?_,?_⟩
  · have hReplace : factors.radial (r-q') + (factors.radial q'+e) = factors.radial r+e := by
      rw [map_sub]
      abel
    rw [hReplace]
    exact he
  · calc
      _ ≤ ‖q'‖ + ‖e‖ := by simpa only [factors.radial.norm_map] using norm_add_le (factors.radial q') e
      _ ≤ 2*(K₀/(L n)^j*‖w‖) + K₁/(L n)^j*‖w‖ := add_le_add hBound heN
      _ = (2*K₀+K₁)/(L n)^j*‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hD₀.le hK₂)) (by positivity)) (norm_nonneg _)
  · obtain ⟨u',hu',hu'N⟩ := (hImage hR hRup (hb n) s hw hy).2
    let zv : x.H.E := Z.map v'
    change Graph (E.power q) (V v' - zv) u' at hu'
    obtain ⟨b',hb',hb'N⟩ := closing_apply_graphControl hApply hu'
    have hWord : U v' = factors.radial (V v') := rareReturn_assigned_energy_order hAssigned v'
    rw [hWord, ← map_sub]
    refine ⟨b',hb',hb'N.trans ?_⟩
    rw [Real.rpow_neg (zero_le_one.trans hOne), Real.rpow_natCast] at hu'N
    calc
      _ ≤ D₀*(K₂*((L n)^j)⁻¹*‖w‖) := mul_le_mul_of_nonneg_left hu'N hD₀.le
      _ = (D₀*K₂)/(L n)^j*‖w‖ := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ 2*K₀+K₁)) (by positivity)) (norm_nonneg _)

end QG.Scalar.Fields
