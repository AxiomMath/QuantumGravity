import QG.Scalar.Dynamics.Radiation.Counting.SharpMarkedInner
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredHighWait

/-! The signed high-wait comparison on the actual square-fixed registration. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration
open private closing_clock_free_graph_orbit closing_clock_free_continuous
  closing_clock_carry_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private closing_energy_column closing_apply_graphControl
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private outgoing_generator_moment outgoing_carried_small_graph outgoing_high_free_commutes
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredHighWait
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {collision : CollisionData}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the actual bounded-count first kick, the radial part of the
signed outgoing free-energy graph has arbitrary inverse-scale order.
The comparison is against the exact generator image before the radial
map. The pre-radial error is selected continuously in the signed free
date and carries a uniform Hilbert bound. -/
theorem rareReturn_outgoing_square_radial_comparison
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c))
    (hRadial : F.radial = factor selection.core rb)
    (hOrders : QG.Scalar.Integration.RegisteredProductOrders F)
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hStart : 25 ≤ windows.d) (Z : FactorMap (elementaryBoundary c))
    (Uo : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hReg : F.regular.map = Z.map.trans Uo)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Uo z = z)
    (A : Shear c) {f : Amp} (hf : Annular f) {d η loss J₀ : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hJ : 0 < J₀) (hPrefix : RareReturnPrefixSquareFixation F J₀)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β) :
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
  intro ops x factors E V U j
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
  obtain ⟨C₂,hC₂,hFit⟩ := rareReturn_outgoing_square_fit_leakage F plan ops radial
    K ramp windows hStart Z Uo hZ hReg hOuter A hf hB hη hη₁ hJ (d := d) hPrefix hδ.le hδ' (j+1)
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary generator of the literal installed outgoing column is the
radial transport of the exact inner-rotation generator image up to every
inverse-scale order, uniformly through the entire signed free orbit. The original input generator image also transfers
through the radial factor with rapid error at the requested order. -/
theorem rareReturn_outgoing_square_inner_radial
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c))
    (hRadial : F.radial = factor selection.core rb)
    (hOrders : QG.Scalar.Integration.RegisteredProductOrders F)
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hStart : 25 ≤ windows.d) (Z : FactorMap (elementaryBoundary c))
    (Uo : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hReg : F.regular.map = Z.map.trans Uo)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Uo z = z)
    (A : Shear c) {f : Amp} (hf : Annular f) {d η loss J₀ : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hJ : 0 < J₀) (hPrefix : RareReturnPrefixSquareFixation F J₀)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β)
    {p : ℝ} (hp : 0 ≤ p) :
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
  intro ops x factors E U j
  obtain ⟨B₀,hB₀⟩ := hβ
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (n : ℕ) : L n*(β n)^2 ≤ B := (hB₀ n).trans (le_max_left _ _)
  obtain ⟨K₀,hK₀,hInner⟩ := rareReturn_outgoing_square_inner_comparison F K ramp
    windows hStart Z Uo hZ hReg hOuter A hf hB hη hη₁ hJ (d := d) hPrefix (p := 1) zero_le_one j
  have hFactors : FactorBounds factors := F.controlsAt (cutPowerCore c) ops plan.registeredApproximation
  have hAssigned : Assigned x factors := (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  obtain ⟨q, D₀, hq, hD₀, hApply⟩ := (hFactors factors.radial (by simp)).1 p hp
  obtain ⟨K₂,hK₂,hImage⟩ := rareReturn_outgoing_square_inner_comparison F K ramp
    windows hStart Z Uo hZ hReg hOuter A hf hB hη hη₁ hJ (d := d) hPrefix hq j
  obtain ⟨_, _, K₁,hK₁,hRadialEstimate⟩ := rareReturn_outgoing_square_radial_comparison
    selection rb F hRadial hOrders plan o K ramp windows hStart Z Uo hZ hReg hOuter
    A hf hd hη hη₁ hLoss hLoss₁ hJ hPrefix L β hL ⟨B₀,hB₀⟩ j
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the high part of the first-kick column, the exact inner-colour
commutator, carried by the original radial factor, supplies the signed
Duhamel source. The comparison error has arbitrary inverse-scale
order after the remaining free flight and inverse dilation. -/
theorem rareReturn_outgoing_marked_high_wait
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c))
    (hRadial : F.radial = factor selection.core rb)
    (hOrders : QG.Scalar.Integration.RegisteredProductOrders F)
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hStart : 25 ≤ windows.d) (Z : FactorMap (elementaryBoundary c))
    (Uo : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hReg : F.regular.map = Z.map.trans Uo)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Uo z = z)
    (A : Shear c) {f : Amp} (hf : Annular f) {d η loss J₀ : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2) (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (hJ : 0 < J₀) (hPrefix : RareReturnPrefixSquareFixation F J₀)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β) (m₀ : ℕ) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let E := x.F.energy
    let U := x.J.trans x.energyMap
    let Z₀ : Unitary x.H x.H := Z.map
    ∀ j : ℕ, ∃ K₀ ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
      E.P (Iic (R*(L n)^η)) w = w → ∀ T : ℝ,
      let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n) w
      let v := E.P (Ioi d) u
      let t := L n*T
      let D := (x.F.scaling (L n)).symm
      ∃ y : x.H.E, Graph E.operator v y ∧ ∃ z : ℝ → x.H.E,
        Continuous z ∧ (∀ σ, Graph E.operator (Z.map (x.F.free (t*σ) v)) (z σ)) ∧
        let source (σ : ℝ) := D (x.F.free (t-t*σ)
          (factors.radial (z σ - Z₀ (x.F.free (t*σ) y))))
        Continuous source ∧
        E.graphBound m₀ (D (x.F.free t (U v) - U (x.F.free t v)) -
          ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ))
          ((|T|/c.hbar)*(K₀/(L n)^j*‖w‖)) := by
  intro ops x factors E U Z₀ j
  obtain ⟨B₀,hB₀⟩ := hβ
  let BC := max B₀ 0
  have hBC : 0 ≤ BC := le_max_right _ _
  have hCount (n : ℕ) : L n*(β n)^2 ≤ BC := (hB₀ n).trans (le_max_left _ _)
  let q : ℕ := j+2*m₀+1
  have hFactors : FactorBounds factors := F.controlsAt (cutPowerCore c) ops plan.registeredApproximation
  have hAssigned : Assigned x factors := (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  have hU := hAssigned.2.2.2.1
  obtain ⟨kU, K₁, hK₁, hMomentU⟩ := outgoing_generator_moment (x := x) hU
    (U := U) (identityControl E) q (Nat.cast_nonneg q)
  obtain ⟨kZ, K₂, hK₂, hMomentZ⟩ := outgoing_generator_moment (x := x)
    Z.forward (hFactors factors.radial (by simp)).1 q (Nat.cast_nonneg q)
  obtain ⟨K₀,hK₀,hInner⟩ := rareReturn_outgoing_square_inner_radial selection rb F
    hRadial hOrders plan o K ramp windows hStart Z Uo hZ hReg hOuter
    A hf hd hη hη₁ hLoss hLoss₁ hJ hPrefix L β hL ⟨B₀,hB₀⟩ (Nat.cast_nonneg q) q
  obtain ⟨k,hOrbit⟩ := closing_clock_free_graph_orbit (x := x) Z.map Z.forward
  let k₀ := max k (max kU kZ)
  have hk : (k : ℝ) ≤ k₀ := by exact_mod_cast (le_max_left k (max kU kZ))
  have hkU : (kU : ℝ) ≤ k₀ := by
    exact_mod_cast ((le_max_left kU kZ).trans (le_max_right k (max kU kZ)))
  have hkZ : (kZ : ℝ) ≤ k₀ := by
    exact_mod_cast ((le_max_right kU kZ).trans (le_max_right k (max kU kZ)))
  obtain ⟨K₃,hK₃,hMom⟩ := rareReturn_outgoing_capped_frame_moments (x := x) A
    completedSectors rfl hf hBC hη₁ k₀
  let K := (K₁+K₂)*K₃
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2*K₀+(K+K₀),by positivity,?_⟩
  filter_upwards [hInner, hL.eventually (eventually_ge_atTop (1 : ℝ))] with n hInner hOne
  intro R hR hRup w hw T u v t D
  have hL₀ := zero_lt_one.trans_le hOne
  obtain ⟨y₀,hy₀,hGraph⟩ := hInner R hR hRup w hw
  obtain ⟨z₀,hz₀,hz₀N⟩ := hMom hOne hR hRup (hCount n) hw
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨zk,hzk,_⟩ := powerMono hE hk hz₀
  have hDomain : Graph (E.power k) v (E.P (Ioi d) zk) :=
    projectionGraph measurableSet_Ioi (powerMeas _) hzk
  obtain ⟨z,hz,hzGraph⟩ := hOrbit t hDomain
  let y := E.P (Ioi d) y₀
  have hy : Graph E.operator v y := projectionGraph measurableSet_Ioi freqMeas hy₀
  refine ⟨y,hy,z,hz,hzGraph,?_⟩
  intro source
  let trial (σ : ℝ) := x.energyMap.symm (factors.radial (z σ - Z₀ (x.F.free (t*σ) y)))
  have hTrial : Continuous trial := by
    have hFree := (closing_clock_free_continuous y).comp
      (show Continuous (fun σ : ℝ => t*σ) by fun_prop)
    exact x.energyMap.symm.continuous.comp
      (factors.radial.continuous.comp (hz.sub (Z₀.continuous.comp hFree)))
  have hSource : Continuous source := by
    simpa only [source,trial,LinearIsometryEquiv.apply_symm_apply] using
      closing_clock_carry_continuous (L n) t hTrial
  let M := (2*K₀+(K+K₀))/(L n)^(j+1)*‖w‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hGap (σ : ℝ) (_ : σ ∈ Icc (0 : ℝ) 1) : ∃ e : x.H.E,
      Graph x.D.energy.operator (x.J (x.F.free (t*σ) v))
        (x.J (x.F.free (t*σ) y) + trial σ + e) ∧
      E.graphBound m₀ ((1 : Op x.H) (D (x.F.free (t-t*σ) (x.energyMap e)))) M := by
    obtain ⟨z',e,hz',he,heN,hImage⟩ := hGraph (t*σ)
    have hV : E.P (Ioi d) (x.F.free (t*σ) u) = x.F.free (t*σ) v :=
      outgoing_high_free_commutes d (t*σ) u
    change Graph E.operator (Z.map (E.P (Ioi d) (x.F.free (t*σ) u))) z' at hz'
    change Graph E.operator (U (E.P (Ioi d) (x.F.free (t*σ) u))) (factors.radial z' + e) at he
    have hY := outgoing_high_free_commutes d (t*σ) y₀
    rw [hV] at hz' he
    rw [graphUnique hz' (hzGraph σ)] at he
    let r := U (x.F.free (t*σ) y) - factors.radial (Z₀ (x.F.free (t*σ) y))
    change E.graphBound q (U (E.P (Ioi d) (x.F.free (t*σ) y₀)) -
      factors.radial (Z₀ (E.P (Ioi d) (x.F.free (t*σ) y₀)))) _ at hImage
    rw [hY] at hImage
    obtain ⟨bR,hbR,hbRN⟩ := hImage
    have hbR' : Graph (E.power q) r bR := hbR
    refine ⟨x.energyMap.symm (e-r), ?_, ?_⟩
    · apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
      have heq : x.energyMap (x.J (x.F.free (t*σ) y) + trial σ + x.energyMap.symm (e-r)) =
          factors.radial (z σ) + e := by
        simp only [trial, r, U, LinearIsometryEquiv.trans_apply, map_add, map_sub,
          LinearIsometryEquiv.apply_symm_apply]
        abel
      rw [heq]
      exact he
    · have hvk := projectionGraph (s := Ioi d) measurableSet_Ioi (powerMeas k₀)
        (response_free_energyGraph k₀ (t*σ) hz₀).1
      rw [hV] at hvk
      have hvkN : ‖E.P (Ioi d) (x.F.free (t*σ) z₀)‖ ≤ K₃*‖w‖ :=
        (response_projection_contract E measurableSet_Ioi _).trans
          ((QG.Scalar.Scattering.free_norm _ _).le.trans hz₀N)
      obtain ⟨aU, haU, haUN⟩ := powerMono hE hkU hvk
      obtain ⟨aZ, haZ, haZN⟩ := powerMono hE hkZ hvk
      obtain ⟨bU, hbU, hbUN⟩ := hMomentU haU he
      change Graph (E.power q) (factors.radial (z σ) + e) bU at hbU
      obtain ⟨bZ, hbZ, hbZN⟩ := hMomentZ haZ (hzGraph σ)
      have hHighE : E.graphBound q e (K*‖w‖) := by
        refine ⟨bU-bZ, ?_, ?_⟩
        · have heq : factors.radial (z σ) + e - factors.radial (z σ) = e := by abel
          have hSub := graphSub hbU hbZ
          change Graph (E.power q) (factors.radial (z σ) + e - factors.radial (z σ)) (bU-bZ) at hSub
          rwa [heq] at hSub
        · calc
            _ ≤ ‖bU‖ + ‖bZ‖ := norm_sub_le _ _
            _ ≤ K₁*(K₃*‖w‖) + K₂*(K₃*‖w‖) := add_le_add
              (hbUN.trans (mul_le_mul_of_nonneg_left (haUN.trans hvkN) hK₁))
              (hbZN.trans (mul_le_mul_of_nonneg_left (haZN.trans hvkN) hK₂))
            _ = _ := by dsimp only [K]; ring
      have hImageBound : K₀/(L n)^q*‖w‖ ≤ K₀*‖w‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact div_le_self hK₀ (one_le_pow₀ hOne)
      have hHigh : E.graphBound q (e-r) ((K+K₀)*‖w‖) := by
        obtain ⟨b, hb, hbN⟩ := hHighE
        refine ⟨b-bR,graphSub hb hbR',(norm_sub_le _ _).trans ?_⟩
        rw [add_mul]
        exact add_le_add hbN (hbRN.trans hImageBound)
      obtain ⟨r₀,hr₀,hr₀N⟩ := powerMono hE (Nat.cast_nonneg q) hbR'
      rw [powerZero] at hr₀
      have hSmall : ‖e-r‖ ≤ (2*K₀)/(L n)^q*‖w‖ := calc
        _ ≤ ‖e‖+‖r‖ := norm_sub_le _ _
        _ ≤ K₀/(L n)^q*‖w‖ + K₀/(L n)^q*‖w‖ :=
          add_le_add heN (hr₀.symm ▸ hr₀N.trans hbRN)
        _ = _ := by ring
      change E.graphBound m₀ (D (x.F.free (t-t*σ) (x.energyMap (x.energyMap.symm (e-r))))) M
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact outgoing_carried_small_graph completedSectors rfl hOne m₀ j hSmall hHigh _
  have hCarrySource : (fun σ => D (x.F.free (t-t*σ) (x.energyMap (trial σ)))) = source := by
    funext σ
    simp only [source,trial,LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨a,ha,haN⟩ := rareReturn_closing_wait_installed_graph E (L n) t m₀ hy 1 hM trial
    (hCarrySource.symm ▸ hSource) hGap
  change Graph (E.power m₀)
    (D (x.F.free t (U v) - U (x.F.free t v)) -
      ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • D (x.F.free (t-t*σ)
        (x.energyMap (trial σ))))) a at ha
  simp_rw [show ∀ σ, D (x.F.free (t-t*σ) (x.energyMap (trial σ))) = source σ from
    congrFun hCarrySource] at ha
  refine ⟨hSource, ?_⟩
  refine ⟨a, ha, haN.trans_eq ?_⟩
  dsimp only [t,M]
  rw [abs_mul, abs_of_pos hL₀, pow_succ]
  field_simp

end QG.Scalar.Dynamics.Radiation
