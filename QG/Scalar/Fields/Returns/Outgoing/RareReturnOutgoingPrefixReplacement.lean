import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPlacement

/-! Replacement of the reached five-factor prefix before the regular map. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Witness Canonical QG.Spectral QG.Approximation
open private closing_apply_graphControl closing_energy_column
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private reached_wait_tail_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private upper_tail_cut_weight from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredTail
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c}

private theorem outgoing_prefix_replacement (U Z : Unitary x.H x.H)
    (hU : GraphControl x.F.energy U) (hZ : GraphControl x.F.energy Z)
    {p : ℝ} (hp : 0 ≤ p) :
    ∃ q C : ℝ, 0 ≤ q ∧ 0 ≤ C ∧ ∀ {a m : ℝ}, 0 ≤ a → 0 ≤ m →
      ∀ {v y : x.H.E}, Graph (x.F.energy.power (q+m)) v y →
      U (x.F.energy.P (Iic a) v) = x.F.energy.P (Iic a) v →
      x.F.energy.graphBound p (Z (U v) - Z v) (C * (1+a)^(-m) * ‖y‖) := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨q₁, C₁, hq₁, hC₁, h₁⟩ := graphControl_trans hU hZ p hp
  obtain ⟨q₂, C₂, hq₂, hC₂, h₂⟩ := hZ p hp
  let q := max q₁ q₂
  refine ⟨q, C₁+C₂, hq₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro a m ha hm v y hy hFix
  let T := E.P (Ioi a)
  have hEq : Z (U v) - Z v = Z (U (T v)) - Z (T v) := by
    have hSplit := response_projection_complement (x := x) (Iic a) measurableSet_Iic v
    rw [compl_Iic] at hSplit
    conv_lhs => rw [← hSplit, U.map_add, hFix, Z.map_add, Z.map_add]
    abel
  obtain ⟨z, hz, hzN⟩ := reached_wait_tail_power E hE ha hm hy
  obtain ⟨z₁, hz₁, hz₁N⟩ := powerMono hE (le_max_left q₁ q₂) hz
  obtain ⟨z₂, hz₂, hz₂N⟩ := powerMono hE (le_max_right q₁ q₂) hz
  obtain ⟨u, hu, huN⟩ := closing_apply_graphControl h₁ hz₁
  obtain ⟨w, hw, hwN⟩ := closing_apply_graphControl h₂ hz₂
  rw [hEq]
  refine ⟨u-w, graphSub hu hw, (norm_sub_le _ _).trans ?_⟩
  calc
    _ ≤ C₁*‖z‖ + C₂*‖z‖ := add_le_add
      (huN.trans (mul_le_mul_of_nonneg_left hz₁N hC₁.le))
      (hwN.trans (mul_le_mul_of_nonneg_left hz₂N hC₂.le))
    _ = (C₁+C₂)*‖z‖ := by ring
    _ ≤ (C₁+C₂)*(1+a)^(-m)*‖y‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hzN (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- On the original bounded-count first kick, replacing the selected
emission-to-placement word by the identity before the regular map
has rapid error on both graph columns, in every fixed output order.
The physical placement enclosure is the same one on both columns. -/
theorem rareReturn_outgoing_selected_prefix_replacement {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : QG.Scalar.Integration.RegisteredOccupiedInputs D} (L₀ : QG.Scalar.Integration.RegisteredOpeningColumns O)
    (H : L₀.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (O.Q j w))
    (A : Shear c) (S : Sectors completedHilbert)
    (hF : (elementaryInputs c).witness.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {B η d J₀ p : ℝ}
    (hB : 0 ≤ B) (hη₀ : 0 < η) (hη : η < 1/2) (hd : 0 < d) (hJ : 0 < J₀) (hp : 0 ≤ p)
    (hPlace : RareReturnRegisteredPlacementEnclosure P S J₀) (j : ℕ) :
    let X := (elementaryInputs c).witness
    let E := X.F.energy
    let F := L₀.family H P
    let U : Unitary X.H X.H := ((((F.emission.map.trans F.occupied.map).trans F.clockRotation.map.symm).trans
      F.binding.map).trans F.placement.map)
    let Z : Unitary X.H X.H := F.regular.map
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {R b : ℝ},
      1 ≤ R → R ≤ L^(1/100 : ℝ) → L*b^2 ≤ B → ∀ s : ℝ, ∀ {w y : X.H.E},
      let u := rareReturnOutgoingFirstKickFrame A S f L b w
      E.P (Iic (R*L^η)) w = w → Graph E.operator u y →
      let v := E.P (Ioi d) (X.F.free s u)
      let z := E.P (Ioi d) (X.F.free s y)
      E.graphBound p (Z (U v) - Z v) (K*L^(-(j : ℝ))*‖w‖) ∧
      E.graphBound p (Z (U z) - Z z) (K*L^(-(j : ℝ))*‖w‖) := by
  intro X E F U Z
  have hU : GraphControl E U :=
    graphControl_trans (graphControl_trans (graphControl_trans (graphControl_trans
      F.emission.forward F.occupied.forward) F.clockRotation.backward) F.binding.forward)
      F.placement.forward
  have hZ : GraphControl E Z := F.regular.forward
  obtain ⟨q,K,hq,hK,hReplace⟩ := outgoing_prefix_replacement U Z hU hZ hp
  let m : ℝ := 32*j
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge (q+m+1)
  obtain ⟨C₀,hC₀,hMom⟩ := rareReturn_outgoing_capped_frame_moments (x := X) A S hF hf hB hη k
  have hE := (freeOrbit X.F c.quantum).positive
  have hMass₀ : 0 < c.mass := reached_prefix_mass_pos
  refine ⟨K*c.mass^(-m)*(2*C₀),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    rareReturn_outgoing_prefix_input_graph (x := X) A S hF hf hη₀ d,
    rareReturn_outgoing_bounded_prefix_thresholds c hd,
    rareReturn_outgoing_bounded_placement_threshold c hJ] with L hL hInput hSmall hSquare
  intro R b hR hRup hb s w y u hw hy v z
  let a := c.mass*L^(1/32 : ℝ)
  let h := R*L^η/L
  let J := E.P (Iic a)
  have hL₀ := zero_lt_one.trans_le hL
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hhdecay : h ≤ L^(-1/4 : ℝ) := calc
    _ ≤ L^(1/100 : ℝ)*L^η/L := by dsimp only [h]; gcongr
    _ = L^(1/100+η-1 : ℝ) := by
      rw [← Real.rpow_add hL₀]
      conv_lhs => arg 2; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL₀]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  obtain ⟨hMass,hFloor,hProduct⟩ := hSmall h hhdecay
  obtain ⟨hGraph,hLeg,_⟩ := hInput R hR b s hw hy
  obtain ⟨hv, hz, _⟩ := rareReturn_outgoing_selected_first_five_bounded_graph L₀ H P hHard S hF
    hPlace hh hMass hFloor hProduct (hSquare h hhdecay) hLeg hGraph
  have hCut (w : X.H.E) : E.P (Iic a ∩ Ioi d) (E.P (Ioi d) w) = J (E.P (Ioi d) w) := by
    rw [E.inter _ _ measurableSet_Iic measurableSet_Ioi]
    change J ((E.P (Ioi d) * E.P (Ioi d)) w) = _
    rw [← E.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]
  have hV : U (J v) = J v := by
    change U (E.P (Iic a ∩ Ioi d) v) = E.P (Iic a ∩ Ioi d) v at hv
    simpa only [v, hCut] using hv
  have hZ' : U (J z) = J z := by
    change U (E.P (Iic a ∩ Ioi d) z) = E.P (Iic a ∩ Ioi d) z at hz
    simpa only [z, hCut] using hz
  obtain ⟨g,hg,hgN⟩ := hMom hL hR hRup hb hw
  obtain ⟨g₁,hg₁,hg₁N⟩ := powerMono hE hk hg
  have hFirst : q+m ≤ q+m+1 := by linarith
  obtain ⟨g₂,hg₂,hg₂N⟩ := powerMono hE hFirst hg₁
  obtain ⟨y',hy',gy,hgy,hgyN⟩ := closing_energy_column hE (show 0 ≤ q+m by positivity) hg₁
  rw [graphUnique hy' hy] at hgy
  have hTransfer {v₀ z₀ : X.H.E} (hGraph : Graph (E.power (q+m)) v₀ z₀)
      (hNorm : ‖z₀‖ ≤ (2*C₀)*‖w‖) (hFix : U (J (E.P (Ioi d) (X.F.free s v₀))) =
        J (E.P (Ioi d) (X.F.free s v₀))) :
      E.graphBound p (Z (U (E.P (Ioi d) (X.F.free s v₀))) - Z (E.P (Ioi d) (X.F.free s v₀)))
        (K*c.mass^(-m)*(2*C₀)*L^(-(j : ℝ))*‖w‖) := by
    obtain ⟨hFly,hFlyN⟩ := response_free_energyGraph (q+m) s hGraph
    have hCut := projectionGraph (measurableSet_Ioi (a := d)) (powerMeas (q+m)) hFly
    obtain ⟨r,hr,hrN⟩ := hReplace ha hm hCut hFix
    have hPrice : ‖E.P (Ioi d) (X.F.free s z₀)‖ ≤ (2*C₀)*‖w‖ :=
      (response_projection_contract E measurableSet_Ioi _).trans (hFlyN.le.trans hNorm)
    refine ⟨r,hr,hrN.trans ?_⟩
    calc
      _ ≤ K*(c.mass^(-m)*L^(-(j : ℝ)))*((2*C₀)*‖w‖) := by
        apply mul_le_mul
          (mul_le_mul_of_nonneg_left (upper_tail_cut_weight c j hL) hK)
          hPrice (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨hTransfer hg₂ (hg₂N.trans (hg₁N.trans (hgN.trans ?_))) hV,
    hTransfer hgy (hgyN.trans ?_) hZ'⟩
  · linarith [mul_nonneg hC₀ (norm_nonneg w)]
  · calc
      _ ≤ 2*(C₀*‖w‖) := mul_le_mul_of_nonneg_left (hg₁N.trans hgN) (by norm_num)
      _ = _ := by ring

end QG.Scalar.Fields
