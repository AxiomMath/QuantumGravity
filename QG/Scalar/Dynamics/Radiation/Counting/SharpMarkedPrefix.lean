import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingPrefixReplacement
import QG.Scalar.Integration.Experiments.RegisteredSquareCap

/-! Replacement of the reached prefix from square support of its actual factors. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition Witness Canonical QG.Spectral QG.Approximation
open private closing_apply_graphControl closing_energy_column
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private upper_tail_cut_weight from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredTail
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

open private outgoing_prefix_replacement from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingPrefixReplacement

variable {c : Constants}

/-- The actual emission-through-placement product fixes the square-capped
vectors on the elementary carrier before applying the regular map. -/
def RareReturnPrefixSquareFixation (F : FactorFamily (elementaryBoundary c)) (r : ℝ) : Prop :=
  ∀ v : completedHilbert.E, QG.Scalar.Integration.SquareCap (elementaryInputs c).witness r v →
    F.placement.map (F.binding.map (F.clockRotation.map.symm
      (F.occupied.map (F.emission.map v)))) = v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- On the original bounded-count first kick, replacing the selected
emission-to-placement word by the identity before the regular map
has rapid error on both graph columns, in every fixed output order.
The square fixation applies to the reached vector and its energy image. -/
theorem rareReturn_outgoing_square_prefix_replacement
    (F : FactorFamily (elementaryBoundary c))
    (A : Shear c) (S : Sectors completedHilbert)
    (hF : (elementaryInputs c).witness.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {B η d J₀ p : ℝ}
    (hB : 0 ≤ B) (hη₀ : 0 < η) (hη : η < 1/2) (hJ : 0 < J₀) (hp : 0 ≤ p)
    (hFix : RareReturnPrefixSquareFixation F J₀) (j : ℕ) :
    let X := (elementaryInputs c).witness
    let E := X.F.energy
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
  intro X E U Z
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
  let a₀ := J₀^2/c.length^2
  have ha₀ : 0 < a₀ := by
    have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
    dsimp only [a₀]
    positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    rareReturn_outgoing_prefix_input_graph (x := X) A S hF hf hη₀ d,
    rareReturn_outgoing_bounded_placement_threshold c ha₀] with L hL hInput hSquare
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
  obtain ⟨_,hLeg,hImage⟩ := hInput R hR b s hw hy
  have hFixBelow (w₀ : X.H.E) (hw₀ : RareReturnLegCap X h w₀) :
      U (J w₀) = J w₀ := by
    have hTop : E.P (Iic a) (J w₀) = J w₀ := by
      change (E.P (Iic a) * E.P (Iic a)) w₀ = E.P (Iic a) w₀
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hLow (w₁ : X.H.E)
        (hw₁ : (responseSquareObservable.spectral S).P (Iio a₀) w₁ = w₁) :
        U w₁ = w₁ := by
      apply hFix
      rw [← hw₁]
      have hs := QG.Scalar.Integration.SquareCap.spectral S hF (J := 2*J₀^2) (by positivity) w₁
      rw [show 2*J₀^2 / 2 = J₀^2 by ring, Real.sqrt_sq hJ.le] at hs
      exact hs
    exact rareReturn_outgoing_placement_fixes_square_cap S hF U hh
      (hw₀.projection measurableSet_Iic) hTop (hSquare h hhdecay) (fun u₀ => by
        apply hLow
        change (((responseSquareObservable.spectral S).P (Iio a₀)) *
          ((responseSquareObservable.spectral S).P (Iio a₀))) u₀ = _
        rw [← (responseSquareObservable.spectral S).inter _ _ measurableSet_Iio measurableSet_Iio,
          inter_self]
        rfl)
  have hV : U (J v) = J v := hFixBelow v hLeg
  have hZ' : U (J z) = J z := hFixBelow z hImage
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

end QG.Scalar.Dynamics.Radiation
