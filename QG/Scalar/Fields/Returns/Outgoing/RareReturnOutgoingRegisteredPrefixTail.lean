import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration

/-! The graph price through binding follows from fixation on the bounded
strict slice and the bounded-count energy moments on its complement. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical QG.Spectral
open QG.Approximation
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private reached_wait_tail_power from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private upper_tail_cut_weight from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredTail
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

variable {c : Constants} {x : Realized c}

private theorem outgoing_prefix_defect_of_cut_fixed (U : Unitary x.H x.H)
    (hU : GraphControl x.F.energy U) :
    ∃ q C : ℝ, 0 ≤ q ∧ 0 < C ∧ ∀ {a p : ℝ}, 0 ≤ a → 0 ≤ p →
      ∀ {v y z : x.H.E}, Graph x.F.energy.operator v y →
        Graph (x.F.energy.power (q+p)) v z →
        let J := x.F.energy.P (Iic a)
        U (J v) = J v → U (J y) = J y →
        ∃ e, Graph x.F.energy.operator (U v) (U y+e) ∧
          ‖e‖ ≤ C*(1+a)^(-p)*‖z‖ := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨r,K,hr,hK,hGraph⟩ := hU 1 zero_le_one
  let q := max 1 r
  refine ⟨q,K+1,zero_le_one.trans (le_max_left _ _),by positivity,?_⟩
  intro a p ha hp v y z hyv hz J hv hy
  let T := E.P (Ioi a)
  have hSplit (w : x.H.E) : J w + T w = w := by
    simpa only [compl_Iic] using response_projection_complement (x := x)
      (Iic a) measurableSet_Iic w
  have hLow : Graph E.operator (U (J v)) (U (J y)) := by
    rw [hv,hy]
    exact projectionGraph measurableSet_Iic freqMeas hyv
  have hHigh := projectionGraph (measurableSet_Ioi (a := a)) freqMeas hyv
  obtain ⟨w, hw, hwN⟩ := reached_wait_tail_power E hE ha hp hz
  obtain ⟨u, hu, huN⟩ := powerMono hE (le_max_right 1 r) hw
  obtain ⟨b, hb, hbN⟩ := powerMono hE (le_max_left 1 r) hw
  obtain ⟨g, hg, hgN⟩ := closing_apply_graphControl hGraph hu
  have hbEq : b = T y + T v := graphUnique hb ((powerOne E _ _).mpr hHigh)
  let e := g-U b
  have hTail : Graph E.operator (U (T v)) (U (T y)+e) := by
    apply (powerOne E _ _).mp
    convert hg using 1
    dsimp only [e]
    rw [hbEq, map_add]
    abel
  have hSum := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hLow) (graphMem.mp hTail))
  have hApply (w : x.H.E) : U (J w) + U (T w) = U w := by rw [← map_add,hSplit]
  refine ⟨e, ?_, ?_⟩
  · change Graph E.operator (U (J v) + U (T v)) (U (J y) + (U (T y)+e)) at hSum
    rwa [hApply, ← add_assoc, hApply] at hSum
  · calc
      ‖e‖ ≤ ‖g‖ + ‖U b‖ := norm_sub_le _ _
      _ ≤ K*‖w‖ + ‖w‖ := by
        rw [U.norm_map]
        exact add_le_add (hgN.trans (mul_le_mul_of_nonneg_left huN hK.le)) hbN
      _ = (K+1)*‖w‖ := by ring
      _ ≤ (K+1)*(1+a)^(-p)*‖z‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hwN (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Through the actual selected binding, the graph defect relative to
the transported original image is rapid on the bounded-count window. -/
theorem rareReturn_outgoing_selected_first_four_rapid {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : QG.Scalar.Integration.RegisteredOccupiedInputs D} (L₀ : QG.Scalar.Integration.RegisteredOpeningColumns O)
    (H : L₀.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (O.Q j w))
    (A : Shear c) (S : Sectors completedHilbert)
    (hF : (elementaryInputs c).witness.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {B η d : ℝ}
    (hB : 0 ≤ B) (hη₀ : 0 < η) (hη : η < 1/2) (hd : 0 < d) (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {R b : ℝ},
      1 ≤ R → R ≤ L^(1/100 : ℝ) → L*b^2 ≤ B → ∀ s : ℝ, ∀ {w y : completedHilbert.E},
      let X := (elementaryInputs c).witness
      let E := X.F.energy
      let u := rareReturnOutgoingFirstKickFrame A S f L b w
      E.P (Iic (R*L^η)) w = w → Graph E.operator u y →
      let v := E.P (Ioi d) (X.F.free s u)
      let z := E.P (Ioi d) (X.F.free s y)
      let F := L₀.family H P
      let U : Unitary X.H X.H := (((F.emission.map.trans F.occupied.map).trans F.clockRotation.map.symm).trans
        F.binding.map)
      ∃ e : X.H.E, Graph E.operator (U v) (U z+e) ∧ ‖e‖ ≤ K*L^(-(j : ℝ))*‖w‖ := by
  let X := (elementaryInputs c).witness
  let E := X.F.energy
  let F := L₀.family H P
  let U : Unitary X.H X.H :=
    (((F.emission.map.trans F.occupied.map).trans F.clockRotation.map.symm).trans F.binding.map)
  have hU : GraphControl E U :=
    graphControl_trans (graphControl_trans (graphControl_trans F.emission.forward
      F.occupied.forward) F.clockRotation.backward) F.binding.forward
  obtain ⟨q,K,_,hK,hBound⟩ := outgoing_prefix_defect_of_cut_fixed (x := X) U hU
  let p : ℝ := 32*j
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (q+p)
  obtain ⟨C₀,hC₀,hMom⟩ := rareReturn_outgoing_capped_frame_moments (x := X) A S hF hf hB hη m
  have hE := (freeOrbit X.F c.quantum).positive
  have hm₀ := reached_prefix_mass_pos (c := c)
  refine ⟨K*c.mass^(-p)*C₀,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    rareReturn_outgoing_prefix_input_graph (x := X) A S hF hf hη₀ d,
    rareReturn_outgoing_bounded_prefix_thresholds c hd] with L hL hInput hSmall
  intro R b hR hRup hb s w y X' E' u hw hy v z F' U'
  let a := c.mass*L^(1/32 : ℝ)
  let h := R*L^η/L
  let J := E.P (Iic a)
  have hL₀ := zero_lt_one.trans_le hL
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  have hhdecay : h ≤ L^(-1/4 : ℝ) := calc
    _ ≤ L^(1/100 : ℝ)*L^η/L := by dsimp only [h]; gcongr
    _ = L^(1/100+η-1 : ℝ) := by
      rw [← Real.rpow_add hL₀]
      conv_lhs => arg 2; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL₀]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  obtain ⟨hMass,hFloor,hProduct⟩ := hSmall h hhdecay
  obtain ⟨hv,hLeg,hLegImage⟩ := hInput R hR b s hw hy
  have hId {T : Set ℝ} (hT : MeasurableSet T) (w : X.H.E) :
      E.P T (E.P T w) = E.P T w := by
    change (E.P T * E.P T) w = E.P T w
    rw [← E.inter _ _ hT hT, inter_self]
  have hStrict (w : X.H.E) : E.P (Ioi d) (J (E.P (Ioi d) w)) = J (E.P (Ioi d) w) := by
    have hComm : E.P (Ioi d) * J = J * E.P (Ioi d) := by
      dsimp only [J]
      rw [← E.inter _ _ measurableSet_Ioi measurableSet_Iic,
        ← E.inter _ _ measurableSet_Iic measurableSet_Ioi, inter_comm]
    have he := DFunLike.congr_fun hComm (E.P (Ioi d) w)
    exact he.trans (congrArg J (hId measurableSet_Ioi w))
  have hFix (w : X.H.E) (hw : RareReturnLegCap X h (E.P (Ioi d) w)) :
      U (J (E.P (Ioi d) w)) = J (E.P (Ioi d) w) :=
    rareReturn_outgoing_selected_first_four_fixed L₀ H P hHard hh
      (hw.projection measurableSet_Iic) hMass hFloor (hStrict w)
      (hId measurableSet_Iic (E.P (Ioi d) w)) hProduct
  obtain ⟨g,hg,hgN⟩ := hMom hL hR hRup hb hw
  obtain ⟨g₁,hg₁,hg₁N⟩ := powerMono hE hm hg
  let g₂ := X.F.free s g₁
  obtain ⟨hg₂,hg₂N⟩ := response_free_energyGraph (q+p) s hg₁
  have hgv := projectionGraph (measurableSet_Ioi (a := d)) (powerMeas (q+p)) hg₂
  have hgn : ‖E.P (Ioi d) g₂‖ ≤ C₀*‖w‖ :=
    (response_projection_contract E measurableSet_Ioi _).trans
      (hg₂N.le.trans (hg₁N.trans hgN))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  obtain ⟨e,he,heN⟩ := hBound ha hp hv hgv (hFix _ hLeg) (hFix _ hLegImage)
  refine ⟨e,he,heN.trans ?_⟩
  calc
    _ ≤ K*(c.mass^(-p)*L^(-(j : ℝ)))*(C₀*‖w‖) := by
      gcongr
      exact upper_tail_cut_weight c j hL
    _ = _ := by ring

end QG.Scalar.Fields
