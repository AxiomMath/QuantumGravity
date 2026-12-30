import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingOuterComparison
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredFitLeakage
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic

/-! The full pre-radial product and its inner two-colour comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation
open private closing_apply_graphControl closing_energy_column
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic

variable {c : Constants}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the literal signed high part of the reached first kick, replacement
of the entire pre-radial product by its inner two-colour map is rapid in
every fixed ordinary energy graph on both the vector and its generator
image. The same registration supplies the placement enclosure, lower
factors and regular splitting. -/
theorem rareReturn_outgoing_registered_inner_comparison
    {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {I : QG.Scalar.Integration.RegisteredOccupiedInputs D} (O : QG.Scalar.Integration.RegisteredOpeningColumns I)
    (H : O.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (I.Q j w))
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hStart : 25 ≤ windows.d) (Z : FactorMap (elementaryBoundary c))
    (U : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hRegular : (O.family H P).regular.map = Z.map.trans U)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) → U z = z)
    (A : Shear c) {f : Amp} (hf : Annular f) {B₀ η d J₀ p : ℝ}
    (hB : 0 ≤ B₀) (hη₀ : 0 < η) (hη : η < 1/2) (hd : 0 < d)
    (hJ : 0 < J₀) (hPlace : RareReturnRegisteredPlacementEnclosure P completedSectors J₀)
    (hp : 0 ≤ p) (j : ℕ) :
    let X := (elementaryInputs c).witness
    let E := X.F.energy
    let F := O.family H P
    let V := (((((F.emission.map.trans F.occupied.map).trans F.clockRotation.map.symm).trans
      F.binding.map).trans F.placement.map).trans F.regular.map)
    ∃ C₀ ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {R b : ℝ},
      1 ≤ R → R ≤ L^(1/100 : ℝ) → L*b^2 ≤ B₀ → ∀ s : ℝ, ∀ {w y : X.H.E},
      let u := rareReturnOutgoingFirstKickFrame A completedSectors f L b w
      E.P (Iic (R*L^η)) w = w → Graph E.operator u y →
      let v := E.P (Ioi d) (X.F.free s u)
      let v' := E.P (Ioi d) (X.F.free s y)
      E.graphBound p (V v - Z.map v) (C₀*L^(-(j : ℝ))*‖w‖) ∧
      E.graphBound p (V v' - Z.map v') (C₀*L^(-(j : ℝ))*‖w‖) := by
  intro X E F V
  have hU : GraphControl E U := by
    have hEq : Z.map.symm.trans F.regular.map = U := by
      rw [hRegular]
      ext v
      change U (Z.map (Z.map.symm v)) = U v
      rw [Z.map.apply_symm_apply]
    rw [← hEq]
    exact graphControl_trans Z.backward F.regular.forward
  obtain ⟨q,K₁,hq,hK₁,hOuterReplace⟩ := rareReturn_outgoing_outer_graph_replacement (x := X)
    K ramp windows hStart completedSectors rfl Z.map U hZ hU (fun ha v hv => hOuter ha v hv) hp j
  obtain ⟨m,K₂,hm,hK₂,hMap⟩ := Z.forward (q+32*j) (by linarith [Nat.cast_nonneg (α := ℝ) j, hq])
  obtain ⟨k,hk⟩ := exists_nat_ge (m+1)
  obtain ⟨K₃,hK₃,hMom⟩ := rareReturn_outgoing_capped_frame_moments (x := X) A completedSectors
    rfl hf hB hη k
  obtain ⟨K₄,hK₄,hReplace⟩ := rareReturn_outgoing_selected_prefix_replacement O H P hHard A
    completedSectors rfl hf hB hη₀ hη hd hJ hp hPlace j
  let g (L : ℝ) := L^(-(1/12) : ℝ)
  have hg : Tendsto g atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/12)
  refine ⟨K₄+K₁*(K₂*(2*K₃)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hOuterReplace, hReplace,
    rareReturn_outgoing_prefix_input_graph (x := X) A completedSectors rfl hf hη₀ d,
    hg.eventually_le_const c.quantum] with L hL hOuterReplace hReplace hInput hSmall
  intro R b hR hRup hb s w y u hw hy v v'
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨_,hCap,hCapImage⟩ := hInput R hR b s hw hy
  have hCap₀ : R*L^η/L ≤ c.hbar*(1/L^(1/4 : ℝ)) := by
    calc
      _ ≤ L^(1/100 : ℝ)*L^η/L := by gcongr
      _ = L^(1/100+η-1 : ℝ) := by
        rw [← Real.rpow_add hL₀]
        conv_lhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hL₀]
      _ ≤ L^(-(1/3) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = g L * L^(-(1/4) : ℝ) := by dsimp only [g]; rw [← Real.rpow_add hL₀]; norm_num
      _ ≤ c.hbar*(1/L^(1/4 : ℝ)) := by
        simp only [one_div, Real.rpow_neg hL₀.le]
        exact mul_le_mul_of_nonneg_right hSmall (inv_nonneg.mpr (Real.rpow_nonneg hL₀.le _))
  have hSupport {v₀ : X.H.E} (hLeg : RareReturnLegCap X (R*L^η/L) v₀) (n : ℕ) :
      ∀ᵐ a ∂volume, (∃ i : Fin n, 1/L^(1/4 : ℝ) < ‖a i‖) →
        completedSectors.wave n v₀ a = 0 := by
    filter_upwards [hLeg n] with a ha ha'
    obtain ⟨i,hi⟩ := ha'
    exact ha ⟨i, hCap₀.trans_lt (mul_lt_mul_of_pos_left hi c.quantum)⟩
  have hE := (freeOrbit X.F c.quantum).positive
  obtain ⟨z,hz,hzN⟩ := hMom hL hR hRup hb hw
  obtain ⟨zk,hzk,hzkN⟩ := powerMono hE hk hz
  obtain ⟨zu,hzu,hzuN⟩ := powerMono hE (show m ≤ m+1 by linarith) hzk
  obtain ⟨y',hy',zy,hzy,hzyN⟩ := closing_energy_column hE hm hzk
  rw [graphUnique hy' hy] at hzy
  have hTransfer {u₀ a₀ : X.H.E} (hGraph : Graph (E.power m) u₀ a₀)
      (hNorm : ‖a₀‖ ≤ (2*K₃)*‖w‖)
      (hLeg : RareReturnLegCap X (R*L^η/L) (E.P (Ioi d) (X.F.free s u₀)))
      (hPrefix : E.graphBound p (V (E.P (Ioi d) (X.F.free s u₀)) -
        F.regular.map (E.P (Ioi d) (X.F.free s u₀))) (K₄*L^(-(j : ℝ))*‖w‖)) :
      E.graphBound p (V (E.P (Ioi d) (X.F.free s u₀)) -
        Z.map (E.P (Ioi d) (X.F.free s u₀))) ((K₄+K₁*(K₂*(2*K₃)))*L^(-(j : ℝ))*‖w‖) := by
    obtain ⟨hFree,hFreeN⟩ := response_free_energyGraph m s hGraph
    obtain ⟨zZ,hzZ,hzZN⟩ := closing_apply_graphControl hMap
      (projectionGraph (measurableSet_Ioi (a := d)) (powerMeas m) hFree)
    have hZBound : ‖zZ‖ ≤ K₂*((2*K₃)*‖w‖) := hzZN.trans (mul_le_mul_of_nonneg_left
      ((response_projection_contract E measurableSet_Ioi _).trans (hFreeN.le.trans hNorm)) hK₂.le)
    obtain ⟨yO,hyO,hyON⟩ := hOuterReplace (hSupport hLeg) hzZ
    let v₀ := E.P (Ioi d) (X.F.free s u₀)
    let zr : X.H.E := Z.map v₀
    let zo : X.H.E := U zr
    have hOuterPrice : E.graphBound p (zo - zr)
        ((K₁*(K₂*(2*K₃)))*L^(-(j : ℝ))*‖w‖) := by
      refine ⟨yO,hyO,hyON.trans ?_⟩
      calc
        _ ≤ K₁*L^(-(j : ℝ))*(K₂*((2*K₃)*‖w‖)) :=
          mul_le_mul_of_nonneg_left hZBound (by positivity)
        _ = _ := by ring
    change E.graphBound p (V v₀ - F.regular.map v₀) _ at hPrefix
    rw [hRegular] at hPrefix
    let vv : X.H.E := V v₀
    have hPrefix' : E.graphBound p (vv - zo) _ := hPrefix
    have hSum := outgoing_graph_add E hPrefix' hOuterPrice
    simpa only [sub_add_sub_cancel, add_mul] using hSum
  obtain ⟨hReplaceV,hReplaceY⟩ := hReplace hR hRup hb s hw hy
  refine ⟨hTransfer hzu (hzuN.trans (hzkN.trans (hzN.trans ?_))) hCap hReplaceV,
    hTransfer hzy (hzyN.trans ?_) hCapImage hReplaceY⟩
  · linarith [mul_nonneg hK₃ (norm_nonneg w)]
  · calc
      _ ≤ 2*(K₃*‖w‖) := mul_le_mul_of_nonneg_left (hzkN.trans hzN) (by norm_num)
      _ = _ := by ring

end QG.Scalar.Fields
