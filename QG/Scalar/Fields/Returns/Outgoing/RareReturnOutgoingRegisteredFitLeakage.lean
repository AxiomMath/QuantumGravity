import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingPrefixReplacement
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFitAfterOuter

/-! On the selected bounded-count orbit the fitted-source part of the
reached middle radial band is rapidly small. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral QG.Approximation
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected five-factor prefix can be replaced before the regular
action at any fixed inverse-scale order. On that comparison column the
inner rotation places the middle-band mass off the fitted source, and
the outer map fixes its bounded ultrasoft part. -/
theorem rareReturn_outgoing_registered_fit_leakage
    {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {I : QG.Scalar.Integration.RegisteredOccupiedInputs D} (O : QG.Scalar.Integration.RegisteredOpeningColumns I)
    (H : O.Bounds) (P : QG.Scalar.Integration.PrincipalFactors c)
    (hHard : ∀ j w, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) (I.Q j w))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan (O.family H P).finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (QG.Scalar.Integration.finalCut (O.family H P) plan o)} {collision : CollisionData}
    (radial : RadialProduct.Data pack collision (QG.Scalar.Integration.registeredFactors (O.family H P) plan o))
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hStart : 25 ≤ windows.d) (Z : FactorMap (elementaryBoundary c))
    (U : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hRegular : (O.family H P).regular.map = Z.map.trans U)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      U z = z)
    (A : Shear c) {f : Amp} (hf : Annular f) {B₀ η d J₀ : ℝ}
    (hB : 0 ≤ B₀) (hη₀ : 0 < η) (hη : η < 1/2) (hd : 0 < d)
    (hJ : 0 < J₀) (hPlace : RareReturnRegisteredPlacementEnclosure P completedSectors J₀)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/32) (j : ℕ) :
    let F := O.family H P
    let x := QG.Scalar.Integration.finalCut F plan o
    let factors := QG.Scalar.Integration.registeredFactors F plan o
    let E := x.F.energy
    let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
      factors.binding).trans factors.placement).trans factors.regular)
    ∃ C₀ ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {R b : ℝ},
      1 ≤ R → R ≤ L^(1/100 : ℝ) → L*b^2 ≤ B₀ → ∀ s : ℝ, ∀ {w y : x.H.E},
      let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f L b w
      E.P (Iic (R*L^η)) w = w → Graph E.operator u y →
      let v := E.P (Ioi d) (x.F.free s u)
      ∀ Q : ℝ, let mid := E.P (Icc (c.mass*radial.M.B) (c.mass*L^δ))
      let high := x.F.number.P (Ioi Q)
      ‖radial.upper.fit.X (high (mid (V v)))‖ ≤ C₀*L^(-(j : ℝ))*‖w‖ := by
  intro F x factors E V
  let p : ℝ := 32*j
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  obtain ⟨q,K₁,_,hK₁,hGraph⟩ := Z.forward p hp
  obtain ⟨k,hk⟩ := exists_nat_ge q
  obtain ⟨K₂,hK₂,hMom⟩ := rareReturn_outgoing_capped_frame_moments (x := x) A completedSectors
    rfl hf hB hη k
  obtain ⟨K₃,hK₃,hReplace⟩ := rareReturn_outgoing_selected_prefix_replacement
    O H P hHard A completedSectors rfl hf hB hη₀ hη hd hJ (p := 0) le_rfl hPlace j
  let g (L : ℝ) := L^(-(1/12) : ℝ)
  have hg : Tendsto g atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/12)
  refine ⟨K₃+2*c.mass^(-p)*(K₁*K₂), ?_, ?_⟩
  · exact add_nonneg hK₃ (mul_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (planck_pos c).le _)) (mul_nonneg hK₁.le hK₂))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hReplace,
    rareReturn_outgoing_prefix_input_graph (x := x) A completedSectors rfl hf hη₀ d,
    hg.eventually_le_const c.quantum,
    rareReturn_outgoing_fit_after_outer K ramp windows hStart radial completedSectors rfl
      Z.map U hZ hOuter hδ hδ' j] with L hL hReplace hInput hSmall hFit
  intro R b hR hRup hb s w y u hw hy v Q mid high
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨_,hCap,_⟩ := hInput R hR b s hw hy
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
  have hSupport (n : ℕ) : ∀ᵐ k ∂volume, (∃ i : Fin n, 1/L^(1/4 : ℝ) < ‖k i‖) →
      completedSectors.wave n v k = 0 := by
    filter_upwards [hCap n] with k hk hk'
    obtain ⟨i,hi⟩ := hk'
    exact hk ⟨i, hCap₀.trans_lt (mul_lt_mul_of_pos_left hi c.quantum)⟩
  obtain ⟨z,hz,hzN⟩ := hMom hL hR hRup hb hw
  obtain ⟨zq,hzq,hzqN⟩ := powerMono (freeOrbit x.F c.quantum).positive hk hz
  obtain ⟨ht, htN⟩ := response_free_energyGraph q s hzq
  obtain ⟨zV,hzV,hzVN⟩ := closing_apply_graphControl hGraph
    (projectionGraph (measurableSet_Ioi (a := d)) (powerMeas q) ht)
  have hBound : ‖zV‖ ≤ K₁*(K₂*‖w‖) := hzVN.trans (mul_le_mul_of_nonneg_left
    ((response_projection_contract E measurableSet_Ioi _).trans (htN.le.trans (hzqN.trans hzN))) hK₁.le)
  obtain ⟨e,he,heN⟩ := (hReplace hR hRup hb s hw hy).1
  rw [powerZero] at he
  have hDiff : ‖V v-(show x.H.E from U (Z.map v))‖ ≤ K₃*L^(-(j : ℝ))*‖w‖ := by
    change V v-(show x.H.E from F.regular.map v) = e at he
    have h := heN
    rw [← he, hRegular, LinearIsometryEquiv.trans_apply] at h
    exact h
  calc
    _ ≤ ‖V v-(show x.H.E from U (Z.map v))‖ + 2*c.mass^(-p)*L^(-(j : ℝ))*‖zV‖ :=
      hFit hSupport hzV Q
    _ ≤ K₃*L^(-(j : ℝ))*‖w‖ + 2*c.mass^(-p)*L^(-(j : ℝ))*(K₁*(K₂*‖w‖)) :=
      add_le_add hDiff (mul_le_mul_of_nonneg_left hBound
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (planck_pos c).le _))
          (Real.rpow_nonneg hL₀.le _)))
    _ = _ := by ring

end QG.Scalar.Fields
