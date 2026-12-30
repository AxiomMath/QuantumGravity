import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingEntry
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration

/-! Weighted inverse entrance for the actual first radiation kick. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Approximation
open Canonical.RadialDelay RadialRegistration
open private outgoing_entry_support outgoing_entry_inverse_colour_power
  from QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingEntry
open private reached_wait_tail_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

variable {c : Constants} {x : Realized c} {factors : Factors x}

private theorem outgoing_entry_inverse_prefix_power (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (P : Unitary x.H x.H) (hP : GraphControl x.F.energy P.symm)
    {d : ℝ} (hd : 0 < d) (hFix : ∀ v, boundedEnergy x d v → P v = v) (m j : ℕ) :
    ∃ p : ℕ, ∃ K ≥ (0 : ℝ), ∀ {L R : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) →
      ∀ {v z : x.H.E} {B : ℝ},
      Graph (x.F.energy.power p) ((x.F.scaling L).symm v) z → ‖z‖ ≤ B*R^p →
      x.F.energy.graphBound m ((x.F.scaling L).symm (P.symm v - v)) (K*(B/L^j)) := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨a,C,ha,hC,hApply⟩ := hP m (Nat.cast_nonneg m)
  let q : ℝ := max a m
  obtain ⟨k,hk⟩ := exists_nat_ge (q+m+j+1)
  let p := 2*k
  let δ : ℝ := (p : ℝ)-q
  have hq : 0 ≤ q := ha.trans (le_max_left _ _)
  have hk' : q+(m : ℝ)+(j : ℝ)+1 ≤ p/2 := by
    dsimp only [p]
    push_cast
    linarith
  have hδ : 0 ≤ δ := by dsimp only [δ]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
  refine ⟨p,(C+1)*d^(-δ),by positivity,?_⟩
  intro L R hL hR hRup v z B hz hzN
  have hL₀ := zero_lt_one.trans_le hL
  let V := x.F.scaling L
  let v₀ := E.P (Iic d) v
  let v₁ := E.P (Ioi d) v
  have hv₀ : boundedEnergy x d v₀ :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E le_rfl).1 v
  have hFix' : P.symm v₀ = v₀ := P.symm_apply_eq.mpr (hFix _ hv₀).symm
  have hSplit : v₀+v₁ = v := rareReturn_spectral_compl E d v
  have hLow : V.symm v₀ = E.P (Iic (L*d)) (V.symm v) := by
    have h := rareReturn_reached_comoving_cap S hF hL₀ (L*d) v
    rw [mul_div_cancel_left₀ d hL₀.ne'] at h
    exact V.symm_apply_eq.mpr h.symm
  have hHigh : V.symm v₁ = E.P (Ioi (L*d)) (V.symm v) := by
    have h := congrArg V.symm hSplit
    rw [map_add, hLow] at h
    exact add_left_cancel (h.trans (rareReturn_spectral_compl E (L*d) (V.symm v)).symm)
  have hp : q+δ = p := by dsimp only [δ]; ring
  have hz' : Graph (E.power (q+δ)) (V.symm v) z := by rw [hp]; exact hz
  obtain ⟨y,hy,hyN⟩ := reached_wait_tail_power E hE (mul_nonneg hL₀.le hd.le) hδ hz'
  rw [← hHigh] at hy
  change Graph (x.F.energy.power q) ((x.F.scaling L).symm v₁) y at hy
  rw [hF] at hy
  change Graph ((S.fock c.hbar).energy.power q) ((S.scaling L).symm v₁) y at hy
  obtain ⟨u,hu,huN⟩ := sharpReturn_scaling_power c S hL₀ hq hy
  simp only [LinearIsometryEquiv.apply_symm_apply] at hu
  simp only [max_eq_left (inv_le_one_of_one_le₀ hL),Real.one_rpow,one_mul] at huN
  rw [← hF] at hu
  obtain ⟨uₐ,huₐ,huₐN⟩ := powerMono hE (le_max_left a (m : ℝ)) hu
  obtain ⟨uₘ,huₘ,huₘN⟩ := powerMono hE (le_max_right a (m : ℝ)) hu
  obtain ⟨w,hw,hwN⟩ := closing_apply_graphControl hApply huₐ
  have hErr : P.symm v - v = P.symm v₁ - v₁ := by
    conv_lhs => rw [← hSplit,map_add,hFix']
    abel
  have hOut := graphSub hw huₘ
  rw [← hErr] at hOut
  change Graph (x.F.energy.power m) _ _ at hOut
  rw [hF] at hOut ⊢
  obtain ⟨w',hw',hw'N⟩ := sharpReturn_inverseScaling_power c S hL₀ (Nat.cast_nonneg m) hOut
  refine ⟨w',hw',hw'N.trans ?_⟩
  rw [max_eq_right hL, Real.rpow_natCast]
  have hProd : L^m*(1+L*d)^(-δ)*R^p ≤ d^(-δ)/L^j := by
    have hLd : 0 < L*d := mul_pos hL₀ hd
    have hRp : R^(p : ℝ) ≤ L^((1/100 : ℝ)*p) := by
      rw [Real.rpow_mul hL₀.le]
      exact Real.rpow_le_rpow (zero_le_one.trans hR) hRup (Nat.cast_nonneg p)
    calc
      _ ≤ L^m*((L*d)^(-δ))*L^((1/100 : ℝ)*p) := by
        rw [← Real.rpow_natCast R p]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hLd (le_add_of_nonneg_left zero_le_one)
            (neg_nonpos.mpr hδ)) (by positivity)) hRp (by positivity) (by positivity)
      _ = d^(-δ)*L^((m : ℝ)-δ+(1/100 : ℝ)*p) := by
        rw [Real.mul_rpow hL₀.le hd.le]
        calc
          _ = d^(-δ)*(L^m*L^(-δ)*L^((1/100 : ℝ)*p)) := by ring
          _ = _ := by
            rw [← Real.rpow_natCast L m, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀, sub_eq_add_neg]
      _ ≤ _ := by
        have hj : L^(-(j : ℝ)) = (L^j)⁻¹ := by
          rw [Real.rpow_neg hL₀.le, Real.rpow_natCast]
        rw [div_eq_mul_inv _ (L^j), ← hj]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity)
        dsimp only [δ]
        linarith [Nat.cast_nonneg (α := ℝ) p]
  calc
    _ ≤ L^m*(C*‖u‖ + ‖u‖) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hwN.trans (mul_le_mul_of_nonneg_left huₐN hC.le)) huₘN)) (by positivity)
    _ = L^m*((C+1)*‖u‖) := by ring
    _ ≤ L^m*((C+1)*((1+L*d)^(-δ)*(B*R^p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (huN.trans (hyN.trans
        (mul_le_mul_of_nonneg_left hzN (by positivity)))) (by positivity)) (by positivity)
    _ = ((L^m*(1+L*d)^(-δ)*R^p))*((C+1)*B) := by ring
    _ ≤ (d^(-δ)/L^j)*((C+1)*B) := by
      have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg z).trans hzN) (by positivity)
      exact mul_le_mul_of_nonneg_right hProd (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1100000 in
/-- On every bounded-count incident dyad, the physical inverse entrance
has the same comoving graph order. Removing its placement prefix costs
every inverse scale power in the same graph. -/
theorem rareReturn_outgoing_registered_entry_power {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hStart : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (hAssigned : Assigned x factors) (hReg : factors.regular = Z.trans O)
    {pack : Packets x} {collision : CollisionData} {W : Windows} {start : ℝ}
    (hCal : Calibrated pack collision factors W start)
    {d b₀ : ℝ} (hd : 0 < d) (hb₀ : 0 < b₀)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v) (m j : ℕ) :
    let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
      factors.binding).trans factors.placement)
    (∀ v, boundedEnergy x d v → P v = v) → GraphControl x.F.energy P.symm →
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) → ∀ cap : ℝ, ∀ v : x.H.E,
      rareReturnOutgoingBand x.F.energy v R cap →
      let V := x.F.scaling L
      x.F.energy.graphBound m (V.symm (x.J.symm (V v))) (K*R^m*‖v‖) ∧
        x.F.energy.graphBound m (V.symm (x.J.symm (V v) - Z.symm (V v))) (B/L^j*‖v‖) := by
  intro P hPrefix hP
  let E := x.F.energy
  obtain ⟨K,hK,hMoment⟩ := outgoing_entry_inverse_colour_power C ramp hρ hρ₀ hρ₁ windows
    hStart hCap S hF Z hZ m
  obtain ⟨p,B,hB,hBound⟩ := outgoing_entry_inverse_prefix_power S hF P hP hd hPrefix m j
  obtain ⟨C₀,hC₀,hTail⟩ := outgoing_entry_inverse_colour_power C ramp hρ hρ₀ hρ₁ windows
    hStart hCap S hF Z hZ p
  refine ⟨K+B*C₀,B*C₀,by positivity,by positivity,?_⟩
  have hFloor : Tendsto (fun L : ℝ => 2*L^(-(99/100) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 99/100)).const_mul 2
  filter_upwards [eventually_ge_atTop (1 : ℝ), hFloor.eventually_le_const (lt_min zero_lt_one hb₀)]
    with L hL hSmall
  intro R hR hRup cap v hv V
  have hL₀ := zero_lt_one.trans_le hL
  have hEdge : (2*R-1)/L ≤ min 1 b₀ := by
    calc
      _ ≤ (2*L^(1/100 : ℝ))/L := by gcongr; linarith
      _ = 2*L^(-(99/100) : ℝ) := by
        rw [mul_div_assoc,div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add hL₀]
        congr 2
        norm_num
      _ ≤ _ := hSmall
  have hvLab := boundedEnergy_mono hEdge (outgoing_entry_support S hF hL₀ hv)
  have hPart := (hCal.fixed (V v) (Or.inr (Or.inl
    (boundedEnergy_mono (min_le_left _ _) hvLab)))).1
  have hOut := hOuter (V v) (boundedEnergy_mono (min_le_right _ _) hvLab)
  have hEq : x.J.symm (V v) = P.symm (Z.symm (V v)) := by
    apply x.J.injective
    rw [x.J.apply_symm_apply, hAssigned.2.1, Factors.finalMap, hReg]
    change V v = factors.particle (O (Z (P (P.symm (Z.symm (V v))))))
    rw [P.apply_symm_apply,Z.apply_symm_apply,hOut,hPart]
  obtain ⟨z,hz,hzN⟩ := hTail hL hR v hv
  have hN : ‖z‖ ≤ (C₀*‖v‖)*R^p := hzN.trans_eq (by ring)
  obtain ⟨y,hy,hyN⟩ := hBound hL hR hRup hz hN
  have hDiff : E.graphBound m (V.symm (x.J.symm (V v) - Z.symm (V v))) (B*C₀/L^j*‖v‖) := by
    rw [hEq]
    refine ⟨y,hy,hyN.trans_eq ?_⟩
    ring
  have hSum := outgoing_graph_add E hDiff (hMoment hL hR v hv)
  rw [← map_add, sub_add_cancel] at hSum
  obtain ⟨w,hw,hwN⟩ := hSum
  refine ⟨⟨w,hw,hwN.trans ?_⟩, hDiff⟩
  have hRp : 1 ≤ R^m := one_le_pow₀ hR
  have hLp : 1 ≤ L^j := one_le_pow₀ hL
  calc
    _ ≤ B*C₀*‖v‖ + K*R^m*‖v‖ := by
      gcongr
      exact div_le_self (by positivity) hLp
    _ ≤ B*C₀*R^m*‖v‖ + K*R^m*‖v‖ := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hRp) (norm_nonneg _)) _
    _ = _ := by ring

set_option maxHeartbeats 1100000 in
/-- The actual first-kick cutoff takes its input graph from the two
inverse colour flows and the fixed low intervals of the registered
entrance. Its dyadic graph prefactor can be chosen constant in scale. -/
theorem rareReturn_outgoing_registered_entry_dyad {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hStart : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (hAssigned : Assigned x factors) (hBounds : FactorBounds factors)
    (hReg : factors.regular = Z.trans O)
    {pack : Packets x} {collision : CollisionData} {W : Windows} {start : ℝ}
    (hCal : Calibrated pack collision factors W start)
    {d b₀ : ℝ} (hd : 0 < d) (hb₀ : 0 < b₀)
    (hPrefix : ∀ v, boundedEnergy x d v → factors.placement (factors.binding
      (factors.clockRotation.symm (factors.occupied (factors.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (m : ℕ) :
    ∃ J : ℕ → ℝ, subpower atTop L J 0 ∧ ∀ᶠ n in atTop,
      ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m ((x.F.scaling (L n)).symm (x.J.symm (x.F.scaling (L n) v)))
        (|J n| * ((2 : ℝ)^j)^m * ‖v‖) := by
  let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement)
  have hGraph : GraphControl x.F.energy P.symm := by
    simp only [P,LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.symm_symm]
    exact graphControl_trans (hBounds factors.placement (by simp)).2
      (graphControl_trans (hBounds factors.binding (by simp)).2
        (graphControl_trans (hBounds factors.clockRotation (by simp)).1
          (graphControl_trans (hBounds factors.occupied (by simp)).2
            (hBounds factors.emission (by simp)).2)))
  obtain ⟨K,_,hK,_,hEntry⟩ := rareReturn_outgoing_registered_entry_power C ramp hρ hρ₀ hρ₁
    windows hStart hCap S hF Z O hZ hAssigned hReg hCal hd hb₀ hOuter m 0 hPrefix hGraph
  refine ⟨fun _ => K, ?_, ?_⟩
  · intro ε hε
    simpa only [zero_add] using hL.eventually ((tendsto_rpow_atTop hε).eventually_ge_atTop |K|)
  · filter_upwards [hL.eventually hEntry] with n hEntry
    intro j hj v hv
    rw [abs_of_nonneg hK]
    exact (hEntry ((2 : ℝ)^j) (one_le_pow₀ (by norm_num)) hj _ v hv).1

end QG.Scalar.Dynamics.Radiation
