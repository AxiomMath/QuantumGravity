import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerInverse
import QG.Canonical.FactorBounds

/-! Transfer the moderate-scale columns through the assigned spectral coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Scattering Canonical LogMass RadialGroup
open private reached_scaled_lab_graph from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private graphBound_add_rare graphBound_smul_rare normalizedLeading_bounded
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c}

/-- The homogeneous laboratory estimate on a fixed positive energy interval. -/
def ClosingListHomogeneous (U : Unitary x.H x.H) (d : ℝ) : Prop :=
  ∀ p ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {v z : x.H.E}, boundedEnergy x d v →
    Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) v z →
    ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) (U v) y ∧ ‖y‖ ≤ C*‖z‖

private theorem closingList_homogeneous_of_fixed (U : Unitary x.H x.H) {d : ℝ}
    (hf : ∀ v, boundedEnergy x d v → U v = v) : ClosingListHomogeneous (x := x) U d := by
  intro p hp
  exact ⟨1, zero_le_one, fun hE hz => ⟨_, (hf _ hE).symm ▸ hz, by rw [one_mul]⟩⟩

/-- The same-order graph bound for one dilation-conjugated factor on the actual
shrinking laboratory cap. The global bound uses the established scaled carry. -/
theorem closingList_scaledFactor_prices (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) {d : ℝ} (hd : 0 < d)
    (hHom : ClosingListHomogeneous (x := x) U d) (hControl : GraphControl x.F.energy U)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    ClosingListLowPrices x.F.energy (fun n => comoving x (L n) (unitaryOp U)) L ∧
    ClosingListGlobalPrices x.F.energy (fun n => comoving x (L n) (unitaryOp U)) := by
  have hE := (freeOrbit x.F c.quantum).positive
  constructor
  · apply closingList_lowPrices_of_cap x.F.energy hE
    intro p hp
    obtain ⟨K, hK, hHom⟩ := hHom p hp.1
    refine ⟨(2 : ℝ)^p*(1+K), by positivity, ?_⟩
    have hDecay := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 99/100)).comp hL
    filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)),
      hDecay.eventually (gt_mem_nhds hd)] with n hn hSmall v z hz
    let ℓ := L n
    let cap := ℓ^(1/100 : ℝ)-1
    let v₀ := x.F.energy.P (Iic cap) v
    let w := x.F.scaling ℓ v₀
    have hℓ : 0 < ℓ := zero_lt_one.trans_le hn
    have hcap : cap/ℓ ≤ d := by
      calc
        _ ≤ ℓ^(1/100 : ℝ)/ℓ := div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hℓ.le
        _ = ℓ^(-(99/100) : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one ℓ]
          rw [← Real.rpow_sub hℓ]
          congr 1
          norm_num
        _ ≤ d := le_of_lt hSmall
    have hw : boundedEnergy x (cap/ℓ) w := by
      have h := rareReturn_reached_comoving_cap S hF hℓ cap (x.F.scaling ℓ v₀)
      rw [LinearIsometryEquiv.symm_apply_apply] at h
      change x.F.scaling ℓ (x.F.energy.P (Iic cap) v₀) = x.F.energy.P (Iic (cap/ℓ)) w at h
      have hv : x.F.energy.P (Iic cap) v₀ = v₀ := by
        change (x.F.energy.P (Iic cap) * x.F.energy.P (Iic cap)) v = _
        rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
      rw [hv] at h
      exact h.symm
    have hz' : Graph ((S.fock c.hbar).energy.power p) v₀ z := by
      rw [← hF]
      exact hz
    have hScaled := (rareReturn_ordered_scaledGraph S c hℓ p w (x.F.scaling ℓ z)).mpr (by
      simpa only [w, ← show x.F.scaling = S.scaling from congrArg Fock.scaling hF,
        LinearIsometryEquiv.symm_apply_apply] using hz')
    have hLab := (reached_scaled_lab_graph S ℓ p w (x.F.scaling ℓ z)).mp hScaled
    rw [← hF] at hLab
    obtain ⟨y, hy, hyN⟩ := graphOfDomination (radialFockEnergySymbol_measurable 0 p)
      ((powerMeas p).comp (measurable_const.mul measurable_id)) hLab
      (Real.rpow_nonneg hℓ.le (-p)) (by
        filter_upwards [positiveAE hE w] with e he
        change ‖radialFockEnergySymbol 0 p e‖ ≤ ℓ^(-p)*‖powerSymbol p (ℓ*e)‖
        simp only [radialFockEnergySymbol, zero_add, powerSymbol, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg he _),
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+ℓ*e) _)]
        calc
          _ = ℓ^(-p)*(ℓ*e)^p := by
            rw [Real.mul_rpow hℓ.le he, ← mul_assoc, ← Real.rpow_add hℓ, neg_add_cancel,
              Real.rpow_zero, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hℓ.le he)
            (le_add_of_nonneg_left zero_le_one) hp.1) (by positivity))
    obtain ⟨u, hu, huN⟩ := hHom (boundedEnergy_mono hcap hw) hy
    have hUgraph : Graph ((S.fock c.hbar).energy.mult (radialFockEnergySymbol 0 p)) (U w) u := by
      rw [← hF]
      exact hu
    obtain ⟨a, ha, haN⟩ := rareReturn_radial_comoving_of_homogeneous c S hℓ hp.1 hUgraph
    have hFscale : x.F.scaling = S.scaling := congrArg Fock.scaling hF
    rw [← hF, ← hFscale] at ha
    refine ⟨a, ha, haN.trans ?_⟩
    have hNorm : ‖U w‖ ≤ ‖z‖ := by
      obtain ⟨b, hb, hbN⟩ := powerMono hE hp.1 hz
      rw [powerZero] at hb
      rw [U.norm_map, show ‖w‖ = ‖v₀‖ from (x.F.scaling ℓ).norm_map _]
      change v₀ = b at hb
      rwa [← hb] at hbN
    have hHomNorm : ℓ^p*‖u‖ ≤ K*‖z‖ := by
      have hY : ‖y‖ ≤ ℓ^(-p)*‖z‖ := by
        simpa only [LinearIsometryEquiv.norm_map] using hyN
      calc
        _ ≤ ℓ^p*(K*(ℓ^(-p)*‖z‖)) := mul_le_mul_of_nonneg_left
          (huN.trans (mul_le_mul_of_nonneg_left hY hK)) (Real.rpow_nonneg hℓ.le _)
        _ = K*‖z‖ := by
          calc
            _ = (ℓ^p*ℓ^(-p))*(K*‖z‖) := by ring
            _ = _ := by rw [← Real.rpow_add hℓ, add_neg_cancel, Real.rpow_zero, one_mul]
    calc
      _ ≤ (2 : ℝ)^p*(‖z‖ + K*‖z‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hNorm hHomNorm) (by positivity)
      _ = _ := by ring
  · intro p hp
    obtain ⟨K, hK, hHom⟩ := hHom p hp
    obtain ⟨k, C, _, hC, hCarry⟩ :=
      rareReturn_scaled_carry_of_low_homogeneous S hF U hd hp hK hHom hControl
    refine ⟨k, C, hC, ?_⟩
    filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ))] with n hn v z hz
    have hℓ : 0 < L n := zero_lt_one.trans_le hn
    have hz' : Graph ((S.fock c.hbar).energy.power k) v z := by rwa [← hF]
    let W := x.F.scaling (L n)
    have hEq : x.F.scaling = S.scaling := congrArg Fock.scaling hF
    have hGraph := (rareReturn_ordered_scaledGraph S c hℓ k (W v) (W z)).mpr (by
      simpa only [W, ← hEq, LinearIsometryEquiv.symm_apply_apply] using hz')
    have hOut := rareReturn_ordered_scaledPrice S c hℓ (hCarry hn hGraph)
    rw [LinearIsometryEquiv.norm_map, ← hF, ← hEq] at hOut
    exact hOut

end QG.Scalar.Dynamics.Radiation
