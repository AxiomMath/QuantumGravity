import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordAffineWindow

/-! Uniform mean and slope bounds on one physical monopole bin. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Barriers QG.Scalar.Evaporation.AutonomousMomentBudget
open scoped Classical

namespace QG.Scalar.Microscopic.MainWordAffineWindow

open MainMassReference
open private stationaryBinGrid stationaryBinGrid_card from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryZeroTrace
open private spacing_mul_mass from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
open private cavityFrequency cavityTransmission thermalParameter from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private frozenBinRatio_pos_lt_one from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- Select a single monopole bin from the fixed main list of the design. -/
theorem exists_mainMonopoleBin (d : Mesh s) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    (hwidth : 2 * (2 * Real.pi / length₂ s) ≤ d.high - d.low) :
    ∃ k : ℕ, (monopole, k) ∈ mainBins d := by
  let ω := s.2.1 * spacing s
  have hω : 0 < ω := mul_pos hM (div_pos (by positivity) (mul_pos hM hL))
  have hw : 2 * ω ≤ d.high - d.low := by
    simpa only [ω, spacing_mul_mass hM hL] using hwidth
  have hcard := stationaryBinGrid_card hω d.allowed.2.1 hw
  have hcard' : 0 < (stationaryBinGrid ω d.low d.high).card := Nat.cast_pos.mp
    ((div_pos (sub_pos.mpr d.allowed.2.2.1) (mul_pos (by norm_num) hω)).trans_le hcard)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard'
  exact ⟨k, Finset.mem_product.mpr ⟨d.allowed.1.1, hk⟩⟩

/-- The mean of the geometric ratio at the original frozen temperature. -/
theorem frozenBinMean_eq (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm : 0 < m) (i : g.slots.I m) :
    frozenBinRatio g m i / (1 - frozenBinRatio g m i) =
      Γ F i.val.1.type i.val.1.degree (IdleLaw.mass s m * IdleLaw.mass s i.val.2) /
        (Real.exp (2 * d.rate * (IdleLaw.mass s m * IdleLaw.mass s i.val.2)) - 1) := by
  have hq := (frozenBinRatio_pos_lt_one g hs hm i).2
  let z := IdleLaw.mass s m * IdleLaw.mass s i.val.2
  let u := Γ F i.val.1.type i.val.1.degree z / (Real.exp (2 * d.rate * z) - 1)
  have he : frozenBinRatio g m i = u / (1 + u) := by
    simp only [frozenBinRatio, cavityFrequency, cavityTransmission, thermalParameter, u, z,
      mul_assoc (2 * d.rate)]
  have hq' : 0 < 1 - u / (1 + u) := sub_pos.mpr (he ▸ hq)
  have hu : 1 + u ≠ 0 := by
    have hz : 0 < z := mul_pos (mul_pos (Nat.cast_pos.mpr hm) hs)
      (mul_pos (Nat.cast_pos.mpr ((g.slots.bands m i.val).mp i.property).1) hs)
    have hd : 0 < Real.exp (2 * d.rate * z) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (mul_pos (by norm_num) d.allowed.2.2.2.2.1.1) hz))
    have hu₀ : 0 ≤ u := div_nonneg (transmission_bounds F i.val.1.high hz).1.le hd.le
    positivity
  rw [he]
  change (u / (1 + u)) / (1 - u / (1 + u)) = u
  field_simp [hu, hq'.ne']
  ring

/-- The same selected monopole bin has uniformly bounded mean and a
strictly positive affine score slope at all admitted starting masses.
The constants depend only on the displayed compact bands and rate bounds. -/
theorem frozenMainMonopole_floors {a H xlo xhi ρ rateMax : ℝ}
    (ha : 0 < a) (hxlo : 0 < xlo) (hρ : 0 < ρ)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    (hlo : a ≤ d.low) (hhi : d.high ≤ H) (hrateLo : ρ ≤ d.rate) (hrateHi : d.rate ≤ rateMax)
    (g : Gates F d) {m : ℕ} (hm : main d m)
    (hx : IdleLaw.mass s m / s.2.1 ∈ Icc xlo xhi)
    (i : g.slots.I m) (hi : i.val.1 = monopole) :
    let p := xlo * a
    let q := xhi * H
    let μlo := (16 * p ^ 2 / (1 + 16 * q ^ 2)) / (Real.exp (2 * rateMax * q) - 1)
    let μhi := 1 / (Real.exp (2 * ρ * p) - 1)
    let slopeMin := 2 * ρ * p
    0 < μlo ∧ 0 < slopeMin ∧
      frozenBinRatio g m i / (1 - frozenBinRatio g m i) ∈ Icc μlo μhi ∧
      slopeMin ≤ |frozenBinSlope g m i| := by
  let p := xlo * a
  let q := xhi * H
  let z := IdleLaw.mass s m * IdleLaw.mass s i.val.2
  let δ := 2 * ρ * p
  let U := 2 * rateMax * q
  let b := 16 * p ^ 2 / (1 + 16 * q ^ 2)
  have hp : 0 < p := mul_pos hxlo ha
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hiMem : i.val ∈ mainBins d := by
    rw [mainBins_eq_allocated g.slots hM hL hm]
    exact i.property
  have hk := ((mem_mainBins_iff d hM hL i.val).mp hiMem).2
  have hzEq : z = (IdleLaw.mass s m / s.2.1) * scaledFrequency s i.val.2 := by
    unfold z scaledFrequency
    field_simp
  have hzLo : p ≤ z := by
    rw [hzEq]
    exact mul_le_mul hx.1 (hlo.trans hk.1) ha.le (hxlo.le.trans hx.1)
  have hzHi : z ≤ q := by
    rw [hzEq]
    exact mul_le_mul hx.2 (hk.2.trans hhi) (ha.le.trans (hlo.trans hk.1))
      (hxlo.le.trans (hx.1.trans hx.2))
  have hz₀ := hp.trans_le hzLo
  have hβLo : δ ≤ 2 * d.rate * z := by
    dsimp only [δ]
    linarith only [mul_le_mul hrateLo hzLo hp.le (hρ.le.trans hrateLo)]
  have hβHi : 2 * d.rate * z ≤ U := by
    dsimp only [U]
    linarith only [mul_le_mul hrateHi hzHi hz₀.le ((hρ.le.trans hrateLo).trans hrateHi)]
  have hB : 0 < b := by dsimp only [b]; positivity
  have hT : b ≤ Γ F i.val.1.type i.val.1.degree z := by
    rw [hi]
    refine le_trans ?_ (gamma_monopole_static F hz₀)
    have h0 := pow_le_pow_left₀ hp.le hzLo 2
    have h1 := pow_le_pow_left₀ hz₀.le hzHi 2
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h0 (by norm_num))
      (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) 1)
  have hT' := (transmission_bounds F i.val.1.high hz₀).2
  have hdenδ : 0 < Real.exp δ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ)
  have hden : 0 < Real.exp (2 * d.rate * z) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (hδ.trans_le hβLo))
  have hdenU : 0 < Real.exp U - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ((hδ.trans_le hβLo).trans_le hβHi))
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hL)
  have hm₀ : 0 < m := by
    have hE := (mul_pos hxlo hM).trans_le ((le_div_iff₀ hM).mp hx.1)
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero, IdleLaw.mass] at hE
  change 0 < b / (Real.exp U - 1) ∧ 0 < δ ∧ _ ∧ δ ≤ |frozenBinSlope g m i|
  refine ⟨div_pos hB hdenU, hδ, ?_, ?_⟩
  · rw [frozenBinMean_eq g hs hm₀ i]
    change b / (Real.exp U - 1) ≤ Γ F i.val.1.type i.val.1.degree z /
      (Real.exp (2 * d.rate * z) - 1) ∧
      Γ F i.val.1.type i.val.1.degree z / (Real.exp (2 * d.rate * z) - 1) ≤ 1 / (Real.exp δ - 1)
    exact ⟨div_le_div₀ (hB.le.trans hT) hT hden (sub_le_sub_right (Real.exp_le_exp.mpr hβHi) 1),
      div_le_div₀ zero_le_one hT' hdenδ (sub_le_sub_right (Real.exp_le_exp.mpr hβLo) 1)⟩
  · have hlog : 0 ≤ -Real.log (frozenBinRatio g m i) := neg_nonneg.mpr
      (Real.log_nonpos (frozenBinRatio_pos_lt_one g hs hm₀ i).1.le
        (frozenBinRatio_pos_lt_one g hs hm₀ i).2.le)
    calc
      δ ≤ 2 * d.rate * z := hβLo
      _ ≤ frozenBinSlope g m i := by unfold frozenBinSlope z; linarith only [hlog]
      _ ≤ |frozenBinSlope g m i| := le_abs_self _

end QG.Scalar.Microscopic.MainWordAffineWindow
