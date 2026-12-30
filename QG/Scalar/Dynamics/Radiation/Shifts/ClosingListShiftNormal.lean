import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryWord
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftSynthesisPrice
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalTail
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Shifted power bounds and spectral cutoff costs for the ordinary steps
of a chronological word. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- An ordinary step transports a capped column with arbitrarily small
power loss at the cap and arbitrarily high precision in Hilbert norm. -/
def ShiftNormalCost (x : Realized c) (U : ℝ → ℝ → Unitary x.H x.H) : Prop :=
  ∀ δ N : ℝ, 0 < δ → 0 < N → ∀ᶠ L : ℝ in atTop, ∀ {t A T : ℝ},
    |t| ≤ 1 → 1+L*t^2 ≤ A → 1 ≤ T → ∀ v, x.F.energy.P (Iic A) v = v →
    ∃ z, x.F.energy.P (Iic ((L*T)^δ*A)) z = z ∧ ‖z‖ ≤ ‖v‖ ∧
      ‖U L t v-z‖ ≤ (L*T)^(-N)*‖v‖

/-- Uniform bounds on fixed shifted energy powers at arbitrary subpower
loss on the scale of the letter. -/
def ShiftNormalPower (x : Realized c) (U : ℝ → ℝ → Unitary x.H x.H) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ζ > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ t : ℝ, |t| ≤ 1 → RetainedShiftPowerBound (x := x) (L*t^2) k (U L t) (K*L^ζ)

theorem ShiftNormalCost.trans {U V : ℝ → ℝ → Unitary x.H x.H}
    (hU : ShiftNormalCost x U) (hV : ShiftNormalCost x V) :
    ShiftNormalCost x (fun L t => (U L t).trans (V L t)) := by
  intro δ N hδ hN
  have hPrec : 0 < N+1 := by positivity
  filter_upwards [eventually_ge_atTop (2:ℝ), hU (δ/2) (N+1) (half_pos hδ) hPrec,
    hV (δ/2) (N+1) (half_pos hδ) hPrec] with L hL hU hV
  intro t A T ht hA hT v hv
  let B := L*T
  have hB : 2 ≤ B :=
    hL.trans (le_mul_of_one_le_right (by linarith : 0 ≤ L) hT)
  have hB₀ : 0 < B := (by norm_num : (0:ℝ) < 2).trans_le hB
  have hB₁ : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 2).trans hB
  have hs : 0 ≤ L*t^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hA₀ : 0 ≤ A := by linarith
  obtain ⟨u, hu, huN, huErr⟩ := hU ht hA hT v hv
  have hA' : 1+L*t^2 ≤ B^(δ/2)*A :=
    hA.trans (le_mul_of_one_le_left hA₀ (Real.one_le_rpow hB₁ (half_pos hδ).le))
  obtain ⟨z, hz, hzN, hzErr⟩ := hV ht hA' hT u hu
  have hCap : B^(δ/2)*(B^(δ/2)*A) = B^δ*A := by
    rw [← mul_assoc, ← Real.rpow_add hB₀, add_halves]
  change x.F.energy.P (Iic (B^(δ/2)*(B^(δ/2)*A))) z = z at hz
  rw [hCap] at hz
  refine ⟨z, hz, hzN.trans huN, ?_⟩
  change ‖V L t (U L t v)-z‖ ≤ B^(-N)*‖v‖
  have hFirst : ‖V L t (U L t v)-V L t u‖ ≤ B^(-(N+1))*‖v‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact huErr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V L t u) _).trans ?_
  calc
    _ ≤ B^(-(N+1))*‖v‖ + B^(-(N+1))*‖v‖ :=
      add_le_add hFirst (hzErr.trans (mul_le_mul_of_nonneg_left huN (by positivity)))
    _ = (2*B^(-(N+1)))*‖v‖ := by ring
    _ ≤ (B*B^(-(N+1)))*‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) (norm_nonneg _)
    _ = (B^(1:ℝ)*B^(-(N+1)))*‖v‖ := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hB₀, show 1+(-(N+1)) = -N by ring]

theorem ShiftNormalPower.trans {U V : ℝ → ℝ → Unitary x.H x.H}
    (hU : ShiftNormalPower x U) (hV : ShiftNormalPower x V) :
    ShiftNormalPower x (fun L t => (U L t).trans (V L t)) := by
  intro k hk ζ hζ
  obtain ⟨K, hK, hU⟩ := hU k hk (ζ/2) (half_pos hζ)
  obtain ⟨C, hC, hV⟩ := hV k hk (ζ/2) (half_pos hζ)
  refine ⟨C*K, one_le_mul_of_one_le_of_one_le hC hK, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), hU, hV] with L hL hU hV
  intro t ht
  have h := (hU t ht).trans (hV t ht)
    (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hL.le _))
  have hPrice : (C*L^(ζ/2))*(K*L^(ζ/2)) = (C*K)*L^ζ := by
    calc
      _ = (C*K)*(L^(ζ/2)*L^(ζ/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hL, add_halves]
  rw [hPrice] at h
  exact h

theorem ShiftNormalPower.of_power {U : Unitary x.H x.H}
    (hU : ∀ k : ℕ, 0 < k → QG.Scalar.Integration.PowerOrderOn x.F.energy U univ k k) :
    ShiftNormalPower x (fun _ _ => U) := by
  intro k hk ζ hζ
  obtain ⟨C, hC, hPower⟩ := hU k hk
  let K := (2:ℝ)^(k:ℝ)*(C+1)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg k)) (by linarith)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  intro t _ v y hy
  have hs : 0 ≤ L*t^2 := mul_nonneg (zero_le_one.trans hL) (sq_nonneg _)
  obtain ⟨z, hz, hzN⟩ := sharp_retained_shifted_power_of_power (freeOrbit x.F c.quantum).positive
    hs (Nat.cast_nonneg k) hC U (fun u w hw => hPower u (mem_univ _) w hw) v y hy
  refine ⟨z, hz, hzN.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans hK) (Real.one_le_rpow hL hζ.le)) (norm_nonneg _)

private theorem shiftNormalPower_free (T : ℝ) :
    ShiftNormalPower x (fun L _ => lowerClock_freeUnitary x (L*T)) := by
  intro k _ ζ hζ
  refine ⟨1, le_rfl, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  intro t _ v y hy
  have hFree : lowerClock_freeUnitary x (L*T) = QG.Oscillator.waitUnitary c.hbar x.F.energy (L*T) :=
    LinearIsometryEquiv.ext fun _ => rfl
  rw [hFree]
  obtain ⟨z, hz, hzN⟩ := (sharp_retained_free (x := x) (L*T) 0 (L*t^2) k).2 v y hy
  exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_right
    (by simpa only [one_mul] using Real.one_le_rpow hL hζ.le) (norm_nonneg _))⟩

theorem ShiftNormalPower.wait (f : Factors x)
    (hRadial : ∀ k : ℕ, 0 < k → QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ k k)
    (hReverse : ∀ k : ℕ, 0 < k → QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ k k)
    (T : ℝ) : ShiftNormalPower x (fun L _ => pulseRadialWait f (L*T)) :=
  ((ShiftNormalPower.of_power hRadial).trans (shiftNormalPower_free T)).trans
    (ShiftNormalPower.of_power hReverse)

theorem ShiftNormalPower.cost {U : ℝ → ℝ → Unitary x.H x.H} (hU : ShiftNormalPower x U) :
    ShiftNormalCost x U := by
  intro δ N hδ hN
  obtain ⟨k, hk⟩ := exists_nat_ge ((N+2)/δ)
  have hk₀ : 0 < k := by
    exact_mod_cast ((div_pos (by positivity : 0 < N+2) hδ).trans_le hk)
  have hkN : N+2 ≤ δ*(k:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hk
  let q : ℝ := k
  have hq : 0 ≤ q := Nat.cast_nonneg k
  obtain ⟨K, hK, hPower⟩ := hU k hk₀ 1 one_pos
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  filter_upwards [eventually_ge_atTop (max 1 (K*2^q)), hPower] with L hL hPower
  intro t A T ht hA hT v hv
  let E := x.F.energy
  let B := L*T
  let s := L*t^2
  let d := B^δ*A
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hLB : L ≤ B := le_mul_of_one_le_right hL₀.le hT
  have hB : 1 ≤ B := hL₁.trans hLB
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hs : 0 ≤ s := mul_nonneg hL₀.le (sq_nonneg _)
  have hA₀ : 0 < A := zero_lt_one.trans_le ((le_add_of_nonneg_right hs).trans hA)
  have hd : 0 < d := mul_pos (Real.rpow_pos_of_pos hB₀ _) hA₀
  let z := E.P (Iic d) (U L t v)
  have hCut : E.P (Iic d) z = z := by
    change (E.P (Iic d) * E.P (Iic d)) (U L t v) = z
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hNorm : ‖z‖ ≤ ‖v‖ := by
    have h := (fromSpectral E).contract (measurableSet_Iic (a := d)) (U L t v)
    rwa [LinearIsometryEquiv.norm_map] at h
  have hComp : U L t v-z = E.P (Ioi d) (U L t v) := by
    have h := outer_projection_compl E (measurableSet_Iic (a := d)) (U L t v)
    rw [compl_Iic] at h
    exact (sub_eq_iff_eq_add).mpr (by simpa only [add_comm] using h.symm)
  refine ⟨z, hCut, hNorm, ?_⟩
  rw [hComp]
  obtain ⟨y, hy, hyN⟩ := response_shifted_capped_power
    (freeOrbit x.F c.quantum).positive hs hA₀.le hq hv
  obtain ⟨w, hw, hwN⟩ := hPower t ht v y hy
  have hDen : 0 < 1+s+d := by positivity
  have hRatio : (1+(s+A))/(1+s+d) ≤ 2*B^(-δ) := by
    calc
      _ ≤ (2*A)/d := div_le_div₀ (by positivity) (by linarith) hd (by linarith)
      _ = _ := by rw [Real.rpow_neg hB₀.le]; dsimp only [d]; field_simp
  have hRatioPow : (1+s+d)^(-q)*(1+(s+A))^q ≤ 2^q*B^(-(δ*q)) := by
    calc
      _ = ((1+(s+A))/(1+s+d))^q := by
        rw [Real.div_rpow (by positivity) hDen.le, Real.rpow_neg hDen.le, div_eq_mul_inv, mul_comm]
      _ ≤ (2*B^(-δ))^q := Real.rpow_le_rpow (by positivity) hRatio hq
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
          ← Real.rpow_mul hB₀.le, neg_mul]
  have hTop := hwN.trans (mul_le_mul_of_nonneg_left hyN (by positivity))
  rw [Real.rpow_one] at hTop
  have hCost := impulse_active_tail_of_graph E hs hq hd.le
    ((impulseShiftedEnergy_graph E s q _ _).mp hw)
  refine hCost.trans ((mul_le_mul_of_nonneg_left hTop (by positivity)).trans ?_)
  calc
    _ = (K*L)*((1+s+d)^(-q)*(1+(s+A))^q)*‖v‖ := by ring
    _ ≤ (K*L)*(2^q*B^(-(δ*q)))*‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRatioPow (by positivity)) (norm_nonneg _)
    _ = ((K*2^q)*L)*B^(-(δ*q))*‖v‖ := by ring
    _ ≤ (B*B)*B^(-(δ*q))*‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul ((le_max_right _ _).trans (hL.trans hLB)) hLB hL₀.le hB₀.le)
        (by positivity)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hB₀]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hB (by dsimp only [q]; norm_num; linarith only [hkN])) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
