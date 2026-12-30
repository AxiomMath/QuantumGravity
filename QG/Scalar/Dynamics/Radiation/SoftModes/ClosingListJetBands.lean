import QG.Scalar.Dynamics.Radiation.SoftModes.PowerComparison
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
import QG.Scalar.Fields.Returns.Laws.Concentration
import QG.Spectral.Translations

/-! Low-band approximants and a common vacuum phase from power comparison. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

open private positivePower_of_upper_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private graphBound_cis from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
open private cis_neg_mul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}
  {U : ℕ → Unitary x.H x.H} {T : ℝ}

private theorem strength_le_of_count {l a : ℝ} (hl : 0 < l)
    (h : l*a^2 ≤ l^(1/4 : ℝ)) : |a| ≤ l^(-(3/8 : ℝ)) := by
  apply (Real.rpow_le_rpow_iff (abs_nonneg a) (by positivity) (by norm_num : (0 : ℝ) < 2)).mp
  rw [Real.rpow_two, sq_abs, ← Real.rpow_mul hl.le]
  apply le_of_mul_le_mul_left _ hl
  calc
    l*a^2 ≤ l^(1/4 : ℝ) := h
    _ = l^(1+ -(3/8 : ℝ)*2) := by congr 1; norm_num
    _ = l*l^(-(3/8 : ℝ)*2) := by rw [Real.rpow_add hl, Real.rpow_one]

/-- The phase-corrected free image supplies a low-band approximant with two fixed graph bounds. -/
theorem PowerComparison.low_bands (hL : Tendsto L atTop atTop)
    (h : PowerComparison x L b U (fun _ => translations x.F.charge c.hbar (-T,0))) :
    ∀ᶠ n in atTop, countScale L b n ≤ (L n)^(1/4 : ℝ) →
      ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        ∃ u, ‖U n v-u‖ ≤ (L n)^(-(1/4 : ℝ))*‖v‖ ∧
          x.F.energy.graphBound 1 u (4*(2 : ℝ)^j*‖v‖) ∧
          x.F.energy.graphBound 2 u (4*((2 : ℝ)^j)^2*‖v‖) := by
  obtain ⟨γ, hγ⟩ := h.price
  obtain ⟨k, _, hPrice⟩ := hγ (1/100) (by norm_num)
  have hGrow := Tendsto.eventually_ge_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/12)).comp hL) (2*(2 : ℝ)^k)
  filter_upwards [hL.eventually_ge_atTop 1, hPrice, hGrow] with n hn hPrice hGrow
  change 2*(2 : ℝ)^k ≤ (L n)^(1/12 : ℝ) at hGrow
  intro hCount j hj v hv
  let R := (2 : ℝ)^j
  let D := (2 : ℝ)^k*‖v‖
  have hl : 0 < L n := zero_lt_one.trans_le hn
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hD : ‖v‖ ≤ D := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  have hE : x.F.energy.nonnegative := (freeOrbit x.F c.quantum).positive
  have hCap : ∀ᵐ e ∂x.F.energy.law v, e ≤ 2*R-1 := hv.mono fun e he => by
    have heCap : 1+e ≤ 2*R := he.2.1
    linarith
  have hPower (m : ℝ) (hm : 0 ≤ m) :
      x.F.energy.graphBound m v ((2*R)^m*‖v‖) := by
    obtain ⟨y, hy, hyN⟩ := positivePower_of_upper_support x.F.energy hE hm
      (show 0 ≤ 2*R-1 by linarith) hCap
    exact ⟨y, hy, hyN.trans_eq (by rw [show 1+(2*R-1) = 2*R by ring])⟩
  have hInput : x.F.energy.graphBound k v (D*R^k) := by
    obtain ⟨y, hy, hyN⟩ := hPower k (Nat.cast_nonneg k)
    refine ⟨y, hy, hyN.trans_eq ?_⟩
    rw [Real.rpow_natCast, mul_pow]
    dsimp only [D]
    ring
  have hFree (m : ℝ) (hm : 0 ≤ m) :
      x.F.energy.graphBound m (cis (γ n) • x.F.free T v) ((2*R)^m*‖v‖) := by
    obtain ⟨y, hy, hyN⟩ := hPower m hm
    have hf := response_free_energyGraph m T hy
    exact graphBound_cis (γ n) ⟨x.F.free T y, hf.1, hf.2.le.trans hyN⟩
  have h₁ := hFree 1 (by norm_num)
  have h₂ := hFree 2 (by norm_num)
  rw [Real.rpow_one] at h₁
  rw [Real.rpow_two, mul_pow] at h₂
  obtain ⟨y, hy, hyN⟩ := h₁
  refine ⟨cis (γ n) • x.F.free T v, ?_, ⟨y, hy, hyN.trans ?_⟩, ?_⟩
  · have herr := hPrice hR hj hD hInput
    rw [translations_time] at herr
    have hb := strength_le_of_count hl hCount
    have hCost : (L n)^(1/100 : ℝ)*(|b n| * R + (L n)⁻¹) ≤
        2*(L n)^(-(1/3 : ℝ)) := by
      rw [mul_add, two_mul]
      apply add_le_add
      · calc
          _ ≤ (L n)^(1/100 : ℝ)*((L n)^(-(3/8 : ℝ))*(L n)^(1/100 : ℝ)) := by
            gcongr
          _ ≤ _ := by
            rw [← Real.rpow_add hl, ← Real.rpow_add hl]
            exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      · rw [← Real.rpow_neg_one, ← Real.rpow_add hl]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    calc
      _ ≤ (L n)^(1/100 : ℝ)*(|b n| * R + (L n)⁻¹)*D := herr
      _ ≤ 2*(L n)^(-(1/3 : ℝ))*D :=
        mul_le_mul_of_nonneg_right hCost ((norm_nonneg _).trans hD)
      _ = (L n)^(-(1/3 : ℝ))*(2*(2 : ℝ)^k)*‖v‖ := by dsimp only [D]; ring
      _ ≤ (L n)^(-(1/3 : ℝ))*(L n)^(1/12 : ℝ)*‖v‖ := by gcongr
      _ = _ := by rw [← Real.rpow_add hl]; norm_num
  · change 2*R*‖v‖ ≤ 4*R*‖v‖
    gcongr
    norm_num
  · norm_num at h₂
    exact h₂

private theorem vacuum_graphBound (m : ℝ) : x.F.energy.graphBound m x.o 1 :=
  ⟨x.o, vacuum_power x m, (vacuum_norm x).le⟩

/-- A single inverse phase aligns the vacuum at every fixed energy order. -/
theorem PowerComparison.vacuum_power (hL : Tendsto L atTop atTop)
    (h : PowerComparison x L b U (fun _ => translations x.F.charge c.hbar (-T,0)))
    {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1/8) :
    ∃ α : ℕ → ℂ, (∀ n, ‖α n‖ = 1) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, |b n| ≤ (L n)^(-δ) →
        x.F.energy.graphBound k (α n • U n x.o - x.o) ((L n)^(-(δ/2))) := by
  obtain ⟨γ,hγ⟩ := h.price
  have hLoss : 0 < δ/10 := by positivity
  obtain ⟨q, _, hPrice⟩ := hγ (δ/10) hLoss
  let α (n : ℕ) := cis (-(γ n))
  have hα (n : ℕ) : ‖α n‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  refine ⟨α, hα, ?_⟩
  intro k
  let N := 4*(k+1)
  let σ : ℝ := δ/(4*(k+1))
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  obtain ⟨p, _, hGraph⟩ := h.graph N (by dsimp only [N]; omega) (δ/10) hLoss
  have hGrow := Tendsto.eventually_ge_atTop
    ((tendsto_rpow_atTop (show 0 < δ/20 by positivity)).comp hL) (2 : ℝ)
  filter_upwards [hL.eventually_ge_atTop 1, hPrice, hGraph, hGrow]
    with n hn hPrice hGraph hGrow
  change (2 : ℝ) ≤ (L n)^(δ/20) at hGrow
  intro hb
  have hl : 0 < L n := zero_lt_one.trans_le hn
  have hGrow' : (2 : ℝ) ≤ (L n)^(δ/10) :=
    hGrow.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have hInput (m : ℕ) : x.F.energy.graphBound m x.o (1*(1:ℝ)^m) := by
    simpa only [one_pow, mul_one] using (vacuum_graphBound (x := x) m)
  have hClose := hPrice (R := 1) le_rfl (Real.one_le_rpow hn (by norm_num))
    (vacuum_norm x).le (hInput q)
  rw [translations_time, free_vacuum, mul_one, mul_one] at hClose
  have hAligned : α n • (U n x.o - cis (γ n) • x.o) = α n • U n x.o - x.o := by
    rw [smul_sub, smul_smul, show α n * cis (γ n) = 1 from cis_neg_mul _, one_smul]
  let v := α n • U n x.o - x.o
  have hNorm : ‖v‖ ≤ (L n)^(-(4*δ/5)) := by
    dsimp only [v]
    rw [← hAligned, norm_smul, hα, one_mul]
    refine hClose.trans ?_
    calc
      _ ≤ 2*(L n)^(-(9*δ/10)) := by
        rw [mul_add, two_mul]
        apply add_le_add
        · calc
            _ ≤ (L n)^(δ/10)*(L n)^(-δ) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
            _ = _ := by rw [← Real.rpow_add hl]; congr 1; ring
        · rw [← Real.rpow_neg_one, ← Real.rpow_add hl]
          exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      _ ≤ (L n)^(δ/10)*(L n)^(-(9*δ/10)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hl]; congr 1; ring
  have hTop := hGraph (R := 1) le_rfl (Real.one_le_rpow hn (by norm_num))
    (vacuum_norm x).le (hInput p)
  simp only [one_pow, mul_one] at hTop
  obtain ⟨y, hy, hyN⟩ := graphBound_cis (-(γ n)) hTop
  have hσN : σ*(N : ℝ) = δ := by
    dsimp only [σ, N]
    push_cast
    field_simp
  have hTop' : x.F.energy.graphBound N v ((L n)^(-(4*δ/5))*((L n)^σ)^N) := by
    refine ⟨y-x.o, graphSub hy (Fields.vacuum_power x N), ?_⟩
    calc
      _ ≤ (L n)^(δ/10)+1 :=
        (norm_sub_le _ _).trans (add_le_add hyN (vacuum_norm x).le)
      _ ≤ 2*(L n)^(δ/10) := by
        rw [two_mul]
        exact add_le_add_right (Real.one_le_rpow hn hLoss.le) _
      _ ≤ (L n)^(δ/10)*(L n)^(δ/10) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hl, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, hσN,
          ← Real.rpow_add hl]
        congr 1
        ring
  have hkN : (k : ℝ) ≤ N := by
    exact_mod_cast (show k ≤ N by dsimp only [N]; omega)
  obtain ⟨z, hz, hzN⟩ := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive
    (Real.one_le_rpow hn hσ.le) hNorm hTop' (Nat.cast_nonneg k) hkN
  have hσk : σ*(k : ℝ) ≤ δ/4 := by
    have hk : (k : ℝ) ≤ k+1 := by linarith
    calc
      σ*(k : ℝ) ≤ σ*(k+1) := mul_le_mul_of_nonneg_left hk hσ.le
      _ = δ/4 := by dsimp only [σ]; field_simp
  refine ⟨z, hz, hzN.trans ?_⟩
  calc
    _ = 2*(L n)^(-(4*δ/5) + σ*(k : ℝ)) := by
      rw [← Real.rpow_mul hl.le, mul_assoc, ← Real.rpow_add hl]
    _ ≤ 2*(L n)^(-(11*δ/20)) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by norm_num)
    _ ≤ (L n)^(δ/20)*(L n)^(-(11*δ/20)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hl]; congr 1; ring

theorem PowerComparison.vacuum (hL : Tendsto L atTop atTop)
    (h : PowerComparison x L b U (fun _ => translations x.F.charge c.hbar (-T,0))) :
    ∃ α : ℕ → ℂ, (∀ n, ‖α n‖ = 1) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(1/8 : ℝ)) →
        x.F.energy.graphBound k (α n • U n x.o - x.o) ((L n)^(-(1/16 : ℝ))) := by
  convert h.vacuum_power hL (by norm_num : (0 : ℝ) < 1/8) le_rfl using 1
  norm_num

/-- The vacuum lies in the first retained outgoing band at large scales. -/
theorem powerComparison_vacuum_band (x : Realized c) (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, rareReturnOutgoingBand x.F.energy x.o ((2 : ℝ)^0) ((L n)^(9/10 : ℝ)) := by
  have hE : ∀ᵐ e ∂x.F.energy.law x.o, e = 0 := by
    rw [show x.o = x.F.o from x.Q.vacuum]
    exact (eigenLaw x.F.energy 0 x.F.o).mp (by simpa only [zero_smul] using vacuum_energy x.F)
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  filter_upwards [hE] with e he
  rw [he, add_zero, pow_zero, mul_one]
  exact ⟨le_rfl, by norm_num, Real.one_le_rpow hn (by norm_num)⟩

end QG.Scalar.Dynamics.Radiation
