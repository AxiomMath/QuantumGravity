import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftInsertionPower

/-! Rapid comoving graph estimates for the first physical radial energy insertion. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private softReached_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReached
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private softBand_cap_power from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBand
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private graphBound_add_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softEnergy_insertion_norm (D U : Unitary x.H x.H)
    {v a u err e : x.H.E}
    (ha : Graph x.F.energy.operator (D v) (D a))
    (he : Graph x.F.energy.operator (U (D v)) (U (D (a+err))))
    (hu : Graph x.F.energy.operator (D v) u)
    (he' : Graph x.F.energy.operator (U (D v)) (U u+e)) :
    ‖err‖ = ‖e‖ := by
  have h := graphUnique he (graphUnique hu ha ▸ he')
  simp only [map_add] at h
  rw [← add_left_cancel h, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

set_option maxHeartbeats 2000000 in
/-- The radial energy insertion has the same inverse-power price in every
fixed comoving graph when the incident column is controlled at a higher order. -/
theorem softEnergy_reached_radial_graph (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    ∃ ε > (0 : ℝ), ∀ M : ℕ → ℝ, (∀ j, 0 ≤ M j) →
      ∀ (m : ℕ) {ξ : ℝ}, 0 < ξ → ξ < 1 → ∃ k : ℕ, m ≤ k ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ j, xNorm j y ≤ M j) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
      ∀ {v : x.H.E} {H : ℝ}, x.F.energy.graphBound k v H →
      let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
      ∀ {a : x.H.E}, Graph x.F.energy.operator (D v) (D a) →
        ∃ err, Graph x.F.energy.operator (f.radial (D v)) (f.radial (D (a+err))) ∧
          x.F.energy.graphBound m err (L^(-3+ξ)*H) := by
  have hOne : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 := by
    simpa only [Nat.cast_one] using (hOrders 1).1
  obtain ⟨ε₁,hε₁,hBand⟩ := softEnergy_radial_band R₀ S hF hControl hLower hUpper hOne
  obtain ⟨ε₂,hε₂,hSmooth⟩ := softEnergy_radial_smooth R₀ S hF
    (hLower (1/2) (by norm_num) (by norm_num)) hUpper hOne
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro M hM m ξ hξ hξ₁
  let δ := ξ/(8*((m:ℝ)+1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨q₀,hq₀⟩ := exists_nat_ge (8/δ)
  let q := max q₀ (3*m+3)
  have hqm : m ≤ q := (by omega : m ≤ 3*m+3).trans (le_max_right _ _)
  have hqM : 3*(m:ℝ)+3 ≤ (q:ℝ) := by exact_mod_cast le_max_right q₀ (3*m+3)
  have hδq : 8 ≤ δ*(q:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hq₀.trans (Nat.cast_le.mpr (le_max_left _ _)))
  have hδm : δ*(m:ℝ) ≤ ξ/8 := by
    have hEq : δ * (8*((m:ℝ)+1)) = ξ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let η := ξ/(1000*((q:ℝ)+1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηq : η*(1000*((q:ℝ)+1)) = ξ := div_mul_cancel₀ _ (by positivity)
  have hη₀ : η ≤ 1/100 := by nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) q)]
  have hηloss : 3*η ≤ ξ/8 := by nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) q)]
  have hηpoly : 4*η*(2*(q:ℝ)+1) ≤ 1 := by nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) q)]
  let J := 8*(m:ℝ)+10
  obtain ⟨k,hk⟩ := exists_nat_ge ((m:ℝ)+1+J/η)
  have hkm : m+1 ≤ k := by
    exact_mod_cast (le_add_of_nonneg_right (by dsimp only [J]; positivity)).trans hk
  have hGap : J ≤ η*((k:ℝ)-(m+1:ℕ)) := by
    rw [mul_comm]
    apply (div_le_iff₀ hη).mp
    push_cast
    linarith
  have hGap₀ : J ≤ η*((k:ℝ)-(0:ℕ)) := by
    rw [Nat.cast_zero]
    exact hGap.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Nat.cast_nonneg (m+1)) _) hη.le)
  obtain ⟨C,hC,hPower⟩ := softEnergy_insertion_power S hF hd₀ q hRadial hRadialInv
    (hOrders (q+1)).1 (hOrders q).2
  obtain ⟨C',hC',hTailPower⟩ := softEnergy_insertion_power S hF hd₀ m hRadial hRadialInv
    (hOrders (m+1)).1 (hOrders m).2
  obtain ⟨K,hK,hRapid⟩ := hSmooth M hM hη (12*m+5)
  refine ⟨k, (Nat.le_succ m).trans hkm, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), hBand M hM (show 0 < ξ/8 by positivity),
    hRapid, softLabel_maximum M,
    softLabel_radius c M hM (q+3) hη, softLabel_radius c M hM (q+2) hη,
    softLabel_radius c M hM (q+3) (show (0:ℝ) < 1 by norm_num),
    softLabel_radius c M hM (q+2) (show (0:ℝ) < 1 by norm_num),
    softLabel_radius c M hM (m+3) (show (0:ℝ) < 1 by norm_num),
    softLabel_radius c M hM (m+2) (show (0:ℝ) < 1 by norm_num),
    eventually_ge_atTop (C*(2:ℝ)^(2*q+1)), eventually_ge_atTop C',
    eventually_ge_atTop K,
    (tendsto_rpow_atTop (show 0 < ξ/2 by positivity)).eventually_ge_atTop 3]
      with L hL₂ hBand hRapid hMax hSmall₁ hSmall₂ hLarge₁ hLarge₂ hTail₁ hTail₂
        hCabs hC'abs hKabs hAbsorb
  intro y hy hY hAmp hStage v H hTop D a ha
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  let g := L • toAmp c y
  let d := 1+L^2*normAmp y^2
  let r := L^η
  let I := Icc (0:ℝ) r
  let w := E.P I v
  let z := E.P Iᶜ v
  have hL : 1 ≤ L := (by norm_num : (1:ℝ) ≤ 2).trans hL₂
  have hLp := zero_lt_one.trans_le hL
  have hInv : L⁻¹ ≤ 1 := (inv_le_one₀ hLp).mpr hL
  have hOneR : 1 ≤ r := Real.one_le_rpow hL hη.le
  have hrTop : r ≤ L^(91/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hw : boundedEnergy x r w := by
    change (E.P (Iic r) * E.P I) v = w
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc, inter_eq_right.mpr (fun _ h => h.2)]
  have hvN : ‖v‖ ≤ H := by
    obtain ⟨b,hb,hbN⟩ := hTop
    exact (powerExpansive hE (Nat.cast_nonneg k) hb).trans hbN
  have hH := (norm_nonneg v).trans hvN
  have hwN : ‖w‖ ≤ H := (response_projection_contract E measurableSet_Icc v).trans hvN
  have hTop' : E.graphBound k v (H*(1:ℝ)^k) := by simpa only [one_pow,mul_one] using hTop
  have hzN : ‖z‖ ≤ L^(-J)*H := by
    obtain ⟨u,hu,huN⟩ := softReached_tail E hE hL (by norm_num : (1:ℝ) ≤ 1)
      hH (Nat.zero_le k) hGap₀ hTop'
    rw [Nat.cast_zero,powerZero] at hu
    have hzu : z = u := by simpa only [z,I,r,one_mul] using hu
    rw [hzu]
    simpa only [one_pow,mul_one] using huN
  have hzP : E.graphBound (↑(m+1 : ℕ)) z ((L^(-J)*H)*(L^(4:ℕ))^(m+1)) := by
    obtain ⟨u,hu,huN⟩ := softReached_tail E hE hL (by norm_num : (1:ℝ) ≤ 1)
      hH hkm hGap hTop'
    refine ⟨u, ?_, ?_⟩
    · simpa only [z,I,r,one_mul] using hu
    · simpa only [one_pow,mul_one] using huN.trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hL)))
  have hdMax : d ≤ L^(3:ℕ) := by
    rw [← Real.rpow_natCast L 3]
    exact hMax hY
  have hdLarge : d*L ≤ L^(4:ℕ) :=
    (mul_le_mul_of_nonneg_right hdMax hLp.le).trans_eq (by ring)
  have hrLarge : 1+r ≤ L^(4:ℕ) := by
    have hrL : r ≤ L := by
      rw [← Real.rpow_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have hLsq : 1+L ≤ L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL₂) hLp.le]
    exact (add_le_add le_rfl hrL).trans (hLsq.trans (pow_le_pow_right₀ hL (by decide)))
  have hg : Amplitude g := line_valid hAmp L
  obtain ⟨_,hPair,hTailW₁,hTailN₁⟩ := hTail₁ hy hY hAmp
  obtain ⟨_,_,hTailW₂,hTailN₂⟩ := hTail₂ hy hY hAmp
  have hPairLarge : 1+(pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ L^(4:ℕ) := by
    rw [hPair]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ d) hL).trans hdLarge
  have hSqrtLarge : Real.sqrt (d*L^(1:ℝ)) ≤ Real.sqrt (L^(4:ℕ)) :=
    Real.sqrt_le_sqrt (by rwa [Real.rpow_one])
  obtain ⟨az,ez,haz,hez,hezP⟩ := hTailPower hLp (one_le_pow₀ hL) hg hPairLarge
    hTailW₁ (hTailN₁.trans hSqrtLarge) hTailW₂ (hTailN₂.trans hSqrtLarge) hzN hzP
  have hezP' : E.graphBound m ez (L^(-4:ℝ)*H) := by
    apply graphBound_mono_carry E hezP
    calc
      _ ≤ L*1*(L^(-J)*H)*(L^(4:ℕ))^(2*m+1) := by gcongr
      _ = L^(-5:ℝ)*H := by
        rw [← pow_mul, ← Real.rpow_natCast L, mul_one]
        have hEq : L*L^(-J)*L^((4*(2*m+1):ℕ):ℝ) = L^(-5:ℝ) := by
          nth_rw 1 [← Real.rpow_one L]
          rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
          congr 1
          dsimp only [J]
          push_cast
          ring
        rw [← hEq]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hH
  have hLow : ∃ aw ew, Graph E.operator (D w) (D aw) ∧
      Graph E.operator (f.radial (D w)) (f.radial (D (aw+ew))) ∧
      E.graphBound m ew (2*L^(-3+ξ/2)*H) := by
    by_cases hd : L^(3*η) ≤ d
    · obtain ⟨_,_,hW₁,hN₁⟩ := hLarge₁ hy hY hAmp
      obtain ⟨_,_,hW₂,hN₂⟩ := hLarge₂ hy hY hAmp
      have hInput := graphBound_mono_carry E (softBand_cap_power (zero_le_one.trans hOneR)
        hrLarge (q+1) hw) (mul_le_mul_of_nonneg_right hwN (by positivity))
      obtain ⟨aw,ew,haw,hew,hewHigh⟩ := hPower hLp (one_le_pow₀ hL) hg hPairLarge
        hW₁ (hN₁.trans hSqrtLarge) hW₂ (hN₂.trans hSqrtLarge) hwN hInput
      have hCap₂ : r ≤ d*L^(-η) := by
        rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLp _)]
        dsimp only [r]
        rw [← Real.rpow_add hLp]
        exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans hd
      have hLarge : L^η < d :=
        (Real.rpow_lt_rpow_of_exponent_lt (lt_of_lt_of_le (by norm_num) hL₂) (by linarith)).trans_le hd
      obtain ⟨u,e,hu,he,heN⟩ := hRapid hy hY hAmp
        (hStage.trans (min_le_right _ _)) hLarge
        (boundedEnergy_mono (le_min hCap₂ hrTop) hw)
      have hNorm : ‖ew‖ ≤ L^(-(12*(m:ℝ)+4))*H := by
        rw [softEnergy_insertion_norm D f.radial haw hew hu he]
        refine heN.trans ?_
        calc
          _ ≤ L*L^(-((12*m+5:ℕ):ℝ))*H := by gcongr
          _ = _ := by
            nth_rw 1 [← Real.rpow_one L]
            rw [← Real.rpow_add hLp]
            congr 2
            push_cast
            ring
      have hHigher : E.graphBound q ew ((L^(-(12*(m:ℝ)+4))*H)*(L^(12:ℝ))^q) := by
        apply graphBound_mono_carry E hewHigh
        have hC' : C ≤ L := (le_mul_of_one_le_right (zero_le_one.trans hC)
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hCabs
        calc
          _ ≤ L*1*H*(L^(4:ℕ))^(2*q+1) := by gcongr
          _ = L^(8*(q:ℝ)+5)*H := by
            rw [← pow_mul, mul_one, ← Real.rpow_natCast L]
            nth_rw 1 [← Real.rpow_one L]
            have hExp : (1:ℝ) + (↑(4 * (2*q+1) : ℕ) : ℝ) = 8*(q:ℝ)+5 := by
              push_cast
              ring
            calc
              _ = (L^(1:ℝ) * L^((4*(2*q+1):ℕ):ℝ))*H := by ring
              _ = _ := by rw [← Real.rpow_add hLp, hExp]
          _ ≤ _ := by
            have hExp : 8*(q:ℝ)+5 ≤ -(12*(m:ℝ)+4)+12*(q:ℝ) := by linarith
            rw [← Real.rpow_mul_natCast hLp.le]
            calc
              _ ≤ L^(-(12*(m:ℝ)+4)+12*(q:ℝ))*H :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL hExp) hH
              _ = _ := by rw [Real.rpow_add hLp]; ring
      have hInterp := softBall_intermediate E hE (Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 12))
        hNorm hHigher (Nat.cast_nonneg m) (Nat.cast_le.mpr hqm)
      refine ⟨aw,ew,haw,hew,graphBound_mono_carry E hInterp ?_⟩
      calc
        _ = 2*L^(-4:ℝ)*H := by
          rw [← Real.rpow_mul hLp.le]
          have hExp : -(12*(m:ℝ)+4)+12*(m:ℝ) = -4 := by ring
          calc
            _ = 2*(L^(-(12*(m:ℝ)+4))*L^(12*(m:ℝ)))*H := by ring
            _ = _ := by rw [← Real.rpow_add hLp, hExp]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hH
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num)
    · let ρ := 2*L^(4*η)
      have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le (by norm_num)
        (Real.one_le_rpow hL (by positivity))
      have h1r : 1+r ≤ ρ := by
        refine (show 1+r ≤ 2*r by linarith).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num)
      have hdρ : d*L^η ≤ ρ := calc
        _ ≤ L^(3*η)*L^η := mul_le_mul_of_nonneg_right (le_of_not_ge hd) (by positivity)
        _ = L^(4*η) := by rw [← Real.rpow_add hLp]; congr 1; ring
        _ ≤ _ := by dsimp only [ρ]; linarith [Real.rpow_nonneg hLp.le (4*η)]
      have hPairρ : 1+(pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ ρ := by
        rw [hPair]
        exact (le_mul_of_one_le_right (by positivity : 0 ≤ d) (Real.one_le_rpow hL hη.le)).trans hdρ
      obtain ⟨_,_,hW₁,hN₁⟩ := hSmall₁ hy hY hAmp
      obtain ⟨_,_,hW₂,hN₂⟩ := hSmall₂ hy hY hAmp
      have hInput := graphBound_mono_carry E (softBand_cap_power (zero_le_one.trans hOneR)
        h1r (q+1) hw) (mul_le_mul_of_nonneg_right hwN (by positivity))
      obtain ⟨aw,ew,haw,hew,hewHigh⟩ := hPower hLp hρ hg hPairρ
        hW₁ (hN₁.trans (Real.sqrt_le_sqrt hdρ)) hW₂ (hN₂.trans (Real.sqrt_le_sqrt hdρ)) hwN hInput
      obtain ⟨u,e,hu,he,heN⟩ := hBand hy hY hAmp
        (hStage.trans (min_le_left _ _)) hOneR hrTop hw
      have hNorm : ‖ew‖ ≤ L^(-3+ξ/4)*H := by
        rw [softEnergy_insertion_norm D f.radial haw hew hu he]
        refine heN.trans ((mul_le_mul_of_nonneg_left hwN (by positivity)).trans ?_)
        dsimp only [r]
        rw [← Real.rpow_mul_natCast hLp.le, ← Real.rpow_add hLp, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hH
      have hHigher : E.graphBound q ew ((L^(-3+ξ/4)*H)*(L^δ)^q) := by
        apply graphBound_mono_carry E hewHigh
        calc
          _ ≤ C*1*H*ρ^(2*q+1) := by gcongr
          _ = (C*(2:ℝ)^(2*q+1))*L^(4*η*(2*(q:ℝ)+1))*H := by
            dsimp only [ρ]
            rw [mul_pow, ← Real.rpow_mul_natCast hLp.le]
            push_cast
            ring
          _ ≤ L*L^(1:ℝ)*H := mul_le_mul_of_nonneg_right
            (mul_le_mul hCabs (Real.rpow_le_rpow_of_exponent_le hL hηpoly) (by positivity) hLp.le) hH
          _ ≤ _ := by
            have hExp : (2:ℝ) ≤ -3+ξ/4+δ*(q:ℝ) := by linarith
            rw [← Real.rpow_mul_natCast hLp.le]
            calc
              _ = L^(2:ℝ)*H := by
                rw [show (2:ℝ) = 1 + 1 by norm_num, Real.rpow_add hLp, Real.rpow_one]
              _ ≤ L^(-3+ξ/4+δ*(q:ℝ))*H :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL hExp) hH
              _ = _ := by rw [Real.rpow_add hLp]; ring
      have hInterp := softBall_intermediate E hE (Real.one_le_rpow hL hδ.le)
        hNorm hHigher (Nat.cast_nonneg m) (Nat.cast_le.mpr hqm)
      refine ⟨aw,ew,haw,hew,graphBound_mono_carry E hInterp ?_⟩
      calc
        _ = 2*L^(-3+ξ/4+δ*(m:ℝ))*H := by
          rw [← Real.rpow_mul hLp.le]
          calc
            _ = 2*(L^(-3+ξ/4)*L^(δ*(m:ℝ)))*H := by ring
            _ = _ := by rw [← Real.rpow_add hLp]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hH
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num)
  obtain ⟨aw,ew,haw,hew,hewP⟩ := hLow
  have hSplit : w+z = v := response_projection_complement I measurableSet_Icc v
  have hIn := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp haw) (graphMem.mp haz))
  rw [← map_add D w z, hSplit, ← map_add] at hIn
  have haEq : aw+az = a := D.injective (graphUnique hIn ha)
  have hOut := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hew) (graphMem.mp hez))
  rw [← map_add f.radial (D w) (D z), ← map_add D w z, hSplit, ← map_add,
    ← map_add, show aw+ew+(az+ez) = (aw+az)+(ew+ez) by abel, haEq] at hOut
  refine ⟨ew+ez,hOut,graphBound_mono_carry E (graphBound_add_rare hewP hezP') ?_⟩
  calc
    _ ≤ 2*L^(-3+ξ/2)*H + L^(-3+ξ/2)*H :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hH)
    _ = 3*L^(-3+ξ/2)*H := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hH
      rw [show L^(-3+ξ) = L^(ξ/2)*L^(-3+ξ/2) by
        rw [← Real.rpow_add hLp]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right hAbsorb (by positivity)

end QG.Scalar.Dynamics.Radiation
