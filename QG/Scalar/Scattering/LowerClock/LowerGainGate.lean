import QG.Scalar.Scattering.LowerClock.LowerGainAdjusted
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceWeight

/-! Rapid occupation decay of the gate contributions to the exact splice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Fields Canonical LogMass Recognition

open private rareReturn_countSlice_wave from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing
open private rareReturn_weightCore from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalWeight
open private rareReturn_weight_gate from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceWeight
open private rareReturn_bandSymbol_bb from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private lowerClock_countProjection lowerClock_countProjection_wave lowerClock_countProjection_energy
  lowerClock_countCap from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ} {w : ℕ → Option ℝ}

private theorem lowerGain_sharp_count (n : ℕ) (u : x.H.E) :
    x.F.number.P {(n : ℝ)} u = u ↔ ∀ m : ℕ, m ≠ n → ∀ᵐ k ∂volume, x.F.wave m u k = 0 := by
  constructor
  · intro hu m hm
    have hw := rareReturn_countSlice_wave n m u
    change ∀ᵐ k ∂volume, x.F.wave m (x.F.number.P {(n : ℝ)} u) k =
      if m = n then x.F.wave m u k else 0 at hw
    simpa only [hu, ite_eq_right hm] using hw
  · intro hu
    apply wave_extensionality x.F
    intro m
    by_cases hm : m = n
    · filter_upwards [rareReturn_countSlice_wave n m u] with k hk
      exact hk.trans (ite_eq_left hm)
    · filter_upwards [rareReturn_countSlice_wave n m u, hu m hm] with k hk hz
      exact (hk.trans (ite_eq_right hm)).trans hz.symm

private theorem lowerGain_gate_sharp {n : ℕ} {u : x.H.E} (B : ℝ)
    (hu : x.F.number.P {(n : ℝ)} u = u) :
    x.F.number.P {(n : ℝ)} (LowerClock.gate x B u) = LowerClock.gate x B u := by
  apply (lowerGain_sharp_count n _).mpr
  intro m hm
  filter_upwards [LowerClock.gate_wave x B m u, (lowerGain_sharp_count n u).mp hu m hm]
    with k hk hz
  rw [hk, hz, ite_self]

private theorem lowerGain_weight_sharp {n : ℕ} {u : x.H.E} (B : ℝ)
    (hu : x.F.number.P {(n : ℝ)} u = u) :
    x.F.number.P {(n : ℝ)} (rareReturn_lowerWeight x B 1 u) = rareReturn_lowerWeight x B 1 u := by
  apply (lowerGain_sharp_count n _).mpr
  intro m hm
  filter_upwards [fock_energy_bounded_wave x.F (rareReturn_bandSymbol_bb B zero_le_one) m u,
    (lowerGain_sharp_count n u).mp hu m hm] with k hk hz
  rw [rareReturn_lowerWeight, hk, hz, smul_zero]

private theorem lowerGain_gate_sharp_projection {n : ℕ} {u : x.H.E}
    (hn : 2 ≤ n) (hu : x.F.number.P {(n : ℝ)} u = u) :
    LowerClock.gate x B u = lowerClock_countProjection B n u := by
  apply wave_extensionality x.F
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [LowerClock.gate_wave x B n u, lowerClock_countProjection_wave B n n u]
      with k hg hp
    rw [hg, hp]
    simp only [hn, true_and]
  · filter_upwards [LowerClock.gate_wave x B m u, lowerClock_countProjection_wave B n m u,
      (lowerGain_sharp_count n u).mp hu m hm] with k hg hp hz
    rw [hg, hp, hz, ite_self]
    simp only [hm, false_and, ite_false]

private theorem lowerGain_exp_count_le (r n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (Real.exp 1 * (r.factorial : ℝ)) / ((n : ℝ)+1)^r := by
  have hval := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos r)).mp
    (Real.pow_div_factorial_le_exp ((n : ℝ)+1) (by positivity) r)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ((n : ℝ)+1)^r * Real.exp (-(n : ℝ)) := mul_comm _ _
    _ ≤ (Real.exp ((n : ℝ)+1) * (r.factorial : ℝ)) * Real.exp (-(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hval (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_right_comm, ← Real.exp_add]
      congr 2
      ring

private theorem lowerGain_adjusted_sharp (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A) (r : ℕ) :
    ∃ J ≥ (0 : ℝ), ∀ (n : ℕ) (u : x.H.E), x.F.number.P {(n : ℝ)} u = u →
      ‖G.op u‖ ≤ J / ((n : ℝ)+1)^r * ‖u‖ := by
  obtain ⟨η, hη, M, hM, hbound⟩ :=
    lowerGain_adjusted_uniform G hA hS hrows hgain (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt (c.mass / ε)
  let k := max 2 m
  let L := Real.exp 1 * (r.factorial : ℝ)
  let J₀ := ‖G.op‖ * ((k : ℝ)+1)^r
  let J₁ := M * c.mass * L
  have hJ₀ : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  have hJ₁ : 0 ≤ J₁ := by dsimp only [J₁, L]; positivity [planck_pos c]
  refine ⟨J₀ + J₁, by positivity, ?_⟩
  intro n u hu
  let D := ((n : ℝ)+1)^r
  have hD : 0 < D := by dsimp only [D]; positivity
  by_cases hn : k ≤ n
  · have hn₂ : 2 ≤ n := (le_max_left 2 m).trans hn
    have hnn : (n : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    let e := c.mass * Real.exp (-(n : ℝ))
    have he : 0 < e := mul_pos (planck_pos c) (Real.exp_pos _)
    have hm' : c.mass / ε < (n : ℝ) := hm.trans_le (Nat.cast_le.mpr ((le_max_right 2 m).trans hn))
    have hcap : e ≤ ε := by
      dsimp only [e]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hm'' := (div_lt_iff₀ hε).mp hm'
      calc
        c.mass ≤ ε * ((n : ℝ)+1) := by nlinarith only [hm'', hε]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hε.le
    have hw : boundedEnergy x e (LowerClock.gate x B u) := by
      rw [lowerGain_gate_sharp_projection hn₂ hu]
      refine boundedEnergy_mono ?_ (lowerClock_countProjection_energy B (by omega) u)
      exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hnn)) (planck_pos c).le)
    have hpow : e^(2-(1/2 : ℝ)) ≤ e := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge he (hcap.trans (min_le_right _ _))
          (by norm_num : (1 : ℝ) ≤ 2-1/2))
    have hcomp : LowerClock.gate x B (G.op (LowerClock.gate x B u)) = G.op u :=
      DFunLike.congr_fun G.compressed u
    calc
      ‖G.op u‖ ≤ ‖G.op (LowerClock.gate x B u)‖ := by
        rw [← hcomp]
        exact lowerClock_gate_contract B _
      _ ≤ M * e^(2-(1/2 : ℝ)) * ‖LowerClock.gate x B u‖ :=
        hbound ⟨he, hcap.trans (min_le_left _ _)⟩ _ hw
      _ ≤ M * e * ‖u‖ := mul_le_mul (mul_le_mul_of_nonneg_left hpow hM)
        (lowerClock_gate_contract B u) (norm_nonneg _) (mul_nonneg hM he.le)
      _ ≤ M * (c.mass * (L / D)) * ‖u‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (lowerGain_exp_count_le r n) (planck_pos c).le) hM) (norm_nonneg _)
      _ = J₁ / D * ‖u‖ := by dsimp only [J₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left hJ₀) hD.le) (norm_nonneg _)
  · have hcrude : ‖G.op‖ ≤ (J₀ + J₁) / D := by
      apply (le_div_iff₀ hD).mpr
      refine le_trans (b := J₀) ?_ (le_add_of_nonneg_right hJ₁)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add (Nat.cast_le.mpr (le_of_not_ge hn)) le_rfl) r) (norm_nonneg _)
    exact (G.op.le_opNorm u).trans (mul_le_mul_of_nonneg_right hcrude (norm_nonneg _))

/-- The weighted splice commutator inherits sharp-occupation decay from the
total commutator for every prescribed inverse count power. -/
theorem lowerGain_splice_decay (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A) (g : GeneratorLaw p A true) (T : Carrier x ϑ w)
    (r : ℕ)
    (htotal : ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (u : collisionCoreSubmodule x),
      x.F.number.P {(n : ℝ)} u = u →
        let W := rareReturn_lowerWeight x B 1
        ‖W (LowerClock.totalAction g T B u) -
          LowerClock.totalAction g T B (rareReturn_weightCore (B := B) (by norm_num : (0 : ℝ) ≤ 1) u)‖ ≤
          C / ((n : ℝ)+1)^r * ‖(u : x.H.E)‖) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (u : collisionCoreSubmodule x),
      x.F.number.P {(n : ℝ)} u = u →
        let W := rareReturn_lowerWeight x B 1
        ‖W (lowerClock_spliceAction g T G u) -
          lowerClock_spliceAction g T G (rareReturn_weightCore (B := B) (by norm_num : (0 : ℝ) ≤ 1) u)‖ ≤
          C / ((n : ℝ)+1)^r * ‖(u : x.H.E)‖ := by
  obtain ⟨C, hC, htotal⟩ := htotal
  obtain ⟨J, hJ, hJbound⟩ := lowerGain_adjusted_sharp G hA hS hrows hgain r
  let W := rareReturn_lowerWeight x B 1
  let Wc := rareReturn_weightCore (B := B) (x := x) (q := 1) zero_le_one
  let P := LowerClock.gate x B
  let Pc := lowerClock_gateLinear (x := x) B
  let T₀ := LowerClock.totalAction g T B
  let Y := lowerClock_insideTotal g T B
  let X := lowerClock_spliceAction g T G
  refine ⟨2*C + 2*‖W‖*J, by positivity, ?_⟩
  intro n u hu
  let D := ((n : ℝ)+1)^r
  have hD : 0 < D := by dsimp only [D]; positivity
  have hp (v : collisionCoreSubmodule x) : Wc (Pc v) = Pc (Wc v) :=
    Subtype.ext (rareReturn_weight_gate (B := B) zero_le_one (v : x.H.E))
  have hPc : x.F.number.P {(n : ℝ)} (Pc u) = Pc u := lowerGain_gate_sharp B hu
  have hW : x.F.number.P {(n : ℝ)} (W u) = W u := lowerGain_weight_sharp B hu
  have hin : ‖W (Y u) - Y (Wc u)‖ ≤ C / D * ‖(u : x.H.E)‖ := by
    change ‖W (P (T₀ (Pc u))) - P (T₀ (Pc (Wc u)))‖ ≤ _
    rw [rareReturn_weight_gate (q := 1) zero_le_one, ← hp, ← map_sub]
    exact (lowerClock_gate_contract B _).trans ((htotal n (Pc u) hPc).trans
      (mul_le_mul_of_nonneg_left (lowerClock_gate_contract B _) (div_nonneg hC hD.le)))
  have hleft : ‖W (G.op u)‖ ≤ ‖W‖ * (J / D * ‖(u : x.H.E)‖) :=
    (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hJbound n u hu) (norm_nonneg _))
  have hright : ‖G.op (W u)‖ ≤ (J / D) * (‖W‖ * ‖(u : x.H.E)‖) :=
    (hJbound n (W u) hW).trans (mul_le_mul_of_nonneg_left (W.le_opNorm _) (div_nonneg hJ hD.le))
  have hsplit : W (X u) - X (Wc u) = (W (T₀ u) - T₀ (Wc u)) +
      ((W (G.op u) - G.op (W u)) - (W (Y u) - Y (Wc u))) := by
    change W (T₀ u + (G.op u - Y u)) - (T₀ (Wc u) + (G.op (W u) - Y (Wc u))) = _
    rw [map_add, map_sub]
    abel
  change ‖W (X u) - X (Wc u)‖ ≤ (2*C + 2*‖W‖*J) / D * ‖(u : x.H.E)‖
  rw [hsplit]
  calc
    _ ≤ ‖W (T₀ u) - T₀ (Wc u)‖ + ((‖W (G.op u)‖ + ‖G.op (W u)‖) + ‖W (Y u) - Y (Wc u)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)))
    _ ≤ (C / D) * ‖(u : x.H.E)‖ +
        ((‖W‖ * (J / D * ‖(u : x.H.E)‖) + (J / D) * (‖W‖ * ‖(u : x.H.E)‖)) +
          (C / D) * ‖(u : x.H.E)‖) :=
      add_le_add (htotal n u hu) (add_le_add (add_le_add hleft hright) hin)
    _ = _ := by ring

end QG.Scalar.Scattering
