import QG.Scalar.Scattering.LowerClock.LowerGainAdjusted
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight

/-! Small-energy commutator of the exact installed insertion with the lab energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Fields QG.Spectral Recognition Canonical LogMass RadialGroup

open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private rareReturn_totalColumn_support_norm rareReturn_gate_preservesEnergy
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalColumn
open private hardShiftHomogeneousGraph_of_cut from QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy
open private rareReturn_bandSymbol rareReturn_bandSymbol_bb
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ} {w : ℕ → Option ℝ} {full : Bool}

private theorem lowerGain_splice_action_small (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A) (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w) {δ C ρ : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ η > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ (N : ℕ) (u : collisionCoreSubmodule x), boundedEnergy x h u → finiteCount x N u →
        let v := lowerClock_spliceAction g T G u
        boundedEnergy x (Real.exp 1 * h) v ∧
          ‖v‖ ≤ M * ((N : ℝ)+1) * h^(2-ρ) * ‖(u : x.H.E)‖ := by
  obtain ⟨ε, hε, M₀, hM₀, hadj⟩ := lowerGain_adjusted_uniform G hA hS hrows hgain hρ hρ₁
  let M₁ := C * ‖T.op‖ * (1 + Real.exp 1 ^ 2 * 2 ^ 6) / 4
  let K := Real.exp ρ * ((6 : ℕ).factorial : ℝ) / ρ^6
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨min ε (min 1 (δ / Real.exp 1)),
    lt_min hε (lt_min zero_lt_one (div_pos hδ (Real.exp_pos 1))),
    M₀ + 2*M₁*K, by positivity, ?_⟩
  intro h hh N u hu hN v
  have hδ' : Real.exp 1 * h ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos 1)).mp
      ((hh.2.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hh₁ : h ≤ 1 := (hh.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hlog : h^ρ * (1 + |Real.log h|)^6 ≤ K := by
    simpa only [K, one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hh.1.le hh₁),
      Real.one_rpow, Real.log_one, abs_zero, add_zero, one_pow, mul_one] using
        (rpow_log_mass_le (U := 1) hρ hh.1 hh₁ le_rfl 6)
  have hpower : h^2 = h^(2-ρ) * h^ρ := by
    rw [← Real.rpow_add hh.1, sub_add_cancel]
    norm_num
  have hprice : h^2 * (1 + |Real.log h|)^6 ≤ K * h^(2-ρ) := by
    rw [hpower, mul_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hh.1.le _)
  have htotal := rareReturn_totalColumn_support_norm g T hscreen B hC hsmall hh.1 hδ' N u hu hN
  have hg := rareReturn_totalColumn_support_norm g T hscreen B hC hsmall hh.1 hδ' N
    (LowerClock.gateCore B u) (rareReturn_gate_preservesEnergy B hu) (LowerClock.gate_finiteCount x B hN)
  have hgate (a : x.H.E) : ‖LowerClock.gate x B a‖ ≤ ‖a‖ := lowerClock_gate_contract B a
  let P := x.F.energy.P (Iic (Real.exp 1*h))
  have hA₀ : P (G.op u) = G.op u := rareReturn_adjusted_boundedEnergy_all G hu
  have hT₀ : P (LowerClock.totalAction g T B u) = LowerClock.totalAction g T B u := htotal.1
  have hI₀ : P (lowerClock_insideTotal g T B u) = lowerClock_insideTotal g T B u :=
    rareReturn_gate_preservesEnergy B hg.1
  have hv : v = LowerClock.totalAction g T B u + (G.op u - lowerClock_insideTotal g T B u) := rfl
  refine ⟨?_, ?_⟩
  · change P v = v
    rw [hv, map_add, map_sub, hA₀, hT₀, hI₀]
  let R := h^2 * (1 + |Real.log h|)^6
  let n : ℝ := (N : ℝ)+1
  have hn : 1 ≤ n := by dsimp only [n]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hT : ‖LowerClock.totalAction g T B u‖ ≤ M₁ * n * R * ‖(u : x.H.E)‖ :=
    htotal.2.trans_eq (by dsimp only [M₁, n, R]; ring)
  have hI : ‖lowerClock_insideTotal g T B u‖ ≤ M₁ * n * R * ‖(u : x.H.E)‖ := by
    change ‖LowerClock.gate x B (LowerClock.totalAction g T B (LowerClock.gateCore B u))‖ ≤ _
    have hb := (hgate _).trans (hg.2.trans (mul_le_mul_of_nonneg_left (hgate _) (by positivity)))
    exact hb.trans_eq (by dsimp only [M₁, n, R]; ring)
  have hcap : M₁ * n * R * ‖(u : x.H.E)‖ ≤
      (M₁*K) * n * h^(2-ρ) * ‖(u : x.H.E)‖ := by
    calc
      _ ≤ M₁ * n * (K * h^(2-ρ)) * ‖(u : x.H.E)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice (by positivity))
          (norm_nonneg _)
      _ = _ := by ring
  have ha : ‖G.op u‖ ≤ M₀ * n * h^(2-ρ) * ‖(u : x.H.E)‖ := by
    refine (hadj ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ u hu).trans ?_
    nth_rw 1 [← mul_one M₀]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hM₀)
        (Real.rpow_nonneg hh.1.le _)) (norm_nonneg _)
  rw [hv]
  exact ((norm_add_le _ _).trans (add_le_add (hT.trans hcap)
    ((norm_sub_le _ _).trans (add_le_add ha (hI.trans hcap))))).trans_eq (by
      change _ = (M₀ + 2*M₁*K) * n * h^(2-ρ) * ‖(u : x.H.E)‖
      ring)

private theorem lowerGain_weight_mul_energy (B : ℝ) {q : ℝ} (hq : 0 ≤ q) (v : x.H.E) :
    rareReturn_lowerWeight x B q (rareReturn_lowerWeight x B 1 v) =
      rareReturn_lowerWeight x B (q+1) v := by
  have hsym : rareReturn_bandSymbol B q * rareReturn_bandSymbol B 1 =
      rareReturn_bandSymbol B (q+1) := by
    funext e
    by_cases he : e ∈ Icc 0 B
    · simp only [Pi.mul_apply, rareReturn_bandSymbol, indicator_of_mem he,
        radialFockEnergySymbol, zero_add, ← Complex.ofReal_mul]
      rw [Real.rpow_add_of_nonneg he.1 hq zero_le_one]
    · simp [rareReturn_bandSymbol, he]
  simp only [rareReturn_lowerWeight]
  rw [boundedMul x.F.energy (rareReturn_bandSymbol_bb B hq) (rareReturn_bandSymbol_bb B zero_le_one), hsym]

private theorem lowerGain_weight_preserves_sublevel {B q h : ℝ} (hq : 0 ≤ q)
    {u : x.H.E} (hu : boundedEnergy x h u) :
    boundedEnergy x h (rareReturn_lowerWeight x B q u) := by
  apply (boundedEnergy_iff h _).mpr
  intro n
  filter_upwards [fock_energy_bounded_wave x.F (rareReturn_bandSymbol_bb B hq) n u,
    (boundedEnergy_iff h u).mp hu n] with k hk hz hgt
  rw [rareReturn_lowerWeight, hk, hz hgt, smul_zero]

/-- The exact energy-insertion commutator gains (i+3-ρ) lab-energy powers,
with a linear occupation price and a bound uniform in signed time. -/
theorem lowerGain_insert_small (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op))
    {δ C ρ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (i : ℕ)
    (hW : ∀ q : ℝ, 0 ≤ q → ∃ K ≥ 0, ∀ t, |t| ≤ 1 → ∀ v,
      ‖rareReturn_lowerWeight x B q (F.run t v)‖ ≤ K * ‖rareReturn_lowerWeight x B q v‖) :
    ∃ η > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ (N : ℕ) {u : x.H.E}, boundedEnergy x h u → finiteCount x N u →
        ∀ {t : ℝ}, |t| ≤ 1 →
          let E := rareReturn_lowerWeight x B 1
          let W := rareReturn_lowerWeight x B (i : ℝ)
          ‖W (E (F.run t u) - F.run t (E u))‖ ≤
            C' * ((N : ℝ)+1) * h^((i : ℝ)+3-ρ) * ‖u‖ := by
  obtain ⟨η, hη, M, hM, haction⟩ :=
    lowerGain_splice_action_small G hA hS hrows hgain g T hscreen hδ hC hsmall hρ hρ₁
  let j : ℝ := (i : ℝ)
  have hj : 0 ≤ j := Nat.cast_nonneg _
  obtain ⟨K₀, hK₀, hW₀⟩ := hW j hj
  obtain ⟨K₁, hK₁, hW₁⟩ := hW (j+1) (by positivity)
  let M₀ := K₀ * (Real.exp 1)^j * M
  let M₁ := K₁ * (Real.exp 1)^(j+1) * M
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  refine ⟨η, hη, M₁ + M₀, by positivity, ?_⟩
  intro h hh N u hu hN t ht E W
  let n : ℝ := (N : ℝ)+1
  have hdisp (q K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K)
      (hprop : ∀ s, |s| ≤ 1 → ∀ v,
        ‖rareReturn_lowerWeight x B q (F.run s v)‖ ≤ K * ‖rareReturn_lowerWeight x B q v‖)
      {v : x.H.E} (hv : boundedEnergy x h v) (hvN : finiteCount x N v) :
      ‖rareReturn_lowerWeight x B q (F.run t v - v)‖ ≤
        (K * (Real.exp 1)^q * M) * n * h^(q+2-ρ) * ‖v‖ := by
    let a : collisionCoreSubmodule x := ⟨v, N, h, hv, hvN⟩
    let y := lowerClock_spliceAction g T G a
    obtain ⟨hy, hyn⟩ := haction hh N a hv hvN
    have hout : 0 ≤ Real.exp 1 * h := mul_nonneg (Real.exp_nonneg _) hh.1.le
    obtain ⟨z, hz, hzn⟩ := hardShiftHomogeneousGraph_of_cut hout hq hy
    have hyW : ‖rareReturn_lowerWeight x B q y‖ ≤ (Real.exp 1 * h)^q * ‖y‖ :=
      (rareReturn_lowerWeight_le_graph hq hz).trans hzn
    have hd := rareReturn_flow_weighted_displacement F (rareReturn_lowerWeight x B q) hprop
      (rareReturn_lowerClock_insert_derivative G hA hS hrows g T F hF a) ht
    have hpow : h^(q+2-ρ) = h^q * h^(2-ρ) := by
      rw [← Real.rpow_add hh.1]
      congr 1
      ring
    calc
      _ ≤ K * ‖rareReturn_lowerWeight x B q y‖ :=
        hd.trans (mul_le_of_le_one_left (mul_nonneg hK (norm_nonneg _)) ht)
      _ ≤ K * ((Real.exp 1 * h)^q * (M * n * h^(2-ρ) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hyW.trans (mul_le_mul_of_nonneg_left hyn
          (Real.rpow_nonneg hout _))) hK
      _ = _ := by rw [Real.mul_rpow (Real.exp_nonneg _) hh.1.le, hpow]; ring
  have huE : boundedEnergy x h (E u) := lowerGain_weight_preserves_sublevel zero_le_one hu
  have huEN : finiteCount x N (E u) := rareReturn_lowerWeight_count zero_le_one hN
  have huEn : ‖E u‖ ≤ h * ‖u‖ := by
    obtain ⟨z, hz, hzn⟩ := hardShiftHomogeneousGraph_of_cut hh.1.le zero_le_one hu
    exact (rareReturn_lowerWeight_le_graph zero_le_one hz).trans (by simpa only [Real.rpow_one] using hzn)
  have hfirst : ‖W (E (F.run t u - u))‖ ≤ M₁ * n * h^(j+3-ρ) * ‖u‖ := by
    change ‖rareReturn_lowerWeight x B j (rareReturn_lowerWeight x B 1 (F.run t u - u))‖ ≤ _
    rw [lowerGain_weight_mul_energy B hj]
    have hexp : j+1+2-ρ = j+3-ρ := by ring
    simpa only [hexp] using hdisp (j+1) K₁ (by positivity) hK₁ hW₁ hu hN
  have hsecond : ‖W (F.run t (E u) - E u)‖ ≤ M₀ * n * h^(j+3-ρ) * ‖u‖ := by
    calc
      _ ≤ M₀ * n * h^(j+2-ρ) * ‖E u‖ := hdisp j K₀ hj hK₀ hW₀ huE huEN
      _ ≤ M₀ * n * h^(j+2-ρ) * (h * ‖u‖) :=
        mul_le_mul_of_nonneg_left huEn (by positivity [Real.rpow_nonneg hh.1.le (j+2-ρ)])
      _ = _ := by
        have hexp : h^(j+3-ρ) = h^(j+2-ρ) * h := by
          have hj' : j+3-ρ = (j+2-ρ)+1 := by ring
          rw [hj', Real.rpow_add hh.1, Real.rpow_one]
        rw [hexp]
        ring
  have heq : E (F.run t u) - F.run t (E u) =
      E (F.run t u - u) - (F.run t (E u) - E u) := by
    rw [map_sub]
    abel
  rw [heq, map_sub]
  exact ((norm_sub_le _ _).trans (add_le_add hfirst hsecond)).trans_eq (by
    change _ = (M₁ + M₀) * n * h^(j+3-ρ) * ‖u‖
    ring)

end QG.Scalar.Scattering
