import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingBand
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialProductWeight

/-! Separate the count-uniform adjusted column from the linear count price of the total collision. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical ActiveBands LogMass

open private lowerClock_positiveSeries from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
open private hasSum_interleave from QG.Canonical.ActiveBands
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private rareReturn_totalColumn_support_norm rareReturn_gate_preservesEnergy
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalColumn
open private hardShiftHomogeneousGraph_of_cut from QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ} {w : ℕ → Option ℝ} {full : Bool}

private theorem rareReturn_adjusted_smallThreshold_uniform (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (ϑ : Cutoff) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {B : ℝ}, B ∈ Ioc 0 E →
      ∀ (G : LowerClockGatedOperator p A ϑ d B) (u : collisionCoreSubmodule x),
        ‖G.op u‖ ≤ C * B^(1-ρ) * ‖(u : x.H.E)‖ := by
  obtain ⟨C₀, hC₀, hord⟩ := rareReturn_ordinaryBand_uniform p d A hrows ϑ hρ hρ₁
  obtain ⟨E, hE, C₁, hC₁, hpos⟩ := rareReturn_positiveBand_uniform p d A hA hS ϑ hρ hρ₁
  let S := ∑' k : ℕ, 1 / ((k : ℝ)+1)^2
  have hS₀ : 0 ≤ S := tsum_nonneg fun k => div_nonneg zero_le_one (sq_nonneg _)
  let C := C₁ * S + C₁ * S + C₀
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨E, hE, C, hC, ?_⟩
  intro B hB G u
  have hcore (v : collisionCoreSubmodule x) :
      ‖⟪(v : x.H.E), G.op u⟫_ℂ‖ ≤ C * B^(1-ρ) * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖ := by
    let M := max u.property.choose v.property.choose
    have huM : finiteCount x M u := finiteCount_mono (le_max_left _ _) u.property.choose_spec.choose_spec.2
    have hvM : finiteCount x M v := finiteCount_mono (le_max_right _ _) v.property.choose_spec.choose_spec.2
    let U := LowerClock.cut x B M u
    let V := LowerClock.cut x B M v
    let f j := LowerClock.band p A ϑ d j M U V
    have h₀ := hord G.energy M u v
    have hs := G.entry M u v huM hvM
    have hf := lowerClock_positiveSeries (f := f) (hpos hB M u v)
    have hfull := hasSum_interleave (f := f) (hf true).1 (hf false).1
    rw [hs.unique hfull]
    have hn : ‖(∑' k, f (2*k+1)) + (∑' k, f ((2*k+1)+1)) + f 0‖ ≤ C * B^(1-ρ) * ‖U‖ * ‖V‖ := by
      calc
        _ ≤ (‖∑' k, f (2*k+1)‖ + ‖∑' k, f ((2*k+1)+1)‖) + ‖f 0‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (C₁ * B^(1-ρ) * ‖U‖ * ‖V‖) * S + (C₁ * B^(1-ρ) * ‖U‖ * ‖V‖) * S + C₀ * B^(1-ρ) * ‖U‖ * ‖V‖ :=
          add_le_add (add_le_add (hf true).2 (hf false).2) h₀
        _ = _ := by dsimp only [C]; ring
    have hU : ‖U‖ ≤ ‖(u : x.H.E)‖ := lowerClock_cut_contract B M (u : x.H.E)
    have hV : ‖V‖ ≤ ‖(v : x.H.E)‖ := lowerClock_cut_contract B M (v : x.H.E)
    have hCB := mul_nonneg hC (Real.rpow_nonneg hB.1.le (1-ρ))
    exact hn.trans (mul_le_mul (mul_le_mul_of_nonneg_left hU hCB) hV
      (norm_nonneg _) (mul_nonneg hCB (norm_nonneg _)))
  have hall (v : x.H.E) : ‖⟪v, G.op u⟫_ℂ‖ ≤ C * B^(1-ρ) * ‖(u : x.H.E)‖ * ‖v‖ := by
    have hc : Continuous (fun z : x.H.E => ⟪z, G.op u⟫_ℂ) := continuous_id.inner continuous_const
    exact closure_minimal (fun z hz => hcore ⟨z, hz⟩)
      (isClosed_le hc.norm (continuous_const.mul continuous_norm)) (dense_collisionCore x v)
  have hf := hall (G.op u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hf
  by_cases hz : ‖G.op u‖ = 0
  · rw [hz]
    positivity [hB.1]
  · have hp : 0 < ‖G.op u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa only [pow_two] using hf

/-- The complete adjusted column gains almost one lab-energy power uniformly in occupation. -/
theorem rareReturn_adjusted_uniform (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ u : collisionCoreSubmodule x, boundedEnergy x h u →
        ‖G.op u‖ ≤ C * h^(1-ρ) * ‖(u : x.H.E)‖ := by
  obtain ⟨E₀, hE₀, C, hC, hbound⟩ := rareReturn_adjusted_smallThreshold_uniform p d A hA hS hrows ϑ hρ hρ₁
  obtain ⟨E₁, hE₁, hexists⟩ := exists_lowerClockGatedOperator p A ϑ d hA hS hrows
  let E := min E₀ (min E₁ B)
  let r : ℝ := 2 * Real.exp 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hE : 0 < E := lt_min hE₀ (lt_min hE₁ G.energy.1)
  refine ⟨E/r, div_pos hE hr, C*r^(1-ρ), by positivity, ?_⟩
  intro h hh u hu
  let b := r*h
  have hb : 0 < b := mul_pos hr hh.1
  have hbE : b ≤ E := by simpa only [b, mul_comm r h] using (le_div_iff₀ hr).mp hh.2
  have hlt : Real.exp 1 * h < b := by
    dsimp only [b, r]
    linarith [Real.exp_pos (1 : ℝ), mul_pos (Real.exp_pos (1 : ℝ)) hh.1]
  obtain ⟨G'⟩ := hexists b ⟨hb, hbE.trans ((min_le_left _ _).trans' (min_le_right _ _))⟩
  rw [rareReturn_adjusted_eq_lowerThreshold G G' hh.1.le
    (hlt.trans_le (hbE.trans ((min_le_right _ _).trans' (min_le_right _ _)))) hlt u hu]
  exact (hbound ⟨hb, hbE.trans (min_le_left _ _)⟩ G' u).trans_eq (by dsimp only [b]; rw [Real.mul_rpow hr.le hh.1.le]; ring)

/-- The adjusted insertion pays the first term and the total collision pays the second. -/
def rareReturn_radialGrowingPrice (ρ h : ℝ) (N : ℕ) : ℝ :=
  h^(1-ρ) + ((N : ℝ)+1) * h^2 * (1 + |Real.log h|)^6

private theorem rareReturn_radialGrowingPrice_nonneg {ρ h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    0 ≤ rareReturn_radialGrowingPrice ρ h N := by
  unfold rareReturn_radialGrowingPrice
  positivity

theorem rareReturn_lowerClock_spliceColumn_growing (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w)
    {δ C q : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : LowerClockSmallGraph x δ C) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ η > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ (N : ℕ) (u : collisionCoreSubmodule x), boundedEnergy x h u → finiteCount x N u →
        let v := lowerClock_spliceAction g T G u
        let R := M * rareReturn_radialGrowingPrice ρ h N * ‖(u : x.H.E)‖
        boundedEnergy x (Real.exp 1 * h) v ∧ ‖v‖ ≤ R ∧
          ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z ∧
            ‖z‖ ≤ (Real.exp 1 * h)^q * R := by
  obtain ⟨ε, hε, M₀, hM₀, hadj⟩ := rareReturn_adjusted_uniform G hA hS hrows hρ hρ₁
  let M₁ := C * ‖T.op‖ * (1 + Real.exp 1 ^ 2 * 2 ^ 6) / 4
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  let η := min ε (min 1 (δ / Real.exp 1))
  refine ⟨η, lt_min hε (lt_min zero_lt_one (div_pos hδ (Real.exp_pos 1))),
    M₀ + 2*M₁, by positivity, ?_⟩
  intro h hh N u hu hN v R
  have hh₀ : 0 ≤ h := hh.1.le
  have hδ' : Real.exp 1 * h ≤ δ := by
    have hn := (le_div_iff₀ (Real.exp_pos 1)).mp
      ((hh.2.trans (min_le_right _ _)).trans (min_le_right _ _))
    simpa only [mul_comm] using hn
  have hh₁ : h ≤ 1 := (hh.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have htotal := rareReturn_totalColumn_support_norm g T hscreen B hC hsmall hh.1 hδ' N u hu hN
  have hg := rareReturn_totalColumn_support_norm g T hscreen B hC hsmall hh.1 hδ' N
    (LowerClock.gateCore B u) (rareReturn_gate_preservesEnergy B hu) (LowerClock.gate_finiteCount x B hN)
  let K := x.F.energy.P (Iic (Real.exp 1*h))
  have hA₀ : K (G.op u) = G.op u := rareReturn_adjusted_boundedEnergy G hu
  have hT₀ : K (LowerClock.totalAction g T B u) = LowerClock.totalAction g T B u := htotal.1
  have hI₀ : K (lowerClock_insideTotal g T B u) = lowerClock_insideTotal g T B u :=
    rareReturn_gate_preservesEnergy B hg.1
  have hv : v = LowerClock.totalAction g T B u + (G.op u - lowerClock_insideTotal g T B u) := rfl
  have hEv : boundedEnergy x (Real.exp 1*h) v := by
    change K v = v
    rw [hv, map_add, map_sub, hA₀, hT₀, hI₀]
  let U := (1 + |Real.log h|)^6
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hgate (a : x.H.E) : ‖LowerClock.gate x B a‖ ≤ ‖a‖ :=
    lowerClock_gate_contract B a
  have hI : ‖lowerClock_insideTotal g T B u‖ ≤
      M₁ * ((N : ℝ)+1) * (h^2 * U) * ‖(u : x.H.E)‖ := by
    change ‖LowerClock.gate x B (LowerClock.totalAction g T B (LowerClock.gateCore B u))‖ ≤ _
    have hhg := (hgate _).trans (hg.2.trans
      (mul_le_mul_of_nonneg_left (hgate _) (by positivity)))
    refine hhg.trans_eq ?_
    dsimp only [M₁,U]
    ring
  have ha := hadj ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ u hu
  have hprice : ‖v‖ ≤ R := by
    change ‖LowerClock.totalAction g T B u + (G.op u - lowerClock_insideTotal g T B u)‖ ≤ _
    refine (norm_add_le _ _).trans ((add_le_add htotal.2 ((norm_sub_le _ _).trans (add_le_add ha hI))).trans ?_)
    dsimp only [R, rareReturn_radialGrowingPrice]
    rw [show (C * (↑N+1) * ‖T.op‖ * (1 + Real.exp 1 ^ 2 * 2 ^ 6) / 4) =
      M₁ * ((N : ℝ)+1) by dsimp only [M₁]; ring]
    change M₁ * (↑N+1) * (h^2*U)*‖(u : x.H.E)‖ +
      (M₀*h^(1-ρ)*‖(u : x.H.E)‖ + M₁*(↑N+1)*(h^2*U)*‖(u : x.H.E)‖) ≤
      (M₀+2*M₁)*(h^(1-ρ)+(↑N+1)*h^2*U)*‖(u : x.H.E)‖
    have h₁ : 0 ≤ (2*M₁) * h^(1-ρ) * ‖(u : x.H.E)‖ := by
      positivity [Real.rpow_nonneg hh.1.le (1-ρ)]
    have h₂ : 0 ≤ M₀ * ((N : ℝ)+1) * h^2 * U * ‖(u : x.H.E)‖ := by positivity
    nlinarith only [h₁, h₂]
  have hH : 0 ≤ Real.exp 1 * h := mul_nonneg (Real.exp_nonneg _) hh.1.le
  obtain ⟨z, hz, hn⟩ := hardShiftHomogeneousGraph_of_cut hH hq hEv
  exact ⟨hEv, hprice, z, hz, hn.trans (mul_le_mul_of_nonneg_left hprice (Real.rpow_nonneg hH _))⟩

end QG.Scalar.Fields
