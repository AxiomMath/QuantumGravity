import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialAdjustedLocal
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialBandRate
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalColumn
import QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

/-! Hilbert and homogeneous bounds for the first column of the actual lower splice. -/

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

private theorem rareReturn_adjusted_smallThreshold_norm (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (ϑ : Cutoff) (N : ℕ) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {B : ℝ}, B ∈ Ioc 0 E →
      ∀ (G : LowerClockGatedOperator p A ϑ d B) (u : collisionCoreSubmodule x), finiteCount x N u →
        ‖G.op u‖ ≤ C * B * ‖(u : x.H.E)‖ := by
  obtain ⟨C₀, hC₀, hord⟩ := rareReturn_ordinaryBand_fixedCount p d A hA hS hrows ϑ N
  obtain ⟨E, hE, C₁, hC₁, hpos⟩ := rareReturn_positiveBand_fixedCount p d A hA hS hrows ϑ N
  let S := ∑' k : ℕ, 1 / ((k : ℝ)+1)^2
  have hS₀ : 0 ≤ S := tsum_nonneg fun k => div_nonneg zero_le_one (sq_nonneg _)
  let C := C₁ * S + C₁ * S + C₀
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨E, hE, C, hC, ?_⟩
  intro B hB G u hu
  have hcore (v : collisionCoreSubmodule x) :
      ‖⟪(v : x.H.E), G.op u⟫_ℂ‖ ≤ C * B * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖ := by
    let M := max N v.property.choose
    have huM : finiteCount x M u := finiteCount_mono (le_max_left _ _) hu
    have hvM : finiteCount x M v := finiteCount_mono (le_max_right _ _) v.property.choose_spec.choose_spec.2
    let U := LowerClock.cut x B M u
    let V := LowerClock.cut x B M v
    let f j := LowerClock.band p A ϑ d j M U V
    have h₀ := hord G.energy M u v hu
    have hs := G.entry M u v huM hvM
    have hf := lowerClock_positiveSeries (f := f) (hpos hB M u v · · hu)
    have hfull := hasSum_interleave (f := f) (hf true).1 (hf false).1
    rw [hs.unique hfull]
    have hn : ‖(∑' k, f (2*k+1)) + (∑' k, f ((2*k+1)+1)) + f 0‖ ≤ C * B * ‖U‖ * ‖V‖ := by
      calc
        _ ≤ (‖∑' k, f (2*k+1)‖ + ‖∑' k, f ((2*k+1)+1)‖) + ‖f 0‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (C₁ * B * ‖U‖ * ‖V‖) * S + (C₁ * B * ‖U‖ * ‖V‖) * S + C₀ * B * ‖U‖ * ‖V‖ :=
          add_le_add (add_le_add (hf true).2 (hf false).2) h₀
        _ = _ := by dsimp only [C]; ring
    have hU : ‖U‖ ≤ ‖(u : x.H.E)‖ := lowerClock_cut_contract B M (u : x.H.E)
    have hV : ‖V‖ ≤ ‖(v : x.H.E)‖ := lowerClock_cut_contract B M (v : x.H.E)
    have hCB := mul_nonneg hC hB.1.le
    exact hn.trans (mul_le_mul (mul_le_mul_of_nonneg_left hU hCB) hV
      (norm_nonneg _) (mul_nonneg hCB (norm_nonneg _)))
  have hall (v : x.H.E) : ‖⟪v, G.op u⟫_ℂ‖ ≤ C * B * ‖(u : x.H.E)‖ * ‖v‖ := by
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

/-- The exact adjusted column is order one in the lab sublevel at fixed
input occupation, including the complete sum over output occupations. -/
theorem rareReturn_adjusted_fixedCount (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ u : collisionCoreSubmodule x, boundedEnergy x h u → finiteCount x N u →
        ‖G.op u‖ ≤ C * h * ‖(u : x.H.E)‖ := by
  obtain ⟨E₀, hE₀, C, hC, hbound⟩ := rareReturn_adjusted_smallThreshold_norm p d A hA hS hrows ϑ N
  obtain ⟨E₁, hE₁, hexists⟩ := exists_lowerClockGatedOperator p A ϑ d hA hS hrows
  let E := min E₀ (min E₁ B)
  let r : ℝ := 2 * Real.exp 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hE : 0 < E := lt_min hE₀ (lt_min hE₁ G.energy.1)
  refine ⟨E/r, div_pos hE hr, C*r, by positivity, ?_⟩
  intro h hh u hu hN
  let b := r*h
  have hb : 0 < b := mul_pos hr hh.1
  have hbE : b ≤ E := by simpa only [b, mul_comm r h] using (le_div_iff₀ hr).mp hh.2
  have hlt : Real.exp 1 * h < b := by
    dsimp only [b, r]
    linarith [Real.exp_pos (1 : ℝ), mul_pos (Real.exp_pos (1 : ℝ)) hh.1]
  obtain ⟨G'⟩ := hexists b ⟨hb, hbE.trans ((min_le_left _ _).trans' (min_le_right _ _))⟩
  rw [rareReturn_adjusted_eq_lowerThreshold G G' hh.1.le
    (hlt.trans_le (hbE.trans ((min_le_right _ _).trans' (min_le_right _ _)))) hlt u hu]
  exact (hbound ⟨hb, hbE.trans (min_le_left _ _)⟩ G' u hN).trans_eq (by dsimp only [b]; ring)

/-- The adjusted column alone gains the full outgoing homogeneous energy power. -/
theorem rareReturn_adjusted_fixedCount_homogeneous (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ u : collisionCoreSubmodule x, boundedEnergy x h u → finiteCount x N u →
        let v := G.op u
        let R := C * h * ‖(u : x.H.E)‖
        boundedEnergy x (Real.exp 1 * h) v ∧ ‖v‖ ≤ R ∧
          ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z ∧
            ‖z‖ ≤ (Real.exp 1 * h)^q * R := by
  obtain ⟨η, hη, C, hC, hbound⟩ := rareReturn_adjusted_fixedCount G hA hS hrows N
  refine ⟨η, hη, C, hC, ?_⟩
  intro h hh u hu hN v R
  have hs : boundedEnergy x (Real.exp 1 * h) v := rareReturn_adjusted_boundedEnergy G hu
  have hn : ‖v‖ ≤ R := hbound hh u hu hN
  have hH := mul_nonneg (Real.exp_nonneg 1) hh.1.le
  obtain ⟨z, hz, hnorm⟩ := hardShiftHomogeneousGraph_of_cut hH hq hs
  exact ⟨hs, hn, z, hz, hnorm.trans (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hH _))⟩

/-- The exact splice has a full outgoing lab-energy cutoff and an order-one
Hilbert column at fixed input count. Every nonnegative homogeneous energy
graph gains the corresponding power of the outgoing lab ceiling. -/
theorem rareReturn_lowerClock_spliceColumn (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w)
    {δ C q : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : LowerClockSmallGraph x δ C) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ u : collisionCoreSubmodule x, boundedEnergy x h u → finiteCount x N u →
        let v := lowerClock_spliceAction g T G u
        let R := M * h * (1 + |Real.log h|)^6 * ‖(u : x.H.E)‖
        boundedEnergy x (Real.exp 1 * h) v ∧ ‖v‖ ≤ R ∧
          ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z ∧
            ‖z‖ ≤ (Real.exp 1 * h)^q * R := by
  obtain ⟨ε, hε, M₀, hM₀, hadj⟩ := rareReturn_adjusted_fixedCount G hA hS hrows N
  let M₁ := C * ((N : ℝ)+1) * ‖T.op‖ * (1 + Real.exp 1 ^ 2 * 2 ^ 6) / 4
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  let η := min ε (min 1 (δ / Real.exp 1))
  refine ⟨η, lt_min hε (lt_min zero_lt_one (div_pos hδ (Real.exp_pos 1))),
    M₀ + 2*M₁, by positivity, ?_⟩
  intro h hh u hu hN v R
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
  have hU : 1 ≤ U := one_le_pow₀ (by linarith [abs_nonneg (Real.log h)])
  have hU₀ := zero_le_one.trans hU
  have hgate (a : x.H.E) : ‖LowerClock.gate x B a‖ ≤ ‖a‖ := by
    exact lowerClock_gate_contract B a
  have hI : ‖lowerClock_insideTotal g T B u‖ ≤ M₁ * (h^2 * U) * ‖(u : x.H.E)‖ := by
    change ‖LowerClock.gate x B (LowerClock.totalAction g T B (LowerClock.gateCore B u))‖ ≤ _
    exact (hgate _).trans (hg.2.trans (mul_le_mul_of_nonneg_left (hgate _) (by positivity)))
  have ha := hadj ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ u hu hN
  have hprice : ‖v‖ ≤ R := by
    have hsq : h^2 ≤ h := by nlinarith only [mul_nonneg hh.1.le (sub_nonneg.mpr hh₁)]
    have hstep : M₁ * (h^2 * U) * ‖(u : x.H.E)‖ ≤ M₁ * (h * U) * ‖(u : x.H.E)‖ := by
      gcongr
    have hstep' : M₀ * h * ‖(u : x.H.E)‖ ≤ M₀ * (h * U) * ‖(u : x.H.E)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hh₀ hU) hM₀) (norm_nonneg _)
    change ‖LowerClock.totalAction g T B u + (G.op u - lowerClock_insideTotal g T B u)‖ ≤ _
    refine ((norm_add_le _ _).trans (add_le_add (htotal.2.trans hstep)
      ((norm_sub_le _ _).trans (add_le_add (ha.trans hstep') (hI.trans hstep))))).trans_eq ?_
    dsimp only [U, R]
    ring
  have hH : 0 ≤ Real.exp 1 * h := mul_nonneg (Real.exp_nonneg _) hh₀
  obtain ⟨z, hz, hn⟩ := hardShiftHomogeneousGraph_of_cut hH hq hEv
  exact ⟨hEv, hprice, z, hz, hn.trans (mul_le_mul_of_nonneg_left hprice (Real.rpow_nonneg hH _))⟩

/-- The matrix-entry contract of the registered flow identifies its actual
derivative on the entire collision core with the exact splice action. -/
theorem rareReturn_lowerClock_insert_derivative (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w) (F : RadialGroup.Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op)) (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => F.run t (u : x.H.E)) (lowerClock_spliceAction g T G u) 0 := by
  obtain ⟨y, hy⟩ := F.core u u.property
  have hcore : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
    (dense_collisionCore x).denseRange_val
  have he : y = lowerClock_spliceAction g T G u := by
    apply hcore.eq_of_inner_right ℂ
    intro v
    obtain ⟨Nu, Du, huE, huN⟩ := u.property
    obtain ⟨Nv, Dv, hvE, hvN⟩ := v.property
    let N := max Nu Nv
    let D := max Du Dv
    have huN' := finiteCount_mono (le_max_left Nu Nv) huN
    have hvN' := finiteCount_mono (le_max_right Nu Nv) hvN
    exact (lowerClock_splice_iff_action g T G hA hS hrows N u v huN' hvN' _).mp
      (hF N D u v y (boundedEnergy_mono (le_max_left Du Dv) huE)
        (boundedEnergy_mono (le_max_right Du Dv) hvE) huN' hvN' hy)
  rwa [← he]

end QG.Scalar.Fields
