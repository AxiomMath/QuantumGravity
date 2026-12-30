import QG.Scalar.Scattering.LowerClock.LowerGainPositive
import QG.Scalar.Scattering.LowerClock.LowerGainOrdinaryBand
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialAdjustedLocal

/-! Almost quadratic lab-energy gain for the installed lower-clock adjusted operator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Scattering

open ScalarModel Fields Canonical ActiveBands LogMass

open private lowerClock_positiveSeries from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
open private hasSum_interleave from QG.Canonical.ActiveBands
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem lowerGain_adjusted_smallThreshold_uniform (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hgain : LowerGainOrdinaryRows p A)
    (ϑ : Cutoff) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {B : ℝ}, B ∈ Ioc 0 E →
      ∀ (G : LowerClockGatedOperator p A ϑ d B) (u : collisionCoreSubmodule x),
        ‖G.op u‖ ≤ C * B^(2-ρ) * ‖(u : x.H.E)‖ := by
  obtain ⟨C₀, hC₀, hord⟩ := lowerGain_ordinaryBand_uniform p d A hgain ϑ hρ hρ₁
  obtain ⟨E, hE, C₁, hC₁, hpos⟩ := lowerGain_positiveBand_uniform p d A hA hS ϑ hρ hρ₁
  let S := ∑' k : ℕ, 1 / ((k : ℝ)+1)^2
  have hS₀ : 0 ≤ S := tsum_nonneg fun k => div_nonneg zero_le_one (sq_nonneg _)
  let C := C₁ * S + C₁ * S + C₀
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨E, hE, C, hC, ?_⟩
  intro B hB G u
  have hcore (v : collisionCoreSubmodule x) :
      ‖⟪(v : x.H.E), G.op u⟫_ℂ‖ ≤ C * B^(2-ρ) * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖ := by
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
    have hn : ‖(∑' k, f (2*k+1)) + (∑' k, f ((2*k+1)+1)) + f 0‖ ≤ C * B^(2-ρ) * ‖U‖ * ‖V‖ := by
      calc
        _ ≤ (‖∑' k, f (2*k+1)‖ + ‖∑' k, f ((2*k+1)+1)‖) + ‖f 0‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (C₁ * B^(2-ρ) * ‖U‖ * ‖V‖) * S + (C₁ * B^(2-ρ) * ‖U‖ * ‖V‖) * S + C₀ * B^(2-ρ) * ‖U‖ * ‖V‖ :=
          add_le_add (add_le_add (hf true).2 (hf false).2) h₀
        _ = _ := by dsimp only [C]; ring
    have hU : ‖U‖ ≤ ‖(u : x.H.E)‖ := by
      dsimp only [U]
      rw [LowerClock.cut_eq_gate_of_finiteCount x B huM]
      exact lowerClock_gate_contract B (u : x.H.E)
    have hV : ‖V‖ ≤ ‖(v : x.H.E)‖ := by
      dsimp only [V]
      rw [LowerClock.cut_eq_gate_of_finiteCount x B hvM]
      exact lowerClock_gate_contract B (v : x.H.E)
    have hCB := mul_nonneg hC (Real.rpow_nonneg hB.1.le (2-ρ))
    exact hn.trans (mul_le_mul (mul_le_mul_of_nonneg_left hU hCB) hV
      (norm_nonneg _) (mul_nonneg hCB (norm_nonneg _)))
  have hall (v : x.H.E) : ‖⟪v, G.op u⟫_ℂ‖ ≤ C * B^(2-ρ) * ‖(u : x.H.E)‖ * ‖v‖ := by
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

/-- The installed adjusted operator gains almost two lab-energy powers on
the full bounded-energy subspace, uniformly in occupation. -/
theorem lowerGain_adjusted_uniform (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ u : x.H.E, boundedEnergy x h u → ‖G.op u‖ ≤ C * h^(2-ρ) * ‖u‖ := by
  obtain ⟨E₀, hE₀, C, hC, hbound⟩ :=
    lowerGain_adjusted_smallThreshold_uniform p d A hA hS hgain ϑ hρ hρ₁
  obtain ⟨E₁, hE₁, hexists⟩ := exists_lowerClockGatedOperator p A ϑ d hA hS hrows
  let E := min E₀ (min E₁ B)
  let r : ℝ := 2 * Real.exp 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hE : 0 < E := lt_min hE₀ (lt_min hE₁ G.energy.1)
  refine ⟨E/r, div_pos hE hr, C*r^(2-ρ), by positivity, ?_⟩
  intro h hh u hu
  let b := r*h
  have hb : 0 < b := mul_pos hr hh.1
  have hbE : b ≤ E := by simpa only [b, mul_comm r h] using (le_div_iff₀ hr).mp hh.2
  have hlt : Real.exp 1 * h < b := by
    dsimp only [b, r]
    linarith [mul_pos (Real.exp_pos (1 : ℝ)) hh.1]
  obtain ⟨G'⟩ := hexists b ⟨hb, hbE.trans ((min_le_left _ _).trans' (min_le_right _ _))⟩
  have hcore (z : collisionCoreSubmodule x) (hz : boundedEnergy x h z) :
      ‖G.op z‖ ≤ C*r^(2-ρ) * h^(2-ρ) * ‖(z : x.H.E)‖ := by
    rw [rareReturn_adjusted_eq_lowerThreshold G G' hh.1.le
      (hlt.trans_le (hbE.trans ((min_le_right _ _).trans' (min_le_right _ _)))) hlt z hz]
    exact (hbound ⟨hb, hbE.trans (min_le_left _ _)⟩ G' z).trans_eq (by
      dsimp only [b]
      rw [Real.mul_rpow hr.le hh.1.le]
      ring)
  let P := x.F.energy.P (Iic h)
  let v (N : ℕ) := P (x.F.number.P (Iic (N : ℝ)) u)
  have hv : Tendsto v atTop (𝓝 u) :=
    (show P u = u from hu) ▸ ((P.continuous.tendsto u).comp (spectrum_Iic_tendsto x.F.number u))
  refine le_of_tendsto_of_tendsto' ((G.op.continuous.tendsto u).comp hv).norm
    (hv.norm.const_mul _) ?_
  intro N
  have henergy : boundedEnergy x h (v N) := by
    change (x.F.energy.P (Iic h) * x.F.energy.P (Iic h)) _ = v N
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  let z : collisionCoreSubmodule x := ⟨v N, collisionCore_project_mem x N h u⟩
  exact hcore z henergy

end QG.Scalar.Scattering
