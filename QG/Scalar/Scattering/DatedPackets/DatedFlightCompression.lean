import QG.Scalar.Scattering.DatedPackets.DatedFlightAdjoint
import QG.Scalar.Scattering.DatedPackets.DatedFlightOpeningBound
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! Compress the input of the opening to an enlarged ball. On the
original smaller ball both orientations agree exactly with the
uncompressed vertex. A common rescaling makes its norm at most one. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

theorem datedFlight_radius {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε) :
    1/L ≤ L ^ (-1+ε) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hL (le_add_of_nonneg_right hε)

private theorem opening_low_norm (p : Packets x) (hT : OrderedVertex S A T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      ‖orderedOpening S T ∘L x.F.energy.P (Iic (c.hbar * (1/L)))‖ ≤ L ^ (-1+ε) := by
  filter_upwards [datedFlight_opening_bound p hT B hF hε,
    eventually_gt_atTop (0 : ℝ)] with L h hL
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let P := x.F.energy.P (Iic (c.hbar * (1/L)))
  let N := x.F.number.P {1}
  have hn : N = orderedCount S 1 := by
    simp only [N, hF, orderedCount, Sectors.fock, Nat.cast_one]
  have hn' : N (N v) = N v := by rw [hn, orderedCount_count, ite_eq_left rfl]
  obtain ⟨g,hg,hg'⟩ := (single_range p (N v)).mp hn'
  obtain ⟨hd,hb,he⟩ := datedFlight_single_mask p (1/L) hg
  let d : Amp := fun k => if ‖k‖ ≤ 1/L then g k else 0
  have hd' : N (P v) = p.single d := by
    rw [show N (P v) = P (N v) from DFunLike.congr_fun
      (energy_number_commute x measurableSet_Iic (measurableSet_singleton (1 : ℝ))).symm.eq v, hg']
    exact he
  have hnorm : normAmp d ≤ ‖v‖ := by
    rw [← single_norm p hd, ← hd']
    exact ((fromSpectral x.F.number).toEvents.contract (measurableSet_singleton _) (P v)).trans
      ((fromSpectral x.F.energy).toEvents.contract measurableSet_Iic v)
  change ‖orderedOpening S T (P v)‖ ≤ _
  rw [← show orderedOpening S T (N (P v)) = orderedOpening S T (P v) by
    simp only [orderedOpening, ContinuousLinearMap.comp_apply, hn, hT.input], hd']
  exact (h d hd hb).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

theorem datedFlight_compression (p : Packets x) (hT : OrderedVertex S A T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ V : Op x.H, ‖orderedOpening S V‖ ≤ 1 ∧
      ∀ r, boundedEnergy x (c.hbar * (1/L)) r →
        orderedOpening S T r = ((L ^ (-1+ε) : ℝ) : ℂ) • orderedOpening S V r ∧
        ∀ y, (orderedOpening S T).adjoint (orderedPure r y) =
          ((L ^ (-1+ε) : ℝ) : ℂ) • (orderedOpening S V).adjoint (orderedPure r y) := by
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη' : 0 < 1-η := by dsimp [η]; linarith [min_le_right (ε/2) (1/2 : ℝ)]
  have he : (1-η) * (-1+η) ≤ -1+ε := by
    nlinarith [show η ≤ ε/2 from min_le_left _ _, sq_nonneg η]
  filter_upwards [(tendsto_rpow_atTop hη').eventually (opening_low_norm p hT B hF hη),
    datedFlight_adjoint_local p hT hF hη, eventually_ge_atTop (1 : ℝ)] with L hn hj hL
  have hpos : 0 < L := zero_lt_one.trans_le hL
  let P := x.F.energy.P (Iic (c.hbar * L ^ (-1+η)))
  let a := L ^ (-1+ε)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hp : ‖orderedOpening S T ∘L P‖ ≤ a := by
    rw [one_div, ← Real.rpow_neg hpos.le, neg_sub, show η-1 = -1+η by ring,
      ← Real.rpow_mul hpos.le] at hn
    exact hn.trans (Real.rpow_le_rpow_of_exponent_le hL he)
  let V := (a : ℂ)⁻¹ • (T ∘L P)
  have hv : (a : ℂ) • orderedOpening S V = orderedOpening S T ∘L P := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [V, orderedOpening, ContinuousLinearMap.comp_apply, smul_apply,
      map_smul, smul_inv_smul₀ hc]
  have hadj := congrArg ContinuousLinearMap.adjoint hv
  rw [map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp,
    show P.adjoint = P from x.F.energy.symm _ measurableSet_Iic] at hadj
  refine ⟨V, ?_, fun r hr => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have hbound := (orderedOpening S T ∘L P).le_of_opNorm_le hp v
    rw [← hv, smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le] at hbound
    rw [one_mul]
    exact (mul_le_mul_iff_right₀ ha).mp hbound
  · have hr' : P r = r := boundedEnergy_mono
      (mul_le_mul_of_nonneg_left (datedFlight_radius hL hη.le) c.quantum.le) hr
    constructor
    · exact ((DFunLike.congr_fun hv r).trans (congrArg (orderedOpening S T) hr')).symm
    · intro y
      exact ((DFunLike.congr_fun hadj (orderedPure r y)).trans (hj r y hr)).symm

end QG.Scalar.Scattering
