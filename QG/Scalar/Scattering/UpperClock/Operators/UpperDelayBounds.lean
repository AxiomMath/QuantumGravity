import QG.Scalar.Scattering.Delay.DelayMaskAdjoints
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Positive contraction and occupation support of the physical upper delay. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace Classical

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay QG.Scalar.Scattering

open private positionCoord momentumCoord lpMultiplier closeWeight_bounds closeWeight_measurable
  sectors from QG.Canonical.RadialDelay
open private lpMultiplier_ae momentumCoord_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer
open private delayRealMultiplier_adjoint from QG.Scalar.Scattering.Delay.DelayMaskAdjoints
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

variable {c : Constants} {x : Realized c} {M : UpperMesh}

private def closeMultiplier (c : Constants) (g : Bump) (n : ℕ) (D : ℝ) (root : Bool) :
    Lp ℂ 2 (volume : Measure (Position n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Position n)) :=
  let b (z : Position n) := closeWeight c g D z
  let h (z : Position n) := if root then Real.sqrt (b z) else b z
  let hb (z : Position n) : h z ∈ Icc (0 : ℝ) 1 := by
    cases root
    · exact closeWeight_bounds c g D z
    · exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).mpr ⟨by norm_num, by
        simpa only [one_pow] using (closeWeight_bounds c g D z).2⟩⟩
  lpMultiplier (fun z => (h z : ℂ))
    ⟨Complex.continuous_ofReal.measurable.comp (by
      have hm := Complex.measurable_re.comp (closeWeight_measurable c g (n := n) D)
      have hm' : Measurable b := by simpa only [Function.comp_def, Complex.ofReal_re] using hm
      cases root
      · exact hm'
      · exact Real.continuous_sqrt.measurable.comp hm'), 1,
      fun z => by simpa only [Complex.norm_real, Real.norm_of_nonneg (hb z).1] using (hb z).2⟩
    (fun z => by simpa only [Complex.norm_real, Real.norm_of_nonneg (hb z).1] using (hb z).2)

private theorem closeMultiplier_square (c : Constants) (g : Bump) (n : ℕ) (D : ℝ) :
    (closeMultiplier c g n D true).adjoint * closeMultiplier c g n D true =
      closeMultiplier c g n D false := by
  have ha : (closeMultiplier c g n D true).adjoint = closeMultiplier c g n D true := by
    unfold closeMultiplier
    exact delayRealMultiplier_adjoint _ _ fun z => Complex.conj_ofReal _
  rw [ha]
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  change ⇑(closeMultiplier c g n D true (closeMultiplier c g n D true v))
    =ᵐ[volume] ⇑(closeMultiplier c g n D false v)
  have hr (w : Lp ℂ 2 (volume : Measure (Position n))) :
      ⇑(closeMultiplier c g n D true w) =ᵐ[volume] fun z =>
        (Real.sqrt (closeWeight c g D z) : ℂ) * w z :=
    by unfold closeMultiplier; apply lpMultiplier_ae
  have hb : ⇑(closeMultiplier c g n D false v) =ᵐ[volume] fun z =>
      (closeWeight c g D z : ℂ) * v z := by unfold closeMultiplier; apply lpMultiplier_ae
  filter_upwards [hr (closeMultiplier c g n D true v), hr v, hb] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (closeWeight_bounds c g D z).1]

private theorem closeMultiplier_norm_le (c : Constants) (g : Bump) (n : ℕ) (D : ℝ) (v) :
    ‖closeMultiplier c g n D true v‖ ≤ ‖v‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := v) ?_).trans_eq (one_mul ‖v‖)
  have hr : ⇑(closeMultiplier c g n D true v) =ᵐ[volume] fun z =>
      (Real.sqrt (closeWeight c g D z) : ℂ) * v z := by
    unfold closeMultiplier
    apply lpMultiplier_ae
  filter_upwards [hr] with z hz
  rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num, by
    simpa only [one_pow] using (closeWeight_bounds c g D z).2⟩) (norm_nonneg _)

private theorem closeB_factor (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) :
    B x g n D = ∑ s : Spins n,
      ((closeMultiplier c g n D true).comp (positionCoord x s)).adjoint.comp
        ((closeMultiplier c g n D true).comp (positionCoord x s)) := by
  change (∑ s : Spins n, (positionCoord x s).adjoint.comp
    ((closeMultiplier c g n D false).comp (positionCoord x s))) = _
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (closeMultiplier c g n D true).adjoint.comp (closeMultiplier c g n D true) =
    closeMultiplier c g n D false := closeMultiplier_square c g n D
  rw [← hs, ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]

private theorem closeB_re_inner (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) (v : x.H.E) :
    (⟪B x g n D v, v⟫_ℂ).re = ∑ s : Spins n, ‖closeMultiplier c g n D true (positionCoord x s v)‖^2 := by
  rw [closeB_factor]
  simp only [sum_apply, sum_inner, Complex.re_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  simp [pow_two, Complex.mul_re]

private theorem positionCoord_norm_eq (x : Realized c) {n : ℕ} (s : Spins n) (v : x.H.E) :
    ‖positionCoord x s v‖ = ‖(sectors x).coordinate ⟨n,s⟩ v‖ := by
  unfold positionCoord
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map]
  rfl

/-- The exact upper delay is a positive contraction in the physical Fock norm.
The estimate is uniform in the cutoffs and uses the orthogonal spin and occupation sum. -/
theorem delayLI_bounds (x : Realized c) (d : Design c M) (j : ℕ) :
    0 ≤ LI x d j ∧ LI x d j ≤ 1 := by
  let P := cellProjection x M j
  let J := Finset.Icc 5 ⌊(1+M.edge (j+1))^4⌋₊
  let S := ∑ n ∈ J, B x d.g n (d.D n)
  have hP : P.adjoint = P := (cellProjection_selfAdjoint x M j).adjoint_eq
  have hself : IsSelfAdjoint (LI x d j) := by
    change star (P * S * P) = P * S * P
    rw [star_mul, star_mul, (cellProjection_selfAdjoint x M j).star_eq, mul_assoc]
    have hs : star S = S := by
      dsimp only [S]
      rw [star_sum]
      exact Finset.sum_congr rfl fun n _ => (delayB_selfAdjoint x d.g n (d.D n)).star_eq
    rw [hs]
  have hQ (v : x.H.E) : (⟪LI x d j v, v⟫_ℂ).re =
      ∑ n ∈ J, ∑ s : Spins n, ‖closeMultiplier c d.g n (d.D n) true (positionCoord x s (P v))‖^2 := by
    change (⟪P (S (P v)), v⟫_ℂ).re = _
    rw [← hP, ContinuousLinearMap.adjoint_inner_left, hP]
    simp only [S, sum_apply, sum_inner, Complex.re_sum, closeB_re_inner]
  constructor
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_def'.mpr ⟨hself, fun v => by
        change 0 ≤ (⟪LI x d j v, v⟫_ℂ).re
        rw [hQ]
        exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun s _ => sq_nonneg _⟩)
  · apply ContinuousLinearMap.le_def.mpr
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨by change star (1 - LI x d j) = _; rw [star_sub, star_one, hself.star_eq], fun v => ?_⟩
    change 0 ≤ (⟪(1 - LI x d j) v, v⟫_ℂ).re
    rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, hQ]
    have hi : (⟪v,v⟫_ℂ).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    rw [hi]
    apply sub_nonneg.mpr
    have hPv : ‖P v‖ ≤ ‖v‖ :=
      (fromSpectral x.F.energy).toEvents.contract (cellEvent_measurable c M j) v
    calc
      _ ≤ ∑ n ∈ J, ∑ s : Spins n, ‖(sectors x).coordinate ⟨n,s⟩ (P v)‖^2 := by
        refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => ?_
        rw [← positionCoord_norm_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (closeMultiplier_norm_le c d.g n (d.D n) _) _
      _ = ∑ i ∈ J.sigma (fun n => (Finset.univ : Finset (Spins n))),
          ‖(sectors x).coordinate i (P v)‖^2 := by rw [Finset.sum_sigma]
      _ ≤ ‖P v‖^2 := by
        have hi := (sectors x).coordinate_sum (P v)
        rw [← hi.tsum_eq]
        exact hi.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      _ ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) hPv _

private theorem delayPosition_number (x : Realized c) {D : Set ℝ} (hD : MeasurableSet D)
    {n : ℕ} (s : Spins n) (v : x.H.E) :
    positionCoord x s (x.F.number.P D v) =
      if (n : ℝ) ∈ D then positionCoord x s v else 0 := by
  classical
  let N := x.F.number.P D
  have hm : momentumCoord x s (N v) = if (n : ℝ) ∈ D then momentumCoord x s v else 0 := by
    by_cases hn : (n : ℝ) ∈ D
    · rw [ite_eq_left hn]
      apply Lp.ext
      filter_upwards [momentumCoord_ae x s (N v), momentumCoord_ae x s v,
        x.F.count D hD n v] with p h₁ h₂ hw
      rw [h₁, h₂, hw, ite_eq_left hn]
    · rw [ite_eq_right hn]
      apply Lp.ext
      filter_upwards [momentumCoord_ae x s (N v),
        Lp.coeFn_zero ℂ 2 (volume : Measure (Shell n)), x.F.count D hD n v] with p h₁ h₂ hw
      rw [h₁, h₂, hw, ite_eq_right hn]
      rfl
  unfold positionCoord
  simp only [ContinuousLinearMap.comp_apply]
  rw [hm]
  split <;> simp

/-- The position compression of one sector is supported in that exact
occupation in both the input and output. -/
theorem delayB_number (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) {U : Set ℝ}
    (hU : MeasurableSet U) : B x g n D * x.F.number.P U =
      if (n : ℝ) ∈ U then B x g n D else 0 := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  change B x g n D (x.F.number.P U v) = _
  by_cases h : (n : ℝ) ∈ U <;>
    simp [B, sum_apply, ContinuousLinearMap.comp_apply, delayPosition_number x hU, h]

theorem delayLI_number_commute (x : Realized c) (d : Design c M) (j : ℕ)
    {U : Set ℝ} (hU : MeasurableSet U) : Commute (LI x d j) (x.F.number.P U) := by
  let N := x.F.number.P U
  have hB (n : ℕ) : Commute (B x d.g n (d.D n)) N := by
    have he := delayB_number x d.g n (d.D n) hU
    have hs := congrArg star he
    change star (B x d.g n (d.D n) * N) = _ at hs
    rw [star_mul, (x.F.number.symm U hU).star_eq, (delayB_selfAdjoint x d.g n (d.D n)).star_eq] at hs
    change B x d.g n (d.D n) * N = N * B x d.g n (d.D n)
    by_cases h : (n : ℝ) ∈ U
    · rw [ite_eq_left h] at he hs
      exact he.trans (hs.trans (delayB_selfAdjoint x d.g n (d.D n)).star_eq).symm
    · rw [ite_eq_right h] at he hs
      rw [star_zero] at hs
      exact he.trans hs.symm
  have hP : Commute (cellProjection x M j) N :=
    energy_number_commute x (cellEvent_measurable c M j) hU
  exact (hP.mul_left (Commute.sum_left _ _ N (fun n _ => hB n))).mul_left hP

end QG.Canonical.UpperClock
