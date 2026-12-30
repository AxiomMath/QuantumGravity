import QG.Scalar.Scattering.Shifts.HardShiftGatedPairing
import QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
import QG.Scalar.Scattering.Delay.DelayStarGenerator

/-! The sum of all physically gated raising blocks and its skew part. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift

open private liftSectors spectator_add spectator_smul from QG.Scalar.Scattering.LowerClock.LiftCoreForm
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private rieszBoundedForm rieszBoundedForm_inner from QG.Scalar.Scattering.Delay.DelayStarGenerator

variable {c : Constants} {x : Realized c} {B : ℝ}

private def gatedShiftBlock (hB : 0 < B) (hsmall : B ≤ c.mass/2) (n : ℕ) (u v : x.H.E) : ℂ :=
  RadialForms.lifted x (LowerClock.shiftPair (hardShiftData c hB hsmall)) n
    (LowerClock.cut x B (n+3) u) (LowerClock.cut x B (n+3) v)

private theorem gatedShiftBlock_cut (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {N n : ℕ} (hn : n+3 ≤ N) (u v : x.H.E) :
    gatedShiftBlock hB hsmall n u v =
      RadialForms.lifted x (LowerClock.shiftPair (hardShiftData c hB hsmall)) n
        (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  have hw (m : ℕ) (h₂ : 2 ≤ m) (hm : m ≤ n+3) (w : x.H.E) :
      x.F.wave m (LowerClock.cut x B (n+3) w) =ᵐ[volume]
        x.F.wave m (LowerClock.cut x B N w) := by
    filter_upwards [LowerClock.cut_wave x B (n+3) m w, LowerClock.cut_wave x B N m w]
      with k hk hk'
    rw [hk,hk']
    simp [Finset.mem_Icc, h₂, hm, hm.trans hn]
  exact lowerClock_shiftLift_congr _ n (hw _ (by omega) (by omega) u) (hw _ (by omega) (by omega) v)

private theorem gatedShiftBlock_add (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (u v w : x.H.E) :
    gatedShiftBlock hB hsmall n (u+v) w =
      gatedShiftBlock hB hsmall n u w + gatedShiftBlock hB hsmall n v w := by
  let P := LowerClock.cut x B (n+3)
  let d := hardShiftData c hB hsmall
  have hu := (lowerClock_shiftGated_sections_bound hB hsmall (n+3) n u w).1
  have hv := (lowerClock_shiftGated_sections_bound hB hsmall (n+3) n v w).1
  unfold gatedShiftBlock RadialForms.lifted
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_add (hu a).2 (hv a).2]
  apply integral_congr_ae
  rw [show LowerClock.cut x B (n+3) (u+v) = P u + P v from P.map_add u v]
  filter_upwards [(hu a).1, (hv a).1, spectator_add (r := 2) (P u) (P v) a] with k hk hl he
  rw [lowerClock_shiftPair_congr d he EventuallyEq.rfl]
  exact lowerClock_shiftPair_add_left hB hsmall hk.1 hl.1 hk.2

private theorem gatedShiftBlock_add_right (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (u v w : x.H.E) :
    gatedShiftBlock hB hsmall n u (v+w) =
      gatedShiftBlock hB hsmall n u v + gatedShiftBlock hB hsmall n u w := by
  let P := LowerClock.cut x B (n+3)
  let d := hardShiftData c hB hsmall
  have hv := (lowerClock_shiftGated_sections_bound hB hsmall (n+3) n u v).1
  have hw := (lowerClock_shiftGated_sections_bound hB hsmall (n+3) n u w).1
  unfold gatedShiftBlock RadialForms.lifted
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_add (hv a).2 (hw a).2]
  apply integral_congr_ae
  rw [show LowerClock.cut x B (n+3) (v+w) = P v + P w from P.map_add v w]
  filter_upwards [(hv a).1, (hw a).1, spectator_add (r := 3) (P v) (P w) a] with k hk hl he
  rw [lowerClock_shiftPair_congr d EventuallyEq.rfl he]
  exact lowerClock_shiftPair_add_right d hk.1 hk.2 hl.2

private theorem gatedShiftBlock_smul (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (a : ℂ) (u v : x.H.E) :
    gatedShiftBlock hB hsmall n (a • u) v = a * gatedShiftBlock hB hsmall n u v := by
  let P := LowerClock.cut x B (n+3)
  let d := hardShiftData c hB hsmall
  unfold gatedShiftBlock RadialForms.lifted
  rw [mul_left_comm a, Finset.mul_sum Finset.univ _ a]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [← integral_const_mul]
  apply integral_congr_ae
  rw [show LowerClock.cut x B (n+3) (a • u) = a • P u from P.map_smul a u]
  filter_upwards [spectator_smul (r := 2) a (P u) b] with k hk
  rw [lowerClock_shiftPair_congr d hk EventuallyEq.rfl, lowerClock_shiftPair_smul_left]

private theorem gatedShiftBlock_smul_right (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (a : ℂ) (u v : x.H.E) :
    gatedShiftBlock hB hsmall n u (a • v) = conj a * gatedShiftBlock hB hsmall n u v := by
  let P := LowerClock.cut x B (n+3)
  let d := hardShiftData c hB hsmall
  unfold gatedShiftBlock RadialForms.lifted
  rw [mul_left_comm (conj a), Finset.mul_sum Finset.univ _ (conj a)]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [← integral_const_mul]
  apply integral_congr_ae
  rw [show LowerClock.cut x B (n+3) (a • v) = a • P v from P.map_smul a v]
  filter_upwards [spectator_smul (r := 3) a (P v) b] with k hk
  rw [lowerClock_shiftPair_congr d EventuallyEq.rfl hk, lowerClock_shiftPair_smul_right]

private def gatedShiftPrice (c : Constants) (B : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ)) *
    (RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
      Real.sqrt (hardShiftCartesianPrice c (gateActiveCap c B n)))

private theorem gatedShiftPrice_summable (hB : 0 < B) : Summable (gatedShiftPrice c B) :=
  (lowerClock_summable_shiftGate c B hB).mul_left _

private theorem gatedShiftPrice_nonneg (n : ℕ) : 0 ≤ gatedShiftPrice c B n := by
  unfold gatedShiftPrice RadialForms.coefficient
  positivity

private theorem gatedShiftBlock_bound (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (u v : x.H.E) :
    ‖gatedShiftBlock hB hsmall n u v‖ ≤ gatedShiftPrice c B n * ‖u‖ * ‖v‖ := by
  have hcut (w : x.H.E) : ‖LowerClock.cut x B (n+3) w‖ ≤ ‖w‖ := by
    rw [LowerClock.cut_apply_eq_gate]
    exact (lowerClock_gate_contract B _).trans
      ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic _)
  exact (lowerClock_shiftGated_sections_bound hB hsmall (n+3) n u v).2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hcut u) (gatedShiftPrice_nonneg n))
      (hcut v) (norm_nonneg _) (mul_nonneg (gatedShiftPrice_nonneg n) (norm_nonneg _)))

private theorem gatedShiftBlock_summable (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (u v : x.H.E) : Summable (fun n => gatedShiftBlock hB hsmall n u v) :=
  Summable.of_norm_bounded ((gatedShiftPrice_summable (c := c) hB).mul_right ‖u‖ |>.mul_right ‖v‖)
    (fun n => gatedShiftBlock_bound hB hsmall n u v)

private def gatedShiftSize (c : Constants) (B : ℝ) : ℝ := ∑' n, gatedShiftPrice c B n

private theorem gatedShiftSize_nonneg : 0 ≤ gatedShiftSize c B :=
  tsum_nonneg (fun n => gatedShiftPrice_nonneg n)

private theorem gatedShift_sum_bound (hB : 0 < B) (hsmall : B ≤ c.mass/2) (u v : x.H.E) :
    ‖∑' n, gatedShiftBlock hB hsmall n u v‖ ≤ gatedShiftSize c B * ‖u‖ * ‖v‖ := by
  have hsum := ((gatedShiftPrice_summable (c := c) hB).mul_right ‖u‖).mul_right ‖v‖
  have hnorm : Summable (fun n => ‖gatedShiftBlock hB hsmall n u v‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => gatedShiftBlock_bound hB hsmall n u v)
  calc
    _ ≤ ∑' n, ‖gatedShiftBlock hB hsmall n u v‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, gatedShiftPrice c B n * ‖u‖ * ‖v‖ :=
      hnorm.tsum_le_tsum (fun n => gatedShiftBlock_bound hB hsmall n u v) hsum
    _ = _ := by simp only [tsum_mul_right, gatedShiftSize]

private def gatedShiftTest (hB : 0 < B) (hsmall : B ≤ c.mass/2) (u : x.H.E) :
    x.H.E →L⋆[ℂ] ℂ :=
  ({ toFun := fun v => ∑' n, gatedShiftBlock hB hsmall n u v
     map_add' := fun v w => by
       simp_rw [gatedShiftBlock_add_right]
       exact (gatedShiftBlock_summable hB hsmall u v).tsum_add
         (gatedShiftBlock_summable hB hsmall u w)
     map_smul' := fun a v => by
       simp only [gatedShiftBlock_smul_right, smul_eq_mul, tsum_mul_left] } :
       x.H.E →ₛₗ[starRingEnd ℂ] ℂ).mkContinuous (gatedShiftSize c B * ‖u‖)
    (gatedShift_sum_bound hB hsmall u)

private theorem gatedShiftTest_bound (hB : 0 < B) (hsmall : B ≤ c.mass/2) (u : x.H.E) :
    ‖gatedShiftTest hB hsmall u‖ ≤ gatedShiftSize c B * ‖u‖ :=
  opNorm_le_bound _ (mul_nonneg gatedShiftSize_nonneg (norm_nonneg _)) (gatedShift_sum_bound hB hsmall u)

private def gatedShiftForm (hB : 0 < B) (hsmall : B ≤ c.mass/2) :
    x.H.E →L[ℂ] x.H.E →L⋆[ℂ] ℂ :=
  ({ toFun := gatedShiftTest hB hsmall
     map_add' := fun u w => by
       ext v
       change (∑' n, gatedShiftBlock hB hsmall n (u+w) v) =
         (∑' n, gatedShiftBlock hB hsmall n u v) + ∑' n, gatedShiftBlock hB hsmall n w v
       simp_rw [gatedShiftBlock_add]
       exact (gatedShiftBlock_summable hB hsmall u v).tsum_add
         (gatedShiftBlock_summable hB hsmall w v)
     map_smul' := fun a u => by
       ext v
       change (∑' n, gatedShiftBlock hB hsmall n (a • u) v) =
         a * ∑' n, gatedShiftBlock hB hsmall n u v
       simp only [gatedShiftBlock_smul, tsum_mul_left] } :
       x.H.E →ₗ[ℂ] x.H.E →L⋆[ℂ] ℂ).mkContinuous (gatedShiftSize c B)
    (gatedShiftTest_bound hB hsmall)

/-- All spectator counts of the hard shift on the prescribed physical gate. -/
def hardShiftGatedRaising (hB : 0 < B) (hsmall : B ≤ c.mass/2) : Op x.H :=
  rieszBoundedForm (gatedShiftForm hB hsmall)

private theorem hardShiftGatedRaising_series (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (u v : x.H.E) :
    ⟪v, hardShiftGatedRaising hB hsmall u⟫_ℂ = ∑' n, gatedShiftBlock hB hsmall n u v :=
  rieszBoundedForm_inner _ u v

private theorem gatedShiftBlock_zero (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {N n : ℕ} (h : N < 3+n) (u : x.H.E) {v : x.H.E} (hv : finiteCount x N v) :
    gatedShiftBlock hB hsmall n u v = 0 := by
  let P := LowerClock.cut x B (n+3)
  let d := hardShiftData c hB hsmall
  have hzero : x.F.wave (3+n) (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul, liftSectors] using (liftSectors x).wave_smul (3+n) (0 : ℂ) (0 : x.H.E)
  have hw : x.F.wave (3+n) (P v) =ᵐ[volume] x.F.wave (3+n) 0 := by
    filter_upwards [LowerClock.cut_wave x B (n+3) (3+n) v,
      (finiteCount_iff N v).mp hv _ h, hzero] with k hk hvk hz
    rw [hk,hvk,hz]
    split_ifs <;> rfl
  unfold gatedShiftBlock
  rw [lowerClock_shiftLift_congr d n EventuallyEq.rfl hw]
  unfold RadialForms.lifted
  have he (b : Spins n) : ∀ᵐ k : Shell n ∂volume,
      spectator (r := 3) x (0 : x.H.E) k b =ᵐ[volume] (0 : Sector 3) := by
    filter_upwards [spectator_smul (r := 3) (0 : ℂ) (0 : x.H.E) b] with k hk
    simpa only [zero_smul] using hk
  have hz (b : Spins n) :
      (∫ k, LowerClock.shiftPair d (spectator x (P u) k b) (spectator x 0 k b)) = 0 := by
    rw [← integral_zero (μ := (volume : Measure (Shell n))) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [he b] with k hk
    rw [lowerClock_shiftPair_congr d EventuallyEq.rfl hk]
    simp [LowerClock.shiftPair, sectorInner, cartesian]
  change (RadialForms.coefficient 2 3 n : ℂ) *
    (∑ b : Spins n, ∫ k, LowerClock.shiftPair d (spectator x (P u) k b) (spectator x 0 k b)) = 0
  simp only [hz, Finset.sum_const_zero, mul_zero]

theorem hardShiftGatedRaising_entry (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {N : ℕ} (u v : x.H.E) (hv : finiteCount x N v) :
    ⟪v, hardShiftGatedRaising hB hsmall u⟫_ℂ =
      LowerClock.raising (hardShiftData c hB hsmall) N
        (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  rw [hardShiftGatedRaising_series, tsum_eq_sum (s := Finset.range (N-2))]
  · apply Finset.sum_congr rfl
    intro n hn
    exact gatedShiftBlock_cut hB hsmall (by have := Finset.mem_range.mp hn; omega) u v
  · intro n hn
    apply gatedShiftBlock_zero hB hsmall _ u hv
    rw [Finset.mem_range] at hn
    omega

/-- The lowering part is the Hilbert adjoint of the gated raising lift. -/
def hardShiftGatedSkew (hB : 0 < B) (hsmall : B ≤ c.mass/2) : Op x.H :=
  hardShiftGatedRaising hB hsmall - (hardShiftGatedRaising hB hsmall).adjoint

theorem hardShiftGatedSkew_adjoint (hB : 0 < B) (hsmall : B ≤ c.mass/2) :
    (hardShiftGatedSkew (x := x) hB hsmall).adjoint = -hardShiftGatedSkew hB hsmall := by
  simp [hardShiftGatedSkew, neg_sub]

theorem hardShiftGatedSkew_entry (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {N : ℕ} (u v : x.H.E) (hu : finiteCount x N u) (hv : finiteCount x N v) :
    LowerClock.shiftEntry (hardShiftData c hB hsmall) N u v
      ⟪v, hardShiftGatedSkew hB hsmall u⟫_ℂ := by
  refine ⟨fun n _ => ⟨(lowerClock_shiftGated_sections_bound hB hsmall N n u v).1,
    (lowerClock_shiftGated_sections_bound hB hsmall N n v u).1⟩, ?_⟩
  simp only [hardShiftGatedSkew, sub_apply, inner_sub_right, adjoint_inner_right]
  rw [← inner_conj_symm (hardShiftGatedRaising hB hsmall v) u,
    hardShiftGatedRaising_entry hB hsmall u v hv, hardShiftGatedRaising_entry hB hsmall v u hu]

end QG.Scalar.Scattering
