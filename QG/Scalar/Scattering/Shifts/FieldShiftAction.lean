import QG.Scalar.Scattering.Shifts.FieldChartForm
import QG.Scalar.Scattering.Shifts.FieldShiftError
import QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftInstalled

/-! Transport through the complete hard shift. The low outgoing energy
cost tends to zero in operator norm before the occupation sum is taken. -/

noncomputable section
open Filter Set MeasureTheory NormedSpace
open scoped InnerProductSpace ENNReal Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass HardShift
open private gatedShiftBlock gatedShiftBlock_bound gatedShiftPrice_nonneg gatedShiftPrice_summable
  hardShiftGatedRaising_series from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by unfold sampleMeasure; infer_instance

private local instance : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

private local instance : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

variable {c : Constants} {x : Realized c} {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)

private theorem fieldShift_price (c : Constants) :
    Tendsto (fun ε : ℝ => Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ) *
      Real.sqrt (hardShiftSectionPrice c ε).toReal) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε : ℝ => (hardShiftSectionPrice c ε).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hs := (h.const_mul (hardShiftSchurConstant c).toReal).const_mul
      (ENNReal.ofReal (|c.vertex|^2)).toReal |>.const_mul (16 : ℝ≥0∞).toReal
    simp only [mul_zero] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [hardShiftSectionPrice, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (le_of_lt (mem_Ioi.mp hε))]
  simpa only [Real.sqrt_zero, mul_zero] using
    ht.sqrt.const_mul (Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ))

private theorem fieldShift_section (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (b : Spins n) (out : Bool) :
    FieldStarForm x out (fun u v => ∫ k, LowerClock.shiftPair (hardShiftData c hB hb)
      (spectator x u k b) (spectator x v k b)) := by
  apply FieldStarForm.approx
  intro δ hδ
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ c.mass :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (planck_pos c))
  obtain ⟨ε,hε,hεm,hprice⟩ := (hpos.and (hsmall.and
    ((fieldShift_price c).eventually (gt_mem_nhds hδ)))).exists
  refine ⟨fieldShiftSlab hB hb hε hεm ϑ n b, ?_, fun u v =>
    (fieldShiftError hB hb hε hεm ϑ n b u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice.le
        (norm_nonneg _)) (norm_nonneg _))⟩
  unfold fieldShiftSlab
  apply FieldStarForm.mul
  apply FieldStarForm.sum
  intro a _
  apply FieldStarForm.sum
  intro i _
  apply FieldStarForm.sum
  intro s _
  exact fieldChart_form x ϑ fieldShiftIn fieldShiftOut b s a
    (fieldShiftKernel_bound hB hb hε hεm n i a s) fieldShiftKernel_support out

private theorem fieldShift_block (x : Realized c) (ϑ : Cutoff) (n : ℕ) (out : Bool) :
    FieldStarForm x out (gatedShiftBlock hB hb n) := by
  unfold gatedShiftBlock
  refine FieldStarForm.cut (P := LowerClock.cut x B (n+3)) ?_
    (lowerClock_cut_adjoint B _) (fieldFamilies_cut x B _ out)
  unfold RadialForms.lifted
  apply FieldStarForm.mul
  apply FieldStarForm.sum
  intro b _
  exact fieldShift_section hB hb x ϑ n b out

/-- Both the complete raising sum and its Hilbert adjoint preserve
the eventual norm closure of positive split families. -/
theorem fieldShift_raising (x : Realized c) (ϑ : Cutoff) (out : Bool) :
    let R := hardShiftGatedRaising (x := x) hB hb
    FieldAction out (fieldFamilies x) (fieldFamilies x) R ∧
      FieldAction out (fieldFamilies x) (fieldFamilies x) R.adjoint := by
  intro R
  obtain ⟨T,hT,ha,hb'⟩ := FieldStarForm.tsum (gatedShiftBlock hB hb)
    (fun n => fieldShift_block hB hb x ϑ n out) (gatedShiftPrice_summable hB)
    (fun n => gatedShiftPrice_nonneg n) (gatedShiftBlock_bound hB hb)
  have he : R = T := ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v =>
    (hardShiftGatedRaising_series hB hb u v).trans (hT u v).symm
  rw [he]
  exact ⟨ha,hb'⟩

/-- No restriction on the signed flow time remains. -/
theorem LowerClockPrescription.fieldShift {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data} {L : LowerClock.Data p A ϑ d B}
    (h : LowerClockPrescription L) (out : Bool) (s : ℝ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (L.shift.run s)) := by
  have hpos := L.shifts.small.1
  obtain ⟨ha,had⟩ := fieldShift_raising hpos h.half x ϑ out
  have he : unitaryOp (L.shift.run s) = exp (s • hardShiftGatedSkew hpos h.half) := by
    rw [Fields.rareReturn_hardShift_flow_eq_of_data L hpos h.half h.shifts]
    exact ContinuousLinearMap.ext (hardShiftGatedFlow_apply hpos h.half s)
  rw [he, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  exact fieldFamilies_exp ((ha.sub had).smul _)

end QG.Scalar.Scattering
