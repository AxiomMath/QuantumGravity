import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries
import QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
import QG.Scalar.Laboratory.Communication.Offers.PilotTrajectory

/-! The dated ordinary pilot displacement preserves vacancy off the pilots. -/

noncomputable section
open Filter Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open private graph_inner from QG.Boson.Propagation
open private labNumber_pred labQuadratureQ labQuadratureP labQuadrature_raise
  labQuadrature_annihilate labQuadrature_factor_ne_zero from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
open private zeroOccupation_closed from QG.Scalar.Laboratory.Communication.Offers.GateSpectator

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)}

private theorem datedPilot_inner_eq_zero_off_pilots (D : Ordinary A)
    (y : Means (StageIndex n)) (u : ℝ) (hOff : ∀ i ∉ StageLayout.pilotModes n, y i u = 0)
    (i : StageIndex n) (hi : i ∉ StageLayout.pilotModes n) (z : D.rem.E)
    {a : StageIndex n → ℕ} (ha : a i ≠ 0) (v : D.rem.E) :
    ⟪D.V a v, x.F.D (datedPilotLabel A y u) (D.V 0 z)⟫_ℂ = 0 := by
  rw [← pilotShiftAt_eq_dated A (StageLayout.pilotModes n) y u hOff]
  let U := pilotShiftAt A (StageLayout.pilotModes n) y u
  let Q := w.freeΦ (A.q i)
  let P := w.freeΦ (A.p i)
  let b := changeNumber a i (a i - 1)
  let up := Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) v
  let down := Real.sqrt (b i : ℝ) • D.V (changeNumber b i (b i - 1)) v
  let up₀ := D.V (changeNumber 0 i 1) z
  have hq : Graph Q.operator (D.V b v) (labQuadratureQ up down) := (D.ladder i b v).1
  have hp : Graph P.operator (D.V b v) (labQuadratureP up down) := (D.ladder i b v).2
  have hLineQ := w.ordinary _ (A.skew.1 i).1
  have hLineP := w.ordinary _ (A.skew.1 i).2
  have hMapsQ := Fields.stone_law hLineQ hLineQ U (fun r ξ =>
    (pilotMomentum_lines A (StageLayout.pilotModes n) (fun k => -y k u) i hi r ξ).1)
  have hMapsP := Fields.stone_law hLineP hLineP U (fun r ξ =>
    (pilotMomentum_lines A (StageLayout.pilotModes n) (fun k => -y k u) i hi r ξ).2)
  have hq₀ : Graph Q.operator (U (D.V 0 z)) (U (labQuadratureQ up₀ 0)) := by
    apply (transferGraph hMapsQ freqMeas _ _).mp
    change Graph Q.operator (D.V 0 z) (labQuadratureQ up₀ 0)
    simpa only [up₀, labQuadratureQ, Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one,
      one_smul, Real.sqrt_zero, zero_smul] using (D.ladder i 0 z).1
  have hp₀ : Graph P.operator (U (D.V 0 z)) (U (labQuadratureP up₀ 0)) := by
    apply (transferGraph hMapsP freqMeas _ _).mp
    change Graph P.operator (D.V 0 z) (labQuadratureP up₀ 0)
    simpa only [up₀, labQuadratureP, Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one,
      one_smul, Real.sqrt_zero, zero_smul] using (D.ladder i 0 z).2
  have he : ⟪labQuadratureQ up down - Complex.I • labQuadratureP up down, U (D.V 0 z)⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_I, neg_mul, sub_neg_eq_add,
      graph_inner Q hq hq₀, graph_inner P hp hp₀, ← inner_smul_right, ← inner_add_right,
      ← map_smul, ← map_add, labQuadrature_annihilate, map_zero, inner_zero_right]
  rw [labQuadrature_raise, inner_smul_left, mul_eq_zero] at he
  have hUp := he.resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr labQuadrature_factor_ne_zero)
  change ⟪Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) v, U (D.V 0 z)⟫_ℂ = 0 at hUp
  rw [labNumber_pred (Nat.pos_of_ne_zero ha), ← Complex.coe_smul, inner_smul_left,
    Complex.conj_ofReal, mul_eq_zero] at hUp
  exact hUp.resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

/-- Every nonpilot coordinate is still in occupation zero after the
ordinary dated displacement of a vector in the all-zero column. -/
theorem datedPilot_mem_zeroOccupation_off (D : Ordinary A)
    (y : Means (StageIndex n)) (u : ℝ) (hOff : ∀ i ∉ StageLayout.pilotModes n, y i u = 0)
    {v : x.H.E} (hv : v ∈ range (D.V 0)) (i : StageIndex n) (hi : i ∉ StageLayout.pilotModes n) :
    x.F.D (datedPilotLabel A y u) v ∈ zeroOccupation D.toColumns i := by
  obtain ⟨z, rfl⟩ := hv
  let ξ := x.F.D (datedPilotLabel A y u) (D.V 0 z)
  refine (zeroOccupation_closed D.toColumns i).mem_of_tendsto
    (OccupationSeries.column_hasSum D.toColumns ξ) (Eventually.of_forall fun s => ?_)
  apply Submodule.sum_mem
  intro a _
  change D.V a ((D.V a).toContinuousLinearMap.adjoint ξ) ∈ zeroOccupation D.toColumns i
  by_cases ha : a i = 0
  · exact column_mem_zeroOccupation D.toColumns ha _
  have hCoeff : (D.V a).toContinuousLinearMap.adjoint ξ = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact datedPilot_inner_eq_zero_off_pilots D y u hOff i hi z ha v
  rw [hCoeff, map_zero]
  exact Submodule.zero_mem _

/-- The joint ordinary vacancy projection is diagonal on the complete
columns and fixes every vector whose tested coordinates are vacant. -/
private theorem occupationVacancyProjection_exists {H : Hilbert} {ι : Type}
    (D : Columns H (ι → ℕ)) (axes : Set ι) :
    ∃ P : Op H, IsStarProjection P ∧
      (∀ a v, P (D.V a v) = if ∀ i ∈ axes, a i = 0 then D.V a v else 0) ∧
      ∀ ξ : H.E, (∀ i ∈ axes, ξ ∈ zeroOccupation D i) → P ξ = ξ := by
  let K := ⨅ i : axes, zeroOccupation D i.val
  have hClosed : IsClosed (K : Set H.E) := by
    rw [show (K : Set H.E) = ⋂ i : axes, (zeroOccupation D i.val : Set H.E) from Submodule.coe_iInf _]
    exact isClosed_iInter fun i => zeroOccupation_closed D i.val
  let _ : CompleteSpace K := hClosed.completeSpace_coe
  refine ⟨K.starProjection, isStarProjection_starProjection, ?_, ?_⟩
  · intro a v
    by_cases ha : ∀ i ∈ axes, a i = 0
    · rw [ite_eq_left ha]
      exact Submodule.starProjection_eq_self_iff.mpr ((Submodule.mem_iInf _).mpr
        fun i => column_mem_zeroOccupation D (ha i.val i.property) v)
    · rw [ite_eq_right ha]
      obtain ⟨i, hi, hai⟩ : ∃ i ∈ axes, a i ≠ 0 := by push Not at ha; exact ha
      apply (K.starProjection_apply_eq_zero_iff).mpr
      apply (Submodule.mem_orthogonal' _ _).mpr
      intro ξ hξ
      have hVacant := (Submodule.mem_iInf _).mp hξ (⟨i, hi⟩ : axes)
      obtain ⟨f, hf⟩ := (mem_zeroOccupation_iff D i ξ).mp hVacant
      have hSum := ((innerSL ℂ (D.V a v)).hasSum hf).tsum_eq
      have hTerms (p : {p : ι → ℕ // p i = 0}) : ⟪D.V a v, D.V p.val (f p)⟫_ℂ = 0 :=
        D.orthogonal _ _ (fun h => hai (by rw [h]; exact p.property)) v (f p)
      simpa only [innerSL_apply_apply, hTerms, tsum_zero] using hSum.symm
  · intro ξ hξ
    exact Submodule.starProjection_eq_self_iff.mpr ((Submodule.mem_iInf _).mpr
      fun i => hξ i.val i.property)

end QG.Scalar.Measurements.Laboratory
