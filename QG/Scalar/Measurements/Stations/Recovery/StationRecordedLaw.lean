import QG.Scalar.Measurements.Stations.Recovery.StationRecordedRecovery
import QG.Scalar.Measurements.Stations.Recovery.StationBandTag
import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransfer

/-! The unhalved pilot law on the occupied input from the complete receiver comparison. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 4200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

open QG.Spectral
open QG.Scalar.Records (predual_of_error)

private theorem stationSignedDiagonal {ι : Type} [Fintype ι] (s : ι → ℝ)
    (hs : ∀ r, |s r| ≤ 1) :
    ∃ X : Op (Register ι), ‖X‖ ≤ 1 ∧ ∀ r, X (ket r) = (s r : ℂ) • ket r := by
  let B := stationRegisterBasis ι
  have hm (r : ι) : ‖(s r : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hs r
  refine ⟨boundedDiagonal B (fun r => (s r : ℂ)) zero_le_one hm,
    LinearMap.mkContinuous_norm_le _ zero_le_one _,fun r => ?_⟩
  rw [← stationRegisterBasis_ket r]
  apply B.repr.injective
  apply lp.ext
  funext i
  rw [boundedDiagonal_repr,map_smul]
  change (s i : ℂ) * B.repr (B r) i = (s r : ℂ) * B.repr (B r) i
  by_cases hi : i = r
  · rw [hi]
  · rw [B.repr_apply_apply,B.orthonormal.inner_eq_zero hi,mul_zero,mul_zero]

private theorem stationSignedBlock (D : Reader w S A T)
    (s : ↥T.records → ℝ) (X : Op (Register (↥T.records)))
    (hs : ∀ r, X (ket r) = (s r : ℂ) • ket r) (r : ↥T.records) :
    D.blockRead (D.record.left.pull X) r = (s r : ℂ) • (1 : Op D.lab.equipment) ∧
    D.blockRead ((s r : ℂ) • (1 : Op D.output)) r = (s r : ℂ) • (1 : Op D.lab.equipment) := by
  have h₀ : ⟪ket r,ket r⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,show ‖ket r‖ = 1 from (EuclideanSpace.basisFun _ ℂ).norm_eq_one r]
    norm_num
  constructor <;> apply operatorDiag <;> intro v
  · rw [D.blockSpec,D.record.first,D.record.inner,hs,inner_smul_right,h₀,
      smul_apply,one_apply_eq_self,inner_smul_right,mul_one]
  · rw [D.blockSpec,smul_apply,one_apply_eq_self,inner_smul_right,D.record.inner,h₀,one_mul,
      smul_apply,one_apply_eq_self,inner_smul_right]

/-- A single signed record test recovers the entire absolute distance for
each reduced input state, including all null records and vetoes. -/
theorem stationRecordedLaw (D : Reader w S A T) {β : P.box} (W : Writer w S P A E β L C)
    (M : Mask) (p : ScalarModel.Stations.Record → ℝ)
    (Φ : ↥T.records → Channel k.Message D.output) (Ξ : Channel k.Message D.output)
    (hSlice : ∀ r X Y, D.blockRead X r = D.blockRead Y r → (Φ r).pull X = (Φ r).pull Y)
    (hΞ : ∀ X, Ξ.pull X = ∑ r, (p r.val : ℂ) • (Φ r).pull X)
    {δ : ℝ} (hError : ErrorLE (received D W M) Ξ.pull δ)
    {ρ : State k.Message} {σ : State x.H} (hσ : Reduced (atPilot T W) ρ σ) :
    pilotRecordDistance T (T.probability σ) p ≤ δ := by
  let d (r : ↥T.records) := T.probability σ r.val - p r.val
  let s (r : ↥T.records) : ℝ := if 0 ≤ d r then 1 else -1
  have hs (r) : s r * d r = |d r| := by
    by_cases hr : 0 ≤ d r
    · rw [show s r = 1 from ite_eq_left hr,one_mul,abs_of_nonneg hr]
    · rw [show s r = -1 from ite_eq_right hr,neg_one_mul,abs_of_neg (lt_of_not_ge hr)]
  obtain ⟨X,hX,hDiag⟩ := stationSignedDiagonal s (by intro r; dsimp only [s]; split <;> norm_num)
  let F := D.record.left.pull X
  have hBlock := stationSignedBlock D s X hDiag
  have hForm (r) : (Φ r).pull F = (s r : ℂ) • 1 := by
    rw [hSlice r F _ ((hBlock r).1.trans (hBlock r).2.symm),map_smul,Channel.total]
  have hLaw : (ρ.read (Ξ.pull F)).re = ∑ r : ↥T.records, s r * p r.val := by
    rw [hΞ]
    let f := (readFunctional ρ).toLinearMap
    change (f (∑ r, (p r.val : ℂ) • (Φ r).pull F)).re = _
    have hOne : f 1 = 1 := readOne ρ
    rw [map_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul,hForm,map_smul,hOne,smul_eq_mul,smul_eq_mul,mul_one,← Complex.ofReal_mul,
      Complex.ofReal_re,mul_comm]
  obtain ⟨I,hI⟩ := D.supply.1
  have hAction (r : ↥T.records) :
      oneKraus (T.outcome r.val) (D.init (pullOp (D.U M r.val (L*P.time))
        (D.lab.split.right.pull (D.blockRead F r)))) =
      (s r : ℂ) • ((T.outcome r.val).adjoint * T.outcome r.val) := by
    rw [(hBlock r).1,map_smul,Channel.total,← rotationPull,map_smul,Channel.total,
      hI,map_smul,Channel.total]
    change sandwich (T.outcome r.val) _ = _
    rw [map_smul]
    rfl
  have hAct : (ρ.read (received D W M F)).re =
      ∑ r : ↥T.records, s r * T.probability σ r.val := by
    rw [received,Function.comp_apply,← hσ,D.read]
    change (readFunctional σ _).re = _
    simp only [hAction,map_sum,map_smul,smul_eq_mul,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  obtain ⟨A₀,B₀,hEq,hCost⟩ := hError
  obtain ⟨σ₀,hσ₀⟩ := channelState A₀ ρ
  obtain ⟨τ₀,hτ₀⟩ := channelState B₀ ρ
  have hDist := predual_of_error
    (show ErrorLE A₀.pull B₀.pull δ from ⟨A₀,B₀,fun _ => ⟨rfl,rfl⟩,hCost⟩)
    (Set.mem_univ ρ) (show Reduced A₀.pull ρ σ₀ from fun V => (hσ₀ V).symm)
    (show Reduced B₀.pull ρ τ₀ from fun V => (hτ₀ V).symm)
  have hTest : ‖σ₀.read F - τ₀.read F‖ ≤ δ :=
    (le_csSup (unitBound σ₀ τ₀) ⟨F,Set.mem_univ _,
      (pullNorm D.record.left.toOperation X).trans hX,rfl⟩).trans hDist
  have h := (Complex.re_le_norm _).trans hTest
  rw [Complex.sub_re,← hσ₀,← hτ₀,← (hEq F).1,← (hEq F).2,hAct,hLaw,
    ← Finset.sum_sub_distrib] at h
  rw [pilotRecordDistance,← Finset.sum_coe_sort]
  exact (Finset.sum_congr rfl fun r _ => (hs r).symm.trans (mul_sub _ _ _)).le.trans h

end QG.Scalar.Measurements.Stations
