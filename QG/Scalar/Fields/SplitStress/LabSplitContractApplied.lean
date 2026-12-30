import QG.Scalar.Fields.SplitStress.LabSplitContractGraph
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.Laboratory.Communication.Probes.DoubleEntry
import QG.Scalar.Laboratory.Communication.Controllers.MomentumPrice

/-! The two external legs of the measured Wick contraction in the fixed frame. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal QG.Scalar.Measurements.Laboratory
open private wickContractIntegrand from QG.Scalar.Fields.SplitStress.LabSplitWickContract
open private screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {H : Hilbert} {K : Shell 3 → Spins 3 → ℂ}

private theorem double_average (R : Smoothing) (s t : Spins 3) (e b : Bool)
    (ρ : ℝ) (r : Space3) (n : ℕ) (q : MomentumPair) :
    doubleAverage c K R s t e b ρ r n q =
      labSplitContractAverage c K 1 0 0 s t e b false R ρ r (labSplitProbeProfile R n) q := by
  unfold doubleAverage labSplitContractAverage
  congr 1
  unfold doubleKernel labSplitWickContract
  exact integral_congr_ae (ae_of_all _ fun _ => mul_right_comm _ _ _)

private theorem double_average_reverse (R : Smoothing) (s t : Spins 3)
    (ρ : ℝ) (r : Space3) (n : ℕ) (q : MomentumPair) :
    doubleAverage c K R s t false true ρ r n q.swap =
      labSplitContractAverage c K 1 0 0 t s true false true R ρ r (labSplitProbeProfile R n) q := by
  have hω : pairFrequency false true q.swap = pairFrequency true false q := add_comm _ _
  have hm : pairMomentum false true q.swap = pairMomentum true false q := by
    simp only [pairMomentum, Prod.fst_swap, Prod.snd_swap, sub_eq_add_neg, add_comm]
  rw [doubleAverage, hω, hm, labSplitContractAverage]
  congr 1
  unfold doubleKernel labSplitWickContract
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [wickContractIntegrand, Prod.fst_swap, Prod.snd_swap, Bool.not_true,
    screenCoordinate_symmetric (t 2) (s 2) k]
  ring

private theorem contracted_price (S : Sectors H)
    {cut : ShearCut} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing)
    {d l : ℕ} (hdl : d + l = 2) (s t : Spins 3) (e b a : Bool)
    (hSplit : e ≠ b → d = 1 ∧ l = 1) {F : ℝ → Space3 → ℕ → Amp → Amp → ℂ}
    (hF : ∀ ρ r n f g, F ρ r n f g =
      symbol (pairLift hdl (s 1) (t 1)
        (labSplitContractAverage c K 1 0 0 s t e b a R ρ r (labSplitProbeProfile R n))) f g) :
    MomentumPrice c S F := by
  obtain ⟨D, hD, use⟩ := labSplitContract_graph (c := c) S hdl hC hK hlog hzero R
  refine ⟨D, hD, ?_⟩
  intro ρ hρ
  refine ⟨D, hD, ?_⟩
  intro r
  obtain ⟨hn, W, T, V, hT, hW, hV, hStage, hLimit, hJoint⟩ :=
    use ρ hρ r 1 Matrix.PosDef.one (by intro x y; norm_num) 0 0 s t e b a hSplit
  let A := labSplitContractAverage c K 1 0 0 s t e b a R ρ r
  refine ⟨d, l, fun n => pairLift hdl (s 1) (t 1) (A (labSplitProbeProfile R n)),
    pairLift hdl (s 1) (t 1) (A (fun _ => (labSplitFourierNormalization : ℂ))), W, T,
    fun n => pairLift_memLp hdl (s 1) (t 1) (hn n), fun n f g _ _ => hF ρ r n f g,
    hStage, hLimit, hW, ?_, ?_⟩
  · intro w
    have hEval : Continuous (fun P : Op H => P w) := continuous_id.clm_apply continuous_const
    exact (hEval.tendsto _).comp hT
  · intro hρ₂
    have hLog : 1 ≤ 1 + Real.log ρ := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
    exact ⟨V, hV.trans (le_mul_of_one_le_right
      (mul_nonneg hD (zpow_nonneg hρ.le _)) (Real.one_le_rpow hLog hD)), hJoint⟩

/-- For both internal screen coordinates and all orientations of the
external legs the measured contraction has the required momentum price. -/
theorem labSplit_double_price (S : Sectors H)
    {cut : ShearCut} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing)
    (s t : Spins 3) (e b : Bool) :
    MomentumPrice c S (fun ρ r n f g =>
      ∫ q : MomentumPair, doubleAverage c K R s t e b ρ r n q *
        incident e f g q.1 (s 1) * incident b f g q.2 (t 1)) := by
  cases e <;> cases b
  · apply contracted_price S hC hK hlog hzero R (d := 0) (l := 2) rfl s t false false false
      (by simp)
    intro ρ r n f g
    simp_rw [symbol_pairLift, pairJoin_symm_02, double_average]
    simp [incident, modeProd, Fin.prod_univ_two, mul_assoc]
  · apply contracted_price S hC hK hlog hzero R (d := 1) (l := 1) rfl t s true false true
      (fun _ => ⟨rfl, rfl⟩)
    intro ρ r n f g
    have hSwap : MeasurePreserving (MeasurableEquiv.prodComm : MomentumPair ≃ᵐ MomentumPair)
        (volume : Measure MomentumPair) volume := Measure.measurePreserving_swap
    rw [← hSwap.integral_comp', symbol_pairLift]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change doubleAverage c K R s t false true ρ r n q.swap *
      incident false f g q.2 (s 1) * incident true f g q.1 (t 1) = _
    rw [double_average_reverse, mul_right_comm]
    simp [pairJoin_symm_11, incident, modeProd]
  · apply contracted_price S hC hK hlog hzero R (d := 1) (l := 1) rfl s t true false false
      (fun _ => ⟨rfl, rfl⟩)
    intro ρ r n f g
    simp_rw [symbol_pairLift, pairJoin_symm_11, double_average]
    simp [incident, modeProd]
  · apply contracted_price S hC hK hlog hzero R (d := 2) (l := 0) rfl s t true true false
      (by simp)
    intro ρ r n f g
    simp_rw [symbol_pairLift, pairJoin_symm_20, double_average]
    simp [incident, modeProd, Fin.prod_univ_two, mul_assoc]

end QG.Scalar.Fields
