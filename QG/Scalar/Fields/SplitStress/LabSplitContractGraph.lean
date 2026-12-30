import QG.Scalar.Fields.SplitStress.LabSplitContractLimit
import QG.Scalar.Fields.SplitStress.LabSplitContractSchur
import QG.Scalar.Fields.SplitStress.LabSplitHigherLimit
import QG.Scalar.Fields.SplitStress.LabSplitPairSchur
import QG.Scalar.Fields.SplitStress.LabSplitPairTransfer

/-! The screened Wick contraction on the third free and joint energy graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

/-- The stage operators converge on the third free-energy graph. On the
third joint graph the limit has a common inverse-cube price for same-sign
pair kernels and mixed kernels with one leg on each side. -/
theorem labSplitContract_graph {c : Constants} (S : Sectors H) {d l : ℕ} (hdl : d + l = 2)
    {cut : ShearCut} {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing) :
    let E := (S.fock c.hbar).energy
    let J := S.jointEnergy c.hbar 1
    ∃ D ≥ (0 : ℝ), ∀ (ρ : ℝ), 0 < ρ → ∀ (r : Space3) (h : Mat3), h.PosDef →
      (∀ x y, |h x y - (1 : Mat3) x y| ≤ 3 / 16) →
      ∀ (i j : Index) (s t : Spins 3) (e b a : Bool), (e ≠ b → d = 1 ∧ l = 1) →
        let U := labSplitContractAverage c K h i j s t e b a R ρ r
        let F := fun n => U (labSplitProbeProfile R n)
        (∀ n, MemLp (F n) 2 volume) ∧
        let G := U (fun _ => (labSplitFourierNormalization : ℂ))
        ∃ (W : ℕ → Op H) (T V : Op H), Tendsto W atTop (𝓝 T) ∧
          (∀ n, ‖W n‖ ≤ D) ∧ ‖V‖ ≤ D * ρ^(-3 : ℤ) ∧
          (∀ n v w, ⟪v,W n w⟫_ℂ =
            normal S (pairLift hdl (s 1) (t 1) (F n)) v (graphInverse E 3 w)) ∧
          (∀ v w, ⟪v,T w⟫_ℂ = normal S (pairLift hdl (s 1) (t 1) G) v (graphInverse E 3 w)) ∧
          (∀ v w, ⟪v,V w⟫_ℂ = normal S (pairLift hdl (s 1) (t 1) G) v (graphInverse J 3 w)) := by
  intro E J
  have hDegree : d + l ≤ 4 := hdl.le.trans (by decide)
  obtain ⟨P, hP, hLimits⟩ := labSplitContractAverage_limit (c := c) hC hK hlog hzero R
  obtain ⟨Q, hQ, hSchur⟩ := labSplitContractAverage_schur (c := c) hC hK hlog hzero R
  obtain ⟨A, hA, hApplied⟩ := labSplitHigherNormal_energy_tendsto S c.quantum hDegree
  obtain ⟨M, hM, hSameSign⟩ := labSplitHigherNormal_jointEnergy S c.quantum hDegree
  let N := movingRemovalConstant 1 * movingRemovalConstant 1
  let D := max (A * P) (max (M * P) (N * Q))
  have hStagePrice : A * P ≤ D := le_max_left _ _
  have hSamePrice : M * P ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hMixedPrice : N * Q ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, (mul_nonneg hA hP).trans hStagePrice, ?_⟩
  intro ρ hρ r h hh hClose i j s t e b a hSplit U F
  let G := U (fun _ => (labSplitFourierNormalization : ℂ))
  obtain ⟨_, hG, hBare, hn, hf, hg, hConv, hNorm, hSameNorm⟩ :=
    hLimits ρ hρ r h hh hClose i j s t e b a
  obtain ⟨hn', hf', hConv', hNorm'⟩ := labSplit_pairLift_transfer hdl (s 1) (t 1) hn hf hConv hNorm
  have hWidth : 0 ≤ ρ^(-3 : ℤ) := zpow_nonneg hρ.le _
  have hJoint : ∃ V : Op H, ‖V‖ ≤ D * ρ^(-3 : ℤ) ∧
      ∀ v w, ⟪v,V w⟫_ℂ = normal S (pairLift hdl (s 1) (t 1) G) v (graphInverse J 3 w) := by
    by_cases he : e = b
    · obtain ⟨V, hV, hEntry⟩ := hSameSign (pairLift_memLp hdl (s 1) (t 1) hg)
      refine ⟨V, ?_, hEntry⟩
      calc
        ‖V‖ ≤ M * ‖hg.toLp G‖ := by rwa [labSplit_pairLift_norm hdl (s 1) (t 1) hg] at hV
        _ ≤ M * (P * ρ^(-3 : ℤ)) := mul_le_mul_of_nonneg_left (hSameNorm he) hM
        _ = (M * P) * ρ^(-3 : ℤ) := (mul_assoc _ _ _).symm
        _ ≤ D * ρ^(-3 : ℤ) := mul_le_mul_of_nonneg_right hSamePrice hWidth
    · obtain ⟨hd, hl⟩ := hSplit he
      subst d
      subst l
      obtain ⟨hRow, hCol⟩ := hSchur ρ hρ r h hh hClose i j s t e b a he
      obtain ⟨V, hV, hEntry⟩ := labSplit_pairLift_schur S c.quantum (s 1) (t 1) hG
        (mul_nonneg hQ hWidth) hRow hCol
      refine ⟨V, hV.trans ?_, hEntry⟩
      change N * (Q * ρ^(-3 : ℤ)) ≤ D * ρ^(-3 : ℤ)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMixedPrice hWidth
  obtain ⟨W, T, hT, hW, hEntry, hLimit⟩ := hApplied
    (fun n => pairLift hdl (s 1) (t 1) (F n)) (pairLift hdl (s 1) (t 1) G) hn' hf' hConv' hNorm'
  obtain ⟨V, hV, hRep⟩ := hJoint
  exact ⟨hBare, W, T, V, hT, fun n => (hW n).trans hStagePrice, hV, hEntry, hLimit, hRep⟩

end QG.Scalar.Fields
