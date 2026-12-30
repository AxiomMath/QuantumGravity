import QG.Scalar.Fields.SplitStress.LabSplitSinglePhase
import QG.Scalar.Fields.SplitStress.LabSplitSingleDecay
import QG.Scalar.Fields.Reconstruction.ProbeRemovalWeight

/-! The single open contraction with both physical averaging factors.
The norm bound includes the removal weight at the origin. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open private measurable_probeRemovalWeight probeRemovalWeight_nonneg
  from QG.Scalar.Fields.Reconstruction.ProbeRemovalWeight

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The laboratory coefficient after contracting the second spin with the
ordinary axis and applying the prescribed common time and space averages. -/
def labSplitSingleAverage (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s : Spins 3) (e b : Bool) (R : Smoothing) (ρ : ℝ) (r : Space3)
    (g : Space3 → ℂ) (k : Space3) : ℂ :=
  labSplitTimeFactor R ρ (labSplitLegSign e * ‖k‖) *
    (labSplitCenterFactor R ρ r (-(reflectLeg e k)) * labSplitSingleOpen c K h i j s e b g k)

/-- A common bound for every centre, cutoff and orientation. Convergence holds
also with the full first-order weight for the free graph. -/
theorem labSplitSingleAverage_limit {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing) :
    ∃ D ≥ (0 : ℝ), ∀ (ρ : ℝ), 0 < ρ → ∀ (r : Space3) (h : Mat3), h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (i j : Index) (s : Spins 3) (e b : Bool),
        let U := labSplitSingleAverage c K h i j s e b R ρ r
        let F := fun n => U (labSplitProbeProfile R n)
        let G := U (fun _ => (labSplitFourierNormalization : ℂ))
        (∀ n, MemLp (F n) 2 volume) ∧ MemLp G 2 volume ∧
        ∃ (hn : ∀ n, MemLp (fun k => (probeRemovalWeight 1 k : ℂ) * F n k) 2 volume)
          (hf : MemLp (fun k => (probeRemovalWeight 1 k : ℂ) * G k) 2 volume),
          Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
          (∀ n, ‖(hn n).toLp _‖ ≤ D * ρ^(-3 : ℤ)) ∧ ‖hf.toLp _‖ ≤ D * ρ^(-3 : ℤ) := by
  obtain ⟨A, hA, openLeg⟩ := labSplitSingleOpen_limit (c := c) hC hK hlog hzero
  obtain ⟨B, hB, time⟩ := labSplitSingleDecay R
  refine ⟨B * A, mul_nonneg hB hA, ?_⟩
  intro ρ hρ r h hh hClose i j s e b U F G
  obtain ⟨hm, ht, hp, _⟩ := openLeg R h hh hClose i j s e b
  let Z (k : Space3) := labSplitCenterFactor R ρ r (-(reflectLeg e k))
  let V (g : Space3 → ℂ) (k : Space3) := Z k * labSplitSingleOpen c K h i j s e b g k
  have hZ : Measurable Z :=
    (labSplitCenterFactor_continuous R ρ r).measurable.comp (reflectLeg e).measurable.neg
  have hSign : labSplitLegSign e = 1 ∨ labSplitLegSign e = -1 := by
    cases e <;> simp [labSplitLegSign]
  have estimate (w : Space3 → ℝ) (hw : Measurable w)
      (hW : ∀ k, |w k| ≤ (1 + ‖k‖) * removalWeight k) :=
    time hρ hA hSign hw hW (F := fun n => V (labSplitProbeProfile R n))
      (G := V (fun _ => (labSplitFourierNormalization : ℂ))) (fun n => hZ.mul (hm n))
      (ae_of_all _ fun k => (ht k).const_mul (Z k))
      (fun n => ae_of_all _ fun k => by
        obtain ⟨hN, hz⟩ := hp n k
        dsimp only [V]
        rw [norm_mul]
        exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (labSplitCenterFactor_norm ..)).trans hN,
          fun hk => by rw [hz hk, mul_zero]⟩)
  obtain ⟨hn, hf, _⟩ := estimate (fun _ => 1) measurable_const (fun k => by
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))
  simp only [Complex.ofReal_one, one_mul] at hn hf
  refine ⟨hn, hf, ?_⟩
  have hW := estimate (probeRemovalWeight 1) (measurable_probeRemovalWeight 1) (fun k => by
    rw [abs_of_nonneg (probeRemovalWeight_nonneg 1 k), probeRemovalWeight, pow_one])
  simpa only [F, G, U, labSplitSingleAverage, V, Z, mul_assoc] using hW

end QG.Scalar.Fields
