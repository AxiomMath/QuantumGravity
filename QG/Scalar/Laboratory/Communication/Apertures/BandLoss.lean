import QG.Scalar.Laboratory.Communication.Apertures.BandReader
import QG.Scalar.Laboratory.Communication.Apertures.IncidentPairing
import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows
import QG.Scalar.Laboratory.Communication.Probes.SignedFlight

/-! Moving from the larger band to the actual finite-fibre placement
costs the frame multiplier loss and the placement miss. -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ} {S : Sectors x.H}
  {T : x.H.E →L[ℂ] FrameSpace x.H}

theorem centreColumnError_symm (v w : ℕ → x.H.E) :
    centreColumnError v w = centreColumnError w v := by
  unfold centreColumnError
  exact tsum_congr fun i => by rw [norm_sub_rev]

theorem centreColumnError_le (v u w : ℕ → x.H.E) :
    centreColumnError v w ≤ 2 * (centreColumnError v u + centreColumnError u w) := by
  unfold centreColumnError
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have h := norm_sub_le_norm_sub_add_norm_sub (v i) (u i) (w i)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖v i - u i‖ - ‖u i - w i‖)]

theorem BandReader.selection (hT : BandReader x S j T) {D : Labels x j}
    {u : Forty → x.H.E} {b : x.H.E} (hb : highColumn D u b) :
    D.U (T.adjoint (hb.1.toLp u)) = b := by
  apply ext_inner_left ℂ
  intro v
  rw [← QG.Scalar.Laboratory.labels_selection_symmetric, ContinuousLinearMap.adjoint_inner_right, hb.2,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hT.selected D v, hb.1.coeFn_toLp] with X hv hu
  rw [hv, hu]

theorem BandReader.column_loss (hT : BandReader x S j T) {D : Labels x j}
    {u : Forty → x.H.E} {b : x.H.E} (hb : highColumn D u b) :
    ENNReal.ofReal (‖T.adjoint (hb.1.toLp u) - b‖^2) ≤
      sectionMass u - ENNReal.ofReal (‖b‖^2) := by
  rw [sectionMass_eq hb.1, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hPair : ⟪T.adjoint (hb.1.toLp u), b⟫_ℂ = ⟪b, b⟫_ℂ := by
    conv_lhs => rhs; rw [← selected_of_highColumn hb]
    rw [← QG.Scalar.Laboratory.labels_selection_symmetric, hT.selection hb]
  rw [norm_sub_sq (𝕜 := ℂ), hPair, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (hT.adjoint_bound (hb.1.toLp u)) 2]

def bandLift (T : x.H.E →L[ℂ] FrameSpace x.H) (a : ℝ) (j : ℕ)
    {u : ℕ → Forty → x.H.E} (hu : ∀ i, MemLp (u i) 2 volume) (i : ℕ) : x.H.E :=
  cis (-baseMass j * (a + physicalS j)) • T.adjoint ((hu i).toLp (u i))

variable {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}
  {U : Canonical.Timing.StockBand A j ε}
  {u : ℕ → Forty → x.H.E} {v : ℕ → x.H.E} {a : ℝ} {B R : ℝ≥0∞}

def bandLoss (j : ℕ) (R : ℝ≥0∞) := 2 * (R + ENNReal.ofReal ((physicalS j)^(-4:ℤ)))

theorem BandReader.placement (hT : BandReader x S j T)
    (hf : FrameEstimate U.labels U.P u R) {b : ℕ → x.H.E}
    (hb : ∀ i, highColumn U.labels (u i) (b i)) (a : ℝ) :
    centreColumnError (bandLift T a j hf.finite)
      (fun i => cis (-baseMass j * (a + physicalS j)) • U.P (b i)) ≤ bandLoss j R := by
  have hCut : centreColumnError (fun i => T.adjoint ((hf.finite i).toLp (u i))) b ≤ R :=
    (ENNReal.tsum_le_tsum fun i => hT.column_loss (hb i)).trans (hf.exit b hb)
  have hMiss : centreColumnError b (fun i => U.P (b i)) ≤ ENNReal.ofReal ((physicalS j)^(-4:ℤ)) := by
    rw [centreColumnError_symm]
    exact hf.miss b hb
  simp only [bandLift, centreColumnError, ← smul_sub, norm_smul, cis,
    Complex.norm_exp_I_mul_ofReal, one_mul]
  exact (centreColumnError_le _ b _).trans (mul_le_mul' le_rfl (add_le_add hCut hMiss))

theorem BandReader.compare (hT : BandReader x S j T) (hf : FrameEstimate U.labels U.P u R)
    (h : centreColumnError (x.J.symm ∘ v) (bandLift T a j hf.finite) ≤ B) :
    ColumnComparison U a v u (2 * (B + bandLoss j R)) := by
  intro b hb
  exact (centreColumnError_le (x.J.symm ∘ v) (bandLift T a j hf.finite)
    (fun i => cis (-baseMass j * (a + physicalS j)) • U.P (b i))).trans
      (mul_le_mul' le_rfl (add_le_add h (hT.placement hf hb a)))

theorem BandReader.lift_comparison (hT : BandReader x S j T) (hj : 2 ≤ j)
    (hf : FrameEstimate U.labels U.P u R) (h : ColumnComparison U a v u B) :
    centreColumnError (x.J.symm ∘ v) (bandLift T a j hf.finite) ≤ 2 * (B + bandLoss j R) := by
  choose b hb using fun i => (QG.Scalar.Laboratory.labels_highColumn_exists U.labels hj (hf.finite i)).exists
  refine (centreColumnError_le _ (fun i => cis (-baseMass j * (a + physicalS j)) • U.P (b i)) _).trans
    (mul_le_mul' le_rfl (add_le_add (h b hb) ?_))
  rw [centreColumnError_symm]
  exact hT.placement hf hb a

end QG.Scalar.Measurements.Laboratory
