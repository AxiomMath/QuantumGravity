import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Reconstruction.ReconstructRank

/-! Annular approximation in a fixed response label norm. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private annular_weight_away from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false

/-- Approximate the weighted amplitude by annular labels and divide the
approximants by the label weight on their support. -/
theorem response_annular_approx (m : ℕ) {u : Amp} (_hu : Amplitude u)
    (hw : Amplitude (weightAmp (labelWeight m) u)) :
    ∃ a : ℕ → Amp, (∀ n, Annular (a n)) ∧
      Tendsto (fun n => normAmp (weightAmp (labelWeight m) (a n - u))) atTop (𝓝 0) := by
  choose g hg hNear using fun n : ℕ =>
    annular_approx_amp hw (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
  let a (n : ℕ) := weightedAmp (g n) fun k => (labelWeight m k)⁻¹
  have hWeight (k : Space3) : labelWeight m k ≠ 0 := by
    unfold labelWeight
    positivity
  have ha (n : ℕ) : Annular (a n) := by
    apply annular_weight_away (hg n)
    intro q k hk
    have hn : ContDiffAt ℝ q (fun k : Space3 => ‖k‖) k := contDiffAt_norm ℝ hk
    have hLabel : ContDiffAt ℝ q (labelWeight m) k :=
      (contDiffAt_const.add hn |>.pow m).mul
        (contDiffAt_const.add (hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hk)))
    exact hLabel.inv (hWeight k)
  have hCancel (n : ℕ) : weightAmp (labelWeight m) (a n) = g n := by
    funext k
    change labelWeight m k • ((labelWeight m k)⁻¹ • g n k) = g n k
    exact smul_inv_smul₀ (hWeight k) _
  refine ⟨a, ha, squeeze_zero (fun _ => Real.sqrt_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop))⟩
  intro n
  rw [weightAmp_sub, hCancel n, ← ampLp_norm (amplitude_sub (hg n).1 hw),
    ampLp_sub (hg n).1 hw, norm_sub_rev, ← ampLp_sub hw (hg n).1,
    ampLp_norm (amplitude_sub hw (hg n).1)]
  exact (hNear n).le

end QG.Scalar.Fields
