import QG.Scalar.Fields.Newton.Readings.NewtonReadForm
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadDifferentialAlgebra

/-! The quadratic Newton reading defines a symmetric physical differential. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The quadratic reading inserts the variation in both slots of every
ordered product of Stone lines. -/
def highReadVariation {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (u : Fin d → Amp) (v : ValidAmp) : Amp :=
  ∑ a : Fin 2 → Fin d, newtonReadCoefficient g x 2 a •
    broadProductDirection (u (a 0)) (u (a 1)) v

private def readingEmbedding (d : ℕ) : (Fin 2 → Fin d) ↪ ℕ :=
  (Fintype.equivFin (Fin 2 → Fin d)).toEmbedding.trans Fin.valEmbedding

/-- The two insertions implement the commutator of the ordered quadratic reading
on the joint energy core. -/
theorem high_read_variation (c : Constants) {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (u : Fin d → Amp)
    (B : Fin d → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1)))
    (h : ∀ i, BroadLine c (u i) (B i)) :
    BroadHessianAt c (highReadVariation g x u) (newtonReadLayer g x B 2) := by
  rw [newton_read_layer_two, newtonReadBilinear]
  intro v hv
  let e := readingEmbedding d
  let J := Finset.univ.map e
  let F := Function.extend e (fun a => newtonReadCoefficient g x 2 a •
    broadProductDirection (u (a 0)) (u (a 1)) v) 0
  let Q := Function.extend e (fun a => (newtonReadCoefficient g x 2 a : ℂ) •
    (B (a 0) * B (a 1))) 0
  have hTerm (i : ℕ) (hi : i ∈ J) : BroadHessian c v.1 (F i) (Q i) := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    simpa only [F, Q, e.injective.extend_apply] using
      (((h (a 0)).productAt (h (a 1))).smul (newtonReadCoefficient g x 2 a)) v hv
  simpa only [J, F, Q, Finset.sum_map, e.injective.extend_apply, highReadVariation] using
    BroadHessian.sum v.2 J hTerm

/-- Along the continuous reading path, every weighted amplitude norm is
continuous and the imaginary differential pairing is symmetric. -/
theorem high_read_variation_differential {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → Fin d → ℝ} {u : ℝ → Fin d → Amp}
    (hg : ContDiff ℝ ∞ g) (hx : ContinuousOn x I)
    (hu : ∀ i, BroadSmoothCurve I (fun s => u s i)) :
    BroadDifferential I (fun s => highReadVariation g (x s) (u s)) := by
  let e := readingEmbedding d
  let J := Finset.univ.map e
  let term (a : Fin 2 → Fin d) (s : ℝ) (v : ValidAmp) :=
    newtonReadCoefficient g (x s) 2 a • broadProductDirection (u s (a 0)) (u s (a 1)) v
  let F := Function.extend e term 0
  have hTerm (i : ℕ) (hi : i ∈ J) : BroadDifferential I (F i) := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    have hEval : Continuous (fun y => iteratedFDeriv ℝ 2 g y (fun j => Pi.single (a j) 1)) :=
      (continuous_eval_const _).comp (hg.continuous_iteratedFDeriv (by simp))
    have hCoeff : ContinuousOn (fun s => newtonReadCoefficient g (x s) 2 a) I :=
      (hEval.comp_continuousOn hx).div_const _
    simpa only [F, e.injective.extend_apply, term] using ((hu (a 0)).product (hu (a 1))).smul hCoeff
  change BroadDifferential I (fun s v => highReadVariation g (x s) (u s) v)
  simpa only [J, F, Finset.sum_map, e.injective.extend_apply, term, highReadVariation] using
    BroadDifferential.sum J hTerm

end QG.Scalar.Fields
