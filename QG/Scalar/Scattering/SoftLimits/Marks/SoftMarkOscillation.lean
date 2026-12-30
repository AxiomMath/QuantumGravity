import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkEntry
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPhase
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDual

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel

private theorem softMarkOscillation_phase_diff (cross : Bool) (r s : ℝ)
    (q : Shell 2) (p p' : Space3) :
    softMarkAngle cross r s q p - softMarkAngle cross r s q p' =
      softMarkPhase cross r s q p - softMarkPhase cross r s q p' := by
  cases cross <;> simp [softMarkAngle, softMarkPhase] <;> ring

/-- The two marked phases give decay against any sequence of tests in the
unit L² ball when the amplitude squares move under one integrable bound. -/
theorem softMark_oscillation (cross : Bool) (r s : ℕ → ℝ)
    (hr : Tendsto (fun j => |r j|) atTop atTop)
    (f : ℕ → Shell 2 → Space3 → ℂ) (hf : FastTreeMoving (fun j => softMarkSquare (f j)))
    {M : Shell 4 → ℝ} (hM : Integrable M)
    (hbound : ∀ j, ∀ᵐ k ∂volume, ‖softMarkSquare (f j) k‖ ≤ M k)
    (g : ℕ → Shell 2 → ℂ) (hg : ∀ j, MemLp (g j) 2 volume)
    (hb : ∀ j, (∫ q, ‖g j q‖ ^ 2) ≤ 1) :
    Tendsto (fun j => ∫ q, conj (g j q) * ∫ p, cis (softMarkAngle cross (r j) (s j) q p) * f j q p)
      atTop (𝓝 0) := by
  let F (j : ℕ) (q : Shell 2) (p : Space3) :=
    cis (softMarkAngle cross (r j) (s j) q p) * f j q p
  let P (j : ℕ) (k : Shell 4) :=
    softMarkPhase cross (r j) (s j) ![k 0, k 1] (k 2) -
      softMarkPhase cross (r j) (s j) ![k 0, k 1] (k 3)
  have hMeas (j : ℕ) : Measurable (fun k => cis (P j k)) := by
    apply Continuous.measurable
    cases cross <;> simp [P, softMarkPhase, cis] <;> fun_prop
  have hCis (x y : ℝ) : cis x * conj (cis y) = cis (x - y) := by
    rw [cis, cis, cis, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [map_mul, sub_eq_add_neg, mul_add]
  have hSquare (j : ℕ) (k : Shell 4) :
      softMarkSquare (F j) k = cis (P j k) * softMarkSquare (f j) k := by
    let q : Shell 2 := ![k 0, k 1]
    let x := softMarkAngle cross (r j) (s j) q (k 2)
    let y := softMarkAngle cross (r j) (s j) q (k 3)
    change (cis x * f j q (k 2)) * conj (cis y * f j q (k 3)) =
      cis (P j k) * (f j q (k 2) * conj (f j q (k 3)))
    rw [map_mul]
    calc
      _ = (cis x * conj (cis y)) * (f j q (k 2) * conj (f j q (k 3))) := by ac_rfl
      _ = _ := by
        rw [hCis, softMarkOscillation_phase_diff]
  have hInt (j : ℕ) : Integrable (softMarkSquare (F j)) volume := by
    rw [show softMarkSquare (F j) = (fun k => cis (P j k) * softMarkSquare (f j) k) from
      funext (hSquare j)]
    refine hM.mono' ((hMeas j).aemeasurable.mul (hf.measurable j)).aestronglyMeasurable ?_
    simpa only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul] using hbound j
  have hLim : Tendsto (fun j => ∫ k, softMarkSquare (F j) k) atTop (𝓝 0) := by
    simp_rw [hSquare]
    exact softMark_phase cross r s hr _ hf hM hbound
  exact softMark_dual F hInt hLim g hg hb

end QG.Scalar.Scattering
