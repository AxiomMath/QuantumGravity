import QG.Scalar.Fields.Reconstruction.WaveSmoothSolve

/-! Every differentiated path of one uncut symmetric wave, in the
strong spatial L² topology and in the closed distributional graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology SchwartzMap LineDeriv

namespace QG.Scalar.Fields

open ScalarModel

namespace WaveSmoothSystem

variable {ι : Type*} [Fintype ι]

theorem cutDerivativeWord_append (n : ℕ) (u : ι → WaveFourierL2)
    (w z : List Axis) :
    cutDerivativeWord n u (w ++ z) = cutDerivativeWord n (cutDerivativeWord n u w) z := by
  induction w generalizing u with
  | nil => rfl
  | cons j w ih => exact ih (waveProjectDerivative n j u)

theorem cutDerivativeWord_inRange (n : ℕ) (u : ι → WaveFourierL2)
    (hu : waveProject n u = u) (w : List Axis) :
    waveProject n (cutDerivativeWord n u w) = cutDerivativeWord n u w := by
  induction w generalizing u with
  | nil => exact hu
  | cons j w ih => exact ih _ (waveProject_projectDerivative n j u)

/-- All spatial derivative words of one uncut solution. Limits for every
word are taken along the original sequence of cutoffs on the same slab. -/
theorem CutEvolution.spatialDerivativeFamily {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U) :
    ∃ V : List Axis → ℝ → ι → WaveFourierL2,
      (∀ w, TendstoUniformlyOn (fun n t => cutDerivativeWord n (U n t) w) (V w) atTop (Icc a b)) ∧
      (∀ w, ContinuousOn (V w) (Icc a b)) ∧
      ∀ t ∈ Icc a b, ∀ w j i,
        (V (w ++ [j]) t i : 𝓢'(Space3, ℂ)) = ∂_{axis j} (V w t i : 𝓢'(Space3, ℂ)) := by
  choose V hV hc using h.allDerivativeLimits
  refine ⟨V,hV,hc,fun t ht w j i => ?_⟩
  apply waveCut_distribution_limit j (fun n => cutDerivativeWord n (U n t) w i)
  · exact fun n => congrFun (cutDerivativeWord_inRange n (U n t) (h.2 n t ht).1 w) i
  · exact ((continuous_apply i).tendsto _).comp ((hV w).tendsto_at ht)
  · have he (n : ℕ) : cutDerivativeWord n (U n t) (w ++ [j]) i =
        spatialWaveCutDerivative n j (cutDerivativeWord n (U n t) w i) := by
      rw [cutDerivativeWord_append]
      rfl
    have h' : Tendsto (fun n => cutDerivativeWord n (U n t) (w ++ [j]) i) atTop
        (𝓝 (V (w ++ [j]) t i)) :=
      ((continuous_apply i).tendsto _).comp ((hV (w ++ [j])).tendsto_at ht)
    exact h'.congr he

end WaveSmoothSystem

end QG.Scalar.Fields
