import QG.Scalar.Measurements.Stations.Readout.StationFieldStock
import QG.Scalar.Measurements.Stations.Pulses.StationMomentTrace
import QG.Scalar.Measurements.Stations.Pulses.StationMomentFrame

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationFlags MeasureTheory
open scoped Classical BigOperators Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Stock-axis inclusions keep their occupation weight, have zero mixed covariance
on disjoint modes, and give the vacuum covariance on the unoccupied field axes. -/
theorem stationRowInitial {α β : Type} [Fintype α] [Fintype β]
    (a : ℕ) (q : α → Option Bit) (e : β → α) (he : Function.Injective e) :
    let W := stationMomentWeight a q
    let P := stationStockAxes e
    Wᵀ = W ∧
    (∀ d : ℝ, (∀ j, (if (q (e j)).isSome then 2*(a:ℝ)+1 else 1) = d) →
      Pᵀ * W * P = d • (1 : Matrix (AxisIndex β) (AxisIndex β) ℝ)) ∧
    (∀ {κ : Type} (b : κ → α), (∀ i j, e i ≠ b j) → Pᵀ * W * stationStockAxes b = 0) ∧
    ∀ (f : AxisIndex β → Amp),
      Shift (fun i => f (i,false)) (fun i => f (i,true)) →
      (∀ i, f (i,true) = Complex.I • f (i,false)) →
      (∀ j, q (e j) = none) →
      Pᵀ * W * P = stationCovMatrix (fun u v => 2 * (pairAmp u v).re) f f := by
  intro W P
  have hSym : Wᵀ = W := by simp only [W, stationMomentWeight, Matrix.diagonal_transpose]
  have hEntry {κ : Type} (b : κ → α) (i : AxisIndex β) (j : AxisIndex κ) :
      (Pᵀ * W * stationStockAxes b) i j =
        if ((e i.1,i.2) : AxisIndex α) = (b j.1,j.2) then
          (if (q (e i.1)).isSome then 2*(a:ℝ)+1 else 1)
        else 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    change (∑ k : AxisIndex α, (if k = (e i.1,i.2) then (1:ℝ) else 0) *
      (W * stationStockAxes b) k j) = _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [W, stationMomentWeight, Matrix.diagonal_mul, stationStockAxes, Matrix.of_apply,
      mul_ite, mul_one, mul_zero]
  let E (i : AxisIndex β) : AxisIndex α := (e i.1,i.2)
  have hE : Function.Injective E := by
    intro i j h
    exact Prod.ext (he (congrArg Prod.fst h)) (congrArg (fun p : AxisIndex α => p.2) h)
  have hConstant (d : ℝ) (hd : ∀ j, (if (q (e j)).isSome then 2*(a:ℝ)+1 else 1) = d) :
      Pᵀ * W * P = d • (1 : Matrix (AxisIndex β) (AxisIndex β) ℝ) := by
    ext i j
    change (Pᵀ * W * stationStockAxes e) i j = _
    rw [hEntry, hd]
    change (if E i = E j then d else 0) = _
    simp [hE.eq_iff, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite]
  refine ⟨hSym, hConstant, ?_, ?_⟩
  · intro κ b hDisjoint
    ext i j
    have hne : ((e i.1,i.2) : AxisIndex α) ≠ (b j.1,j.2) :=
      fun h => hDisjoint i.1 j.1 (congrArg Prod.fst h)
    simp only [hEntry, ite_eq_right hne, Matrix.zero_apply]
  · intro f hf hI hNone
    have hVacuum := hConstant 1 (fun j => by simp [hNone j])
    have hPair (i j : β) : pairAmp (f (i,false)) (f (j,false)) = if i = j then (1/2:ℂ) else 0 := by
      have hIm := (hf.2 i j).1
      change (pairAmp (f (i,false)) (f (j,false))).im = 0 at hIm
      have hRe := (hf.2 i j).2.2
      change 2 * (pairAmp (f (i,false)) (f (j,true))).im = (if i = j then 1 else 0) at hRe
      rw [hI j, pair_smul_right] at hRe
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hRe
      apply Complex.ext
      · by_cases hij : i = j <;> simp [hij] at hRe ⊢ <;> linarith
      · have h : (if i = j then (1/2:ℂ) else 0).im = 0 := by
          split <;> norm_num
        exact hIm.trans h.symm
    have hGram : stationCovMatrix (fun u v => 2 * (pairAmp u v).re) f f =
        (1 : Matrix (AxisIndex β) (AxisIndex β) ℝ) := by
      ext ⟨i,s⟩ ⟨j,t⟩
      cases s <;> cases t <;> by_cases hij : i = j <;>
        norm_num [stationCovMatrix, hI, pair_smul_left, pair_smul_right, hPair, hij,
          Complex.mul_re, Matrix.one_apply]
    rw [hGram]
    simpa only [one_smul] using hVacuum

end QG.Scalar.Measurements.Stations
