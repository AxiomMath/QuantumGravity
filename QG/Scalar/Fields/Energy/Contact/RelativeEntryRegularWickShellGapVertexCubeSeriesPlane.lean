import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel

/-! The normalized coefficient series on the full physical spin-summed contact plane. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private wickVertexCubeKernelSpin wickVertexCubeKernelWave
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private wickVertexCubeUnitCoordinates_mem
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeCoefficient
open private wickVertexCubeContactChart_measurable
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeContact
open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

/-- The normalized coefficient weights precisely the three modes of each
physical summand. The limit evaluates the original cube symbol on the
contact plane in the full spin and spectator measure. -/
theorem wickVertexCubeKernel_hasSum {N : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) {H : Hilbert} (S : Sectors H) (m : ℕ) (u v : H.E)
    (G : (Fin 9 → ℝ) → ℂ) (hG : Continuous G) {A : ℝ}
    (hCoeff : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))) G n‖ ≤
        A * ∏ j, relativeEntry_wickShellCosineWeight (n j)) :
    let l := wickVertexCubeCoefficientLabels r i b
    let e (n : Fin 9 → ℕ) (j : Fin 3) := C.mode (l n j)
    let w := fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))
    let x (p : RegularWickShellCoordinates m) :=
      wickVertexCubeUnitCoordinates w (fun j => (i j).val) (wickVertexContactMomenta p)
    HasSum (fun n => ∫ p, relativeEntry_wickShell_normalizedCoeff (wickVertexCubeWidths w) G n *
      relativeEntry_wickShellKernel (e n 0) (e n 1) (e n 2) (S.wave (2+m) u) (S.wave (1+m) v) p
      ∂relativeEntry_wickShellMeasure m)
      (∫ p, G (x p) * wickVertexCubeKernelWeight C r i b (S.wave (2+m) u) (S.wave (1+m) v) p
        ∂relativeEntry_wickShellMeasure m) := by
  intro l e w x
  let W := wickVertexCubeKernelWeight C r i b (S.wave (2+m) u) (S.wave (1+m) v)
  let ω := wickVertexCubeWidths w
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw (j : Fin 3) : 0 < w j := by unfold w; positivity
  have hω (j : Fin 9) : 0 < ω j := hw _
  have hW := wickVertexCubeKernelWeight_integrable C r i b S m u v
  have hχ : Measurable x := wickVertexCubeContactChart_measurable w (fun j => (i j).val) m
  have hPatch : ∀ᵐ p ∂relativeEntry_wickShellMeasure m, W p ≠ 0 → ∀ j, x p j ∈ Icc (0 : ℝ) 1 := by
    apply ae_of_all
    intro p hp
    have hCell : ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈
        wickVertexHalfOpenCube (w j) (i j).val := by
      by_contra hn
      apply hp
      have hz (c : Spins 1) :
          wickVertexCubeContactWeight (fun j => C.patch (i j)) (fun j => (2 : ℝ) ^ r j)
            (fun _ => 1 / (N : ℝ)) (fun j => (i j).val) b
            (wickVertexCubeKernelSpin c) (wickVertexCubeKernelWave (S.wave (2+m) u) (S.wave (1+m) v) c)
            p = 0 := ite_eq_right hn
      simp only [W, wickVertexCubeKernelWeight, hz, Finset.sum_const_zero]
    exact wickVertexCubeUnitCoordinates_mem hw _ _ hCell
  let D := ∏ j, Real.sqrt 2 / Real.sqrt (ω j)
  have hRaw (n : Fin 9 → ℕ) : ‖relativeEntry_wickShellCubeCoeff G n‖ ≤
      (A * D) * ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
    have hTerm := relativeEntry_wickShell_normalizedTerm ω hω G n (fun _ => 0)
    have hzero : (∏ j, wickShellCosine (n j) (0 : ℝ)) = 1 := by simp [wickShellCosine]
    rw [hzero, mul_one] at hTerm
    rw [← hTerm, norm_mul]
    refine (mul_le_mul (hCoeff n) (relativeEntry_wickShell_normalizedMode_sup ω hω n (fun _ => 0))
      (norm_nonneg _) ((norm_nonneg _).trans (hCoeff n))).trans_eq ?_
    change A * _ * D = _
    ring
  apply (relativeEntry_wickShellSeries_cubePlane G hG hRaw x hχ W hW hPatch).congr_fun
  intro n
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have h := wickVertexCubeKernel_factor C r i b (S.wave (2+m) u) (S.wave (1+m) v) n p
  change relativeEntry_wickShellKernel (e n 0) (e n 1) (e n 2) _ _ p =
    relativeEntry_wickShell_normalizedMode ω n (x p) * W p at h
  change relativeEntry_wickShell_normalizedCoeff ω G n *
    relativeEntry_wickShellKernel (e n 0) (e n 1) (e n 2) _ _ p =
      relativeEntry_wickShellCubeCoeff G n * ((∏ j, wickShellCosine (n j) (x p j)) * W p)
  rw [h, ← mul_assoc, relativeEntry_wickShell_normalizedTerm ω hω, mul_assoc]

end QG.Scalar.Fields
