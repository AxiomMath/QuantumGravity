import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeUncut

/-! Factoring the cosine product out of the exact spin-summed contact. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private wickVertexCubeUnitCoordinates_mem
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeCoefficient
open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine
open private wickShell_modeFactor_pos
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeNormalization
open private wickVertexCubeFamily_modeSup wickVertexCubeFamily_modeMeasurable
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeUncut

private def wickVertexCubeKernelSpin {m : ℕ} (c : Spins 1)
    (p : RegularWickShellCoordinates m) : Fin 3 → Component :=
  ![(regularPairChart p.2).2 0, (regularPairChart p.2).2 1, c 0]

private def wickVertexCubeKernelWave {m : ℕ} (u : Sector (2+m)) (v : Sector (1+m)) (c : Spins 1)
    (p : RegularWickShellCoordinates m) : ℂ :=
  conj (raw u (regularPairChart p.2) p.1) * raw v ((fun _ => p.2.1), c) p.1

/-- The framed contact weight with the three cube indicators, the full
right spin sum and the original Fock wave factors. -/
def wickVertexCubeKernelWeight {N m : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (u : Sector (2+m)) (v : Sector (1+m))
    (p : RegularWickShellCoordinates m) : ℂ :=
  ∑ c : Spins 1, wickVertexCubeContactWeight (fun j => C.patch (i j))
    (fun j => (2 : ℝ) ^ r j) (fun _ => 1 / (N : ℝ)) (fun j => (i j).val) b
    (wickVertexCubeKernelSpin c) (wickVertexCubeKernelWave u v c) p

/-- The exact spin-summed separable contact factors as the normalized cube
mode times the common framed wave weight. -/
theorem wickVertexCubeKernel_factor {N m : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (u : Sector (2+m)) (v : Sector (1+m))
    (n : Fin 9 → ℕ) (p : RegularWickShellCoordinates m) :
    let l := wickVertexCubeCoefficientLabels r i b n
    let w := fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))
    let x := wickVertexCubeUnitCoordinates w (fun j => (i j).val) (wickVertexContactMomenta p)
    relativeEntry_wickShellKernel (C.mode (l 0)) (C.mode (l 1)) (C.mode (l 2)) u v p =
      relativeEntry_wickShell_normalizedMode (wickVertexCubeWidths w) n x *
        wickVertexCubeKernelWeight C r i b u v p := by
  intro l w x
  let q := wickVertexContactMomenta p
  let E (j : Fin 3) (c : Spins 1) := C.mode (l j) (wickVertexMomenta q j) (wickVertexCubeKernelSpin c p j)
  let W (c : Spins 1) := wickVertexCubeContactWeight (fun j => C.patch (i j))
    (fun j => (2 : ℝ) ^ r j) (fun _ => 1 / (N : ℝ)) (fun j => (i j).val) b
    (wickVertexCubeKernelSpin c) (wickVertexCubeKernelWave u v c) p
  have hTerm (c : Spins 1) :
      (∏ j, E j c) * wickVertexCubeKernelWave u v c p =
        relativeEntry_wickShell_normalizedMode (wickVertexCubeWidths w) n x * W c := by
    by_cases hq : ∀ j, wickVertexMomenta q j ∈ wickVertexHalfOpenCube (w j) (i j).val
    · have hP := wickVertexCubeMode_product (fun j => C.patch (i j))
        (fun j => (2 : ℝ) ^ r j) (fun _ => 1 / (N : ℝ)) (fun j => (i j).val) b
        (wickVertexCubeKernelSpin c p) q n hq
      change (∏ j, E j c) = _ at hP
      rw [hP]
      have hW : W c = (∏ j, wickVertexCubePatchFibre (C.patch (i j)) (b j)
          (((2 : ℝ) ^ r j)⁻¹ • wickVertexMomenta q j) (wickVertexCubeKernelSpin c p j)) *
          wickVertexCubeKernelWave u v c p := ite_eq_left hq
      rw [hW, mul_assoc]
    · have hW : W c = 0 := ite_eq_right hq
      obtain ⟨j, hj⟩ := not_forall.mp hq
      have hZero : (∏ j, E j c) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        have hCell : wickVertexMomenta q j ∉
            wickVertexHalfOpenCube (((2 : ℝ) ^ r j) * (1 / (N : ℝ))) (i j).val := hj
        simp only [E, l, WickVertexCubeFamily.mode, wickVertexCubeCoefficientLabels, wickVertexCubeMode,
          indicator_of_notMem hCell, Pi.zero_apply]
      simp [hW, hZero]
  calc
    _ = ∑ c : Spins 1, (∏ j, E j c) * wickVertexCubeKernelWave u v c p := by
      simp only [relativeEntry_wickShellKernel, regularPairProbe, relativeEntry_wickSingleProfile,
        map_mul, starRingEnd_self_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      have hReal : conj (C.mode (l 2) p.2.1 (c 0)) = C.mode (l 2) p.2.1 (c 0) :=
        wickVertexCubeMode_conj _ _ _ _ _ _ _ _
      simp [hReal, E, q, wickVertexCubeKernelSpin, wickVertexCubeKernelWave, wickVertexContactMomenta,
        wickVertexMomenta, Fin.prod_univ_three]
      ring
    _ = _ := by simp only [hTerm, wickVertexCubeKernelWeight, W, Finset.mul_sum]

/-- The exact common weight is integrable. The zero cosine coefficient
supplies a nonzero constant normalization and an already integrable
Cartesian contact with the same spin sum. -/
theorem wickVertexCubeKernelWeight_integrable {N : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) {H : Hilbert} (S : Sectors H) (m : ℕ) (u v : H.E) :
    Integrable (wickVertexCubeKernelWeight C r i b (S.wave (2+m) u) (S.wave (1+m) v))
      (relativeEntry_wickShellMeasure m) := by
  let l := wickVertexCubeCoefficientLabels r i b (fun _ => 0)
  let w := wickVertexCubeWidths fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))
  let D := (relativeEntry_wickShell_modeFactor w (fun _ => 0) : ℂ)
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw (a : Fin 9) : 0 < w a := by unfold w wickVertexCubeWidths; positivity
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.mpr (wickShell_modeFactor_pos w hw _).ne'
  obtain ⟨Mf, hMf, hf⟩ := wickVertexCubeFamily_modeSup C (l 0)
  obtain ⟨Mg, hMg, hg⟩ := wickVertexCubeFamily_modeSup C (l 2)
  have hBound (j : Fin 3) (k a) (hj : j = 0 ∨ j = 2) : ‖C.mode (l j) k a‖ ≤ max Mf Mg := by
    rcases hj with rfl | rfl
    · exact (hf k a).trans (le_max_left _ _)
    · exact (hg k a).trans (le_max_right _ _)
  have hI := relativeEntry_wickShellKernel_integrable S m (C.amplitude (l 0)) (C.amplitude (l 1))
    (C.amplitude (l 2)) (wickVertexCubeFamily_modeMeasurable C (l 0))
    (wickVertexCubeFamily_modeMeasurable C (l 1))
    (fun k a => hBound 0 k a (Or.inl rfl)) (fun k a => hBound 2 k a (Or.inr rfl)) u v
  apply (hI.const_mul D⁻¹).congr
  apply ae_of_all
  intro p
  let W := wickVertexCubeKernelWeight C r i b (S.wave (2+m) u) (S.wave (1+m) v)
  have h := wickVertexCubeKernel_factor C r i b (S.wave (2+m) u) (S.wave (1+m) v) (fun _ => 0) p
  change D⁻¹ * relativeEntry_wickShellKernel (C.mode (l 0)) (C.mode (l 1)) (C.mode (l 2))
    (S.wave (2+m) u) (S.wave (1+m) v) p = W p
  rw [h]
  simp only [relativeEntry_wickShell_normalizedMode]
  have hCos (x : Fin 9 → ℝ) : (∏ j : Fin 9, wickShellCosine 0 (x j)) = 1 := by
    simp [wickShellCosine]
  rw [hCos, mul_one]
  change D⁻¹ * (D * W p) = W p
  rw [inv_mul_cancel_left₀ hD]

end QG.Scalar.Fields
