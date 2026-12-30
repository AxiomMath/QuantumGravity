import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauTransfer

/-! Additive spectral phases of the complete symbol-weighted contact. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

open private wickVertexCubeKernelSpin wickVertexCubeKernelWave
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private wickVertexCubeContactChart_measurable
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeContact
open private wickVertexCubeUnitCoordinates_mem
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeCoefficient
open private wickShell_modeFactor_pos
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeNormalization
open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

/-- The signed-upward symbol on the original spin and spectator measure. -/
def wickVertexCubeSymbolKernel {N m : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (G : (Fin 9 → ℝ) → ℂ) (u : Sector (2+m)) (v : Sector (1+m))
    (p : RegularWickShellCoordinates m) : ℂ :=
  let w := fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))
  G (wickVertexCubeUnitCoordinates w (fun j => (i j).val) (wickVertexContactMomenta p)) *
    wickVertexCubeKernelWeight C r i b u v p

private theorem wickVertexCubeKernelWeight_support {N m : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (u : Sector (2+m)) (v : Sector (1+m))
    (p : RegularWickShellCoordinates m) (hp : wickVertexCubeKernelWeight C r i b u v p ≠ 0) :
    ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈
      wickVertexHalfOpenCube ((2 : ℝ) ^ r j * (1 / (N : ℝ))) (i j).val := by
  by_contra h
  apply hp
  unfold wickVertexCubeKernelWeight
  apply Finset.sum_eq_zero
  intro c _
  exact ite_eq_right h

theorem wickVertexCubeSymbolKernel_integrable {N : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (G : (Fin 9 → ℝ) → ℂ) (hG : Continuous G)
    {H : Hilbert} (S : Sectors H) (m : ℕ) (u v : H.E) :
    Integrable (wickVertexCubeSymbolKernel C r i b G (S.wave (2+m) u) (S.wave (1+m) v))
      (relativeEntry_wickShellMeasure m) := by
  let w := fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))
  let x (p : RegularWickShellCoordinates m) :=
    wickVertexCubeUnitCoordinates w (fun j => (i j).val) (wickVertexContactMomenta p)
  let W := wickVertexCubeKernelWeight C r i b (S.wave (2+m) u) (S.wave (1+m) v)
  have hW := wickVertexCubeKernelWeight_integrable C r i b S m u v
  have hχ : Measurable x := wickVertexCubeContactChart_measurable w _ m
  let X : Set (Fin 9 → ℝ) := univ.pi fun _ => Icc 0 1
  have hX : IsCompact X := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := hX.exists_bound_of_continuousOn hG.continuousOn
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw (j : Fin 3) : 0 < w j := by unfold w; positivity
  refine (hW.norm.const_mul M).mono'
    ((hG.measurable.comp hχ).aestronglyMeasurable.mul hW.aestronglyMeasurable) ?_
  apply ae_of_all
  intro p
  change ‖G (x p) * W p‖ ≤ M * ‖W p‖
  by_cases hp : W p = 0
  · simp [hp]
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply hM
    intro j _
    exact wickVertexCubeUnitCoordinates_mem hw _ _
      (wickVertexCubeKernelWeight_support C r i b (S.wave (2+m) u) (S.wave (1+m) v) p hp) j

/-- The common frame and spectator weight has the exact additive
momentum-plane phase. The zero cosine mode supplies this identity. -/
theorem wickVertexCubeKernelWeight_phase {N : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) {H : Hilbert} (S : Sectors H)
    {A : Spectrum H} {a : Space3 → ℝ} (t : ℝ) (m : ℕ) (u v : H.E)
    (hAct : ∀ n v, ∀ᵐ q ∂volume, S.wave n (A.bounded (wave (-t)) v) q =
      wave (-t) (∑ i, a (q i)) • S.wave n v q) :
    let U := A.bounded (wave (-t)) u
    let V := A.bounded (wave (-t)) v
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      wickVertexCubeKernelWeight C r i b (S.wave (2+m) U) (S.wave (1+m) V) p =
        wickVertexCubeKernelWeight C r i b (S.wave (2+m) u) (S.wave (1+m) v) p *
          wave t (relativeEntry_wickShellTransfer a p.2) := by
  intro U V
  let l := wickVertexCubeCoefficientLabels r i b (fun _ => 0)
  let w := wickVertexCubeWidths fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))
  let D := (relativeEntry_wickShell_modeFactor w (fun _ => 0) : ℂ)
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw (j : Fin 9) : 0 < w j := by unfold w wickVertexCubeWidths; positivity
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.mpr (wickShell_modeFactor_pos w hw _).ne'
  have hCos (x : Fin 9 → ℝ) : (∏ j : Fin 9, wickShellCosine 0 (x j)) = 1 := by
    simp [wickShellCosine]
  have hz (f : Sector (2+m)) (g : Sector (1+m)) (p : RegularWickShellCoordinates m) :
      relativeEntry_wickShellKernel (C.mode (l 0)) (C.mode (l 1)) (C.mode (l 2)) f g p =
        D * wickVertexCubeKernelWeight C r i b f g p := by
    simpa only [relativeEntry_wickShell_normalizedMode, hCos, mul_one] using
      wickVertexCubeKernel_factor C r i b f g (fun _ => 0) p
  filter_upwards [relativeEntry_wickShellKernel_phase S t m
    (C.mode (l 0)) (C.mode (l 1)) (C.mode (l 2)) u v hAct] with p hp
  apply mul_left_cancel₀ hD
  rw [← hz, ← mul_assoc, ← hz]
  exact hp

/-- A block realizing the symbol-weighted plane kernel is fixed by a
Fourier plateau on its actual nonzero support. -/
theorem wickVertexCubeSymbolAverage_fixed {N : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (G : (Fin 9 → ℝ) → ℂ) (hG : Continuous G)
    {H : Hilbert} (S : Sectors H) (m : ℕ) (B : Op H)
    (hB : ∀ u v, ⟪u, B v⟫_ℂ = ∫ p, wickVertexCubeSymbolKernel C r i b G
      (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m)
    (A : Spectrum H) {a : Space3 → ℝ} (ha : Measurable a)
    (hAct : ∀ t n v, ∀ᵐ q ∂volume, S.wave n (A.bounded (wave t) v) q =
      wave t (∑ i, a (q i)) • S.wave n v q)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (w : ℝ)
    (hFlat : ∀ u v, ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      wickVertexCubeSymbolKernel C r i b G (S.wave (2+m) u) (S.wave (1+m) v) p ≠ 0 →
        (∫ t, ψ t * wave (t/w) (relativeEntry_wickShellTransfer a p.2)) = 1) :
    relativeEntry_countAverage A w B hψ = B := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [hB u v]
  refine relativeEntry_wickOccupation_averagePlateau A w B u v hψ
    (wickVertexCubeSymbolKernel_integrable C r i b G hG S m u v)
    (δ := fun p : RegularWickShellCoordinates m => relativeEntry_wickShellTransfer a p.2)
    ((relativeEntry_wickShellTransfer_measurable ha).comp measurable_snd) ?_ (hFlat u v)
  intro t
  rw [← ContinuousLinearMap.adjoint_inner_left, boundedAdj A (waveBB (t/w)), ← waveNeg,
    ← neg_div, hB]
  apply integral_congr_ae
  filter_upwards [wickVertexCubeKernelWeight_phase C r i b S (t/w) m u v
    (hAct (-(t/w)))] with p hp
  rw [← neg_div] at hp
  simp only [wickVertexCubeSymbolKernel, hp, mul_assoc]

end QG.Scalar.Fields
