import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellAssembly

/-! The finite shell's uncut matrix element uses the unique physical cube triple. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private wickVertexCubeKernelWeight_support
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauKernel
open private wickVertexPlateauPhysicalSymbol_continuous
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauPhysical

/-- A selected cube triple contributes its full local frame and Cartesian
component contractions on the physical plane. -/
def wickVertexShellBlockKernel {N m : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ)
    {I : Finset (WickVertexShellCell N)} (t : WickVertexShellIndex I)
    (u : Sector (2+m)) (v : Sector (1+m)) (p : RegularWickShellCoordinates m) : ℂ :=
  let d (j : Fin 3) := (t.1 j).val.1
  let i (j : Fin 3) := (t.1 j).val.2
  let b := t.2.1
  let a := t.2.2
  let G := wickVertexPlateauPhysicalSymbol c (a 0) (a 1) (a 2) R ρ ℓ s d i
    (wickVertexShellFrameMultiplier C i b a)
  wickVertexCubeSymbolKernel C d i b G u v p

/-- On the original contact coordinates, the sum over frames and Cartesian
components is evaluated at the unique owning physical cell triple. -/
def wickVertexShellFramedKernel {N m : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ)
    (I : Finset (WickVertexShellCell N))
    (u : Sector (2+m)) (v : Sector (1+m)) (p : RegularWickShellCoordinates m) : ℂ :=
  if ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexPhysicalShell s ℓ then
    if h : ∃ z : Fin 3 → I, ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ (z j).val.region then
      ∑ b : Fin 3 → Option Bool, ∑ a : Fin 3 → Component,
        wickVertexShellBlockKernel C c R ρ ℓ s (h.choose,b,a) u v p
    else 0
  else 0

private theorem wickVertexShellBlockKernel_support {N m : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) {I : Finset (WickVertexShellCell N)}
    (t : WickVertexShellIndex I) (u : Sector (2+m)) (v : Sector (1+m))
    (p : RegularWickShellCoordinates m) (hp : wickVertexShellBlockKernel C c R ρ ℓ s t u v p ≠ 0) :
    (∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexPhysicalShell s ℓ) ∧
      ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ (t.1 j).val.region := by
  unfold wickVertexShellBlockKernel wickVertexCubeSymbolKernel at hp
  obtain ⟨hG, hW⟩ := mul_ne_zero_iff.mp hp
  exact ⟨wickVertexPlateauPhysicalSymbol_annulus C.positive c _ _ _ R ρ hρ₀ hρ₁ hℓ hs
    _ _ _ (wickVertexContactMomenta p) hG, wickVertexCubeKernelWeight_support C _ _ _ u v p hW⟩

/-- Finite cube matrix elements collapse to one physical owning triple
almost everywhere. The right spin sum and spectator measure are unchanged. -/
theorem wickVertexShellFramedKernel_ae_sum {N m : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (I : Finset (WickVertexShellCell N))
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region) (u : Sector (2+m)) (v : Sector (1+m)) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      (∑ t : WickVertexShellIndex I, wickVertexShellBlockKernel C c R ρ ℓ s t u v p) =
        wickVertexShellFramedKernel C c R ρ ℓ s I u v p := by
  filter_upwards [wickVertexShellContactCover I hCover m] with p hUnique
  let K := fun t : WickVertexShellIndex I => wickVertexShellBlockKernel C c R ρ ℓ s t u v p
  have hSupp (t : WickVertexShellIndex I) := wickVertexShellBlockKernel_support C c R ρ hρ₀ hρ₁ hℓ hs t u v p
  by_cases hsupp : ∀ j,
      wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexPhysicalShell s ℓ
  · have hOwn := (hUnique hsupp).exists
    unfold wickVertexShellFramedKernel
    rw [ite_eq_left hsupp, dite_eq_left hOwn]
    change (∑ t, K t) = ∑ b : Fin 3 → Option Bool, ∑ a : Fin 3 → Component, K (hOwn.choose,b,a)
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ ba : (Fin 3 → Option Bool) × (Fin 3 → Component), K (hOwn.choose,ba) := by
        refine Finset.sum_eq_single hOwn.choose (fun z _ hz => ?_) (fun hz => (hz (Finset.mem_univ _)).elim)
        apply Finset.sum_eq_zero
        intro ba _
        by_contra hNonzero
        obtain ⟨w, _, hW⟩ := hUnique hsupp
        exact hz ((hW z (hSupp (z,ba) hNonzero).2).trans (hW _ hOwn.choose_spec).symm)
      _ = _ := Fintype.sum_prod_type _
  · unfold wickVertexShellFramedKernel
    rw [ite_eq_right hsupp]
    apply Finset.sum_eq_zero
    intro t _
    by_contra ht
    exact hsupp (hSupp t ht).1

/-- The uncut shell's matrix element uses one integral on the actual
contact measure. The square-root factor is the physical shell dilation. -/
theorem wickVertexShellFramedKernel_matrix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 1 ≤ ℓ) (hs : 0 < s) (I : Finset (WickVertexShellCell N))
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region) {H : Hilbert} (S : Sectors H) (m : ℕ)
    (U : WickVertexShellIndex I → Op H)
    (hU : ∀ t u v, ⟪u, U t v⟫_ℂ = ∫ p, wickVertexShellBlockKernel C c R ρ ℓ s t
      (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m)
    (u v : H.E) :
    let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
      (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
    let T (t : WickVertexShellIndex I) := ((s⁻¹ : ℝ) : ℂ) • U t + (((s⁻¹ : ℝ) : ℂ) • U t).adjoint
    ⟪u, (((s * Real.sqrt s : ℝ) : ℂ) • (∑ t, T t)) v⟫_ℂ =
      (Real.sqrt s : ℂ) * (K u v + conj (K v u)) := by
  intro K T
  let W (x y : H.E) := fun p => wickVertexShellFramedKernel C c R ρ ℓ s I
    (S.wave (2+m) x) (S.wave (1+m) y) p
  have hInt (t : WickVertexShellIndex I) (x y : H.E) : Integrable
      (wickVertexShellBlockKernel C c R ρ ℓ s t (S.wave (2+m) x) (S.wave (1+m) y))
      (relativeEntry_wickShellMeasure m) := by
    unfold wickVertexShellBlockKernel
    apply wickVertexCubeSymbolKernel_integrable
    exact wickVertexPlateauPhysicalSymbol_continuous c _ _ _ R hρ hρ₀ hρ₁ hℓ s _ _ _
      (wickVertexShellFrameMultiplier_smooth _ _ _ _).continuous
  have hUp (x y : H.E) : (∑ t, ⟪x, U t y⟫_ℂ) = K x y := by
    simp only [hU]
    rw [← integral_finsetSum _ (fun t _ => hInt t x y)]
    exact integral_congr_ae (wickVertexShellFramedKernel_ae_sum C c R ρ hρ₀ hρ₁
      (by linarith : 0 < ℓ) hs I hCover (S.wave (2+m) x) (S.wave (1+m) y))
  have hT (t : WickVertexShellIndex I) : ⟪u, T t v⟫_ℂ =
      ((s⁻¹ : ℝ) : ℂ) * ⟪u, U t v⟫_ℂ + ((s⁻¹ : ℝ) : ℂ) * conj ⟪v, U t u⟫_ℂ := by
    unfold T
    simp only [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right, smul_apply]
    rw [← inner_conj_symm (((s⁻¹ : ℝ) : ℂ) • U t u) v, inner_smul_right, inner_smul_right,
      map_mul, Complex.conj_ofReal]
  simp only [smul_apply, inner_smul_right, sum_apply, inner_sum, hT,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, hUp]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne']

end QG.Scalar.Fields
