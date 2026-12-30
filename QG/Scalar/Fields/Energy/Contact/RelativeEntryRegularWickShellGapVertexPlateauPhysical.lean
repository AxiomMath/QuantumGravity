import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauKernel
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauWindow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCosine

/-! Literal shell plateaux fix the original plane term and its adjoint. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private wickShell_energy_phase from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellAverage
open private wickShell_average_linear wickShell_average_adjoint
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSum

/-- The cube chart is in physical momentum; multiplication by the shell
radius parameter sends its three legs to the unit-scale symbol. -/
def wickVertexPlateauPhysicalSymbol {N : ℕ} (c : Constants) (a₀ a₁ a₂ : Component)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ s : ℝ) (d : Fin 3 → ℤ)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (P : (Fin 9 → ℝ) → ℝ) : (Fin 9 → ℝ) → ℂ :=
  relativeEntry_wickShell_physicalGapSymbol c a₀ a₁ a₂ R ρ ℓ
    (fun x => s • wickVertexCubeChart (fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ))) (fun j => (i j).val) x) P

private theorem wickVertexPlateauPhysicalSymbol_continuous {N : ℕ} (c : Constants) (a₀ a₁ a₂ : Component)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (s : ℝ) (d : Fin 3 → ℤ)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (P : (Fin 9 → ℝ) → ℝ) (hP : Continuous P) :
    Continuous (wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P) := by
  let V := relativeEntry_wickShell_physicalVertex c a₀ a₁ a₂
  let K := fun q => relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 q • V q
  obtain ⟨B, hB, hV⟩ := relativeEntry_wickShell_physicalVertexJet_bound c a₀ a₁ a₂ 0
  obtain ⟨_, _, hCut⟩ := relativeEntry_wickShell_cutVertexJet_bound
    (E := Space3) (F := ℂ) R hρ hρ₀ hρ₁ 0
  have hK : ContDiff ℝ ∞ K := (hCut c.quantum hℓ hB
    (fun q hq => (hV hℓ q hq).1) (fun j hj q hq => (hV hℓ q hq).2 j hj)).1
  let w := fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ))
  let k (j : Fin 3) (x : Fin 9 → ℝ) : Space3 := WithLp.toLp 2 (fun a : Axis =>
    w j * (((i j).val a : ℝ) + x (wickVertexCubeAxis (j, a))))
  have hk (j : Fin 3) : Continuous (k j) :=
    (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp (continuous_pi fun a =>
      continuous_const.mul (continuous_const.add (continuous_apply (wickVertexCubeAxis (j, a)))))
  let χ := fun x => s • wickVertexCubeChart w (fun j => (i j).val) x
  have hχ : Continuous χ := ((hk 0).prodMk ((hk 1).prodMk (hk 2))).const_smul s
  have hI : Continuous (fun _ : Fin 9 → ℝ => Complex.I) := continuous_const
  convert hP.smul (hI.mul (hK.continuous.comp hχ)) using 1
  funext x
  change relativeEntry_wickShell_physicalGapSymbol c a₀ a₁ a₂ R ρ ℓ χ P x =
    P x • (Complex.I * K (χ x))
  simp only [relativeEntry_wickShell_physicalGapSymbol, relativeEntry_wickShell_unitGapSymbol,
    Function.comp_apply, K, V, Complex.real_smul]
  ring

/-- A nonzero literal symbol on its physical cube can only see the original annulus on all
three legs, including the summed incident leg. -/
theorem wickVertexPlateauPhysicalSymbol_annulus {N : ℕ} (hN : 0 < N)
    (c : Constants) (a₀ a₁ a₂ : Component) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (d : Fin 3 → ℤ)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (P : (Fin 9 → ℝ) → ℝ) (q : WickVertexMomenta)
    (h : wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P
      (wickVertexCubeUnitCoordinates (fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ)))
        (fun j => (i j).val) q) ≠ 0) (j : Fin 3) :
    ‖wickVertexMomenta q j‖ ∈ Icc (1 / (4 * s * ℓ)) s⁻¹ := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let w := fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ))
  have hw (j : Fin 3) : 0 < w j := by unfold w; positivity
  have hInv := wickVertexCubeChart_inverse hw (fun j => (i j).val) q
  have hCut : relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 (s • q) ≠ 0 := by
    intro hz
    apply h
    simp only [wickVertexPlateauPhysicalSymbol, relativeEntry_wickShell_physicalGapSymbol,
      relativeEntry_wickShell_unitGapSymbol]
    change relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1
      (s • wickVertexCubeChart w (fun j => (i j).val)
        (wickVertexCubeUnitCoordinates w (fun j => (i j).val) q)) • _ = 0
    rw [hInv, hz, zero_smul]
  have hOn := wickVertexPlateau_cutoff_annulus R ρ hρ₀ hρ₁ hℓ zero_lt_one hCut j
  have hsLeg : wickVertexMomenta (s • q) j = s • wickVertexMomenta q j := by
    fin_cases j <;> rfl
  rw [hsLeg, norm_smul, Real.norm_of_nonneg hs.le] at hOn
  refine ⟨?_, ?_⟩
  · have hlow : (1 / (4 * ℓ)) ≤ s * ‖wickVertexMomenta q j‖ := by simpa using hOn.1
    have h := (div_le_iff₀ hs).2 (mul_comm s _ ▸ hlow)
    convert h using 1
    field_simp [hs.ne', hℓ.ne']
  · rw [← one_div, le_div_iff₀ hs, mul_comm]
    simpa using hOn.2

/-- Both averages fix the complete literal uncut plane kernel before the signed term is
combined with other shells. The same widths fix its adjoint with the real Schwartz
averaging window. -/
theorem wickVertexPlateauPhysicalAverages_fixed {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (a₀ a₁ a₂ : Component) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 1 ≤ ℓ) (hs : 0 < s) (d : Fin 3 → ℤ)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (P : (Fin 9 → ℝ) → ℝ) (hP : Continuous P)
    {H : Hilbert} (S : Sectors H) (m : ℕ) (B : Op H)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂)
    (hB : ∀ u v, ⟪u, B v⟫_ℂ = ∫ p,
      wickVertexCubeSymbolKernel C d i b (wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P)
        (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m) :
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let ψ := wickVertexPlateauWindow_integrable
    relativeEntry_countAverage E (C₁/s) B ψ = B ∧
      relativeEntry_countAverage Sq (C₂/s^2) B ψ = B ∧
      ∀ z : ℂ, relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2)
        (z • B + (z • B).adjoint) ψ = z • B + (z • B).adjoint := by
  intro E Sq ψ
  let G := wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P
  have hG := wickVertexPlateauPhysicalSymbol_continuous c a₀ a₁ a₂ R hρ hρ₀ hρ₁ hℓ s d i P hP
  have hFlat (u v : H.E) (p : RegularWickShellCoordinates m)
      (hp : wickVertexCubeSymbolKernel C d i b G (S.wave (2+m) u) (S.wave (1+m) v) p ≠ 0) :
      (∫ t, wickVertexPlateauWindow t * wave (t/(C₁/s))
        (relativeEntry_wickShellTransfer (fun q => c.hbar * ‖q‖) p.2)) = 1 ∧
      (∫ t, wickVertexPlateauWindow t * wave (t/(C₂/s^2))
        (relativeEntry_wickShellTransfer (fun q => (c.hbar * ‖q‖)^2) p.2)) = 1 := by
    let q := wickVertexContactMomenta p
    have hSymbol := (mul_ne_zero_iff.mp hp).1
    have hBand := wickVertexPlateauPhysicalSymbol_annulus C.positive c a₀ a₁ a₂ R ρ
      hρ₀ hρ₁ (by linarith : 0 < ℓ) hs d i P q hSymbol
    have hk₀ : wickVertexMomenta q 0 = (regularPairChart p.2).1 0 := rfl
    have hk₁ : wickVertexMomenta q 1 = (regularPairChart p.2).1 1 := rfl
    have h₀ : ‖(regularPairChart p.2).1 0‖ ≤ 1 / s := by
      rw [one_div, ← hk₀]
      exact (hBand 0).2
    have h₁ : ‖(regularPairChart p.2).1 1‖ ≤ 1 / s := by
      rw [one_div, ← hk₁]
      exact (hBand 1).2
    exact wickVertexPlateau_at_widths wickVertexPlateauWindow_one c.quantum zero_lt_one hs
      (by simpa using hC₁) (by simpa using hC₂) p.2 h₀ h₁
  have hE := wickVertexCubeSymbolAverage_fixed C d i b G hG S m B hB E
    (measurable_const.mul continuous_norm.measurable) (wickShell_energy_phase S c.hbar)
    ψ (C₁/s) fun u v => ae_of_all _ fun p hp => (hFlat u v p hp).1
  have hSq := wickVertexCubeSymbolAverage_fixed C d i b G hG S m B hB Sq
    ((measurable_const.mul continuous_norm.measurable).pow_const 2)
    (fun t n v => (relativeEntry_countSquareEnergy c.hbar).spectral_bounded S (waveBB t) n v)
    ψ (C₂/s^2) fun u v => ae_of_all _ fun p hp => (hFlat u v p hp).2
  have hReal := ae_of_all (volume : Measure ℝ) wickVertexPlateauWindow_real
  have hSigned (A : Spectrum H) (w : ℝ) (hFix : relativeEntry_countAverage A w B ψ = B)
      (z : ℂ) : relativeEntry_countAverage A w (z • B + (z • B).adjoint) ψ = z • B + (z • B).adjoint := by
    obtain ⟨L, hL⟩ := wickShell_average_linear A w ψ
    rw [← hL, map_add, map_smul, hL, hFix, hL, wickShell_average_adjoint A w ψ hReal,
      ← hL, map_smul, hL, hFix]
  exact ⟨hE, hSq, fun z => by rw [relativeEntry_countOrderedAverages, hSigned E _ hE, hSigned Sq _ hSq]⟩

end QG.Scalar.Fields
