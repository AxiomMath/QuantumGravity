import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapOrdered

/-! The physical vertex supplies the normalized nine-coordinate cube majorant. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 1024

/-- Physical phased symbol before taking the normalized cosine coefficients.
The multiplier is the chosen local frame component or patch cutoff. -/
def relativeEntry_wickShell_physicalGapSymbol (c : Constants) (b₀ b₁ b₂ : Component)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (ℓ : ℝ)
    (χ : (Fin 9 → ℝ) → WickVertexMomenta) (P : (Fin 9 → ℝ) → ℝ) : (Fin 9 → ℝ) → ℂ :=
  relativeEntry_wickShell_unitGapSymbol R ρ c.hbar ℓ χ P
    (relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂ ∘ χ)

private theorem wickVertexAffineChart_bound (q₀ : WickVertexMomenta)
    (L : (Fin 9 → ℝ) →L[ℝ] WickVertexMomenta) {D : ℝ} (hD : 1 ≤ D) (hL : ‖L‖ ≤ D)
    {i : ℕ} (hi : 1 ≤ i) (x : Fin 9 → ℝ) :
    ‖iteratedFDeriv ℝ i (fun y => q₀ + L y) x‖ ≤ D^i := by
  have hd : fderiv ℝ (fun y => q₀ + L y) = fun _ => L := by
    funext y
    exact (L.hasFDerivAt.const_add q₀).fderiv
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => simpa [norm_iteratedFDeriv_one, hd] using hL
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv, hd, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity

/-- All Cartesian components of the literal signed splitting shell have
the normalized nine-index decay on affine momentum cubes. The published
cutoff bounds give the power 111 before the frame or patch cost. -/
theorem relativeEntry_wickShell_physicalGapCoeff_bound (c : Constants) (b₀ b₁ b₂ : Component)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ : ℝ}, 1 ≤ ℓ →
      ∀ (q₀ : WickVertexMomenta) (L : (Fin 9 → ℝ) →L[ℝ] WickVertexMomenta), ‖L‖ ≤ D →
      ∀ {P : (Fin 9 → ℝ) → ℝ} {A : ℝ} {a : ℕ}, 0 ≤ A → ContDiff ℝ ∞ P →
      (∀ i ≤ 18, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ i P x‖ ≤ A * ℓ^a) →
      ∀ (w : Fin 9 → ℝ), (∀ j, 0 < w j) → ∀ n : Fin 9 → ℕ,
        ‖relativeEntry_wickShell_normalizedCoeff w
          (relativeEntry_wickShell_physicalGapSymbol c b₀ b₁ b₂ R ρ ℓ (fun x => q₀ + L x) P) n‖ ≤
        C * A * ℓ^(111+a) * (∏ j, Real.sqrt (w j)) *
          ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  let G := fun y => Complex.I * wickVertexPhysicalNumerator c b₀ b₁ b₂ y
  have hG (y : WickVertexData) (hy : 0 < wickVertexPerimeter y) : ContDiffAt ℝ ∞ G y :=
    contDiffAt_const.mul (wickVertexPhysicalNumerator_smooth c b₀ b₁ b₂ y hy)
  let V := relativeEntry_wickShell_vertex G
  obtain ⟨B,hB,hV⟩ := relativeEntry_wickShell_vertexJet_bound hG 18
  obtain ⟨J,hJ,hCut⟩ := relativeEntry_wickShell_cutVertexJet_bound
    (E := Space3) (F := ℂ) R hρ hρ₀ hρ₁ 18
  let C := (24 : ℝ)^9 * ((Nat.factorial 18 : ℝ) * (J * B) * D^18) * 2^18
  refine ⟨C, by positivity, ?_⟩
  intro ℓ hℓ q₀ L hL P A a hA hP hJP w hw n
  let χ := fun x : Fin 9 → ℝ => q₀ + L x
  let K := fun q => relativeEntry_wickShellGapCutoff R ρ c.hbar ℓ 1 q • V q
  obtain ⟨hK, hJK⟩ := hCut c.quantum hℓ hB
    (fun q hq => (hV hℓ q hq).1) (fun i hi q hq => (hV hℓ q hq).2 i hi)
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.add L.contDiff
  let E := (Nat.factorial 18 : ℝ) * (J * B * ℓ^111) * D^18
  have hComp (i : ℕ) (hi : i ≤ 18) (x : Fin 9 → ℝ) :
      ‖iteratedFDeriv ℝ i (K ∘ χ) x‖ ≤ E := by
    have hBound := relativeEntry_wickShell_comp_bound (hχ.of_le (by simp)).contDiffAt
      (hK.of_le (by simp)).contDiffAt (m := i)
      (fun j hj => hJK j (hj.trans hi) (χ x))
      (fun j hj _ => wickVertexAffineChart_bound q₀ L hD hL hj x)
    exact hBound.trans (by dsimp only [E]; gcongr)
  let F := fun x => P x • K (χ x)
  have hF : ContDiff ℝ ∞ F := hP.smul (hK.comp hχ)
  let M := A * ℓ^a * E * 2^18
  have hDcomp (i : ℕ) (hi : i ≤ 18) (x : Fin 9 → ℝ) (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ i F x‖ ≤ M :=
    relativeEntry_wickShell_smul_uniform hP.contDiffAt (hK.comp hχ).contDiffAt (by positivity)
      (by dsimp [E]; positivity) (fun j hj => hJP j hj x hx) (fun j hj => hComp j hj x) i hi
  have hEq : relativeEntry_wickShell_physicalGapSymbol c b₀ b₁ b₂ R ρ ℓ χ P = F := by
    funext x
    simp only [relativeEntry_wickShell_physicalGapSymbol, relativeEntry_wickShell_unitGapSymbol,
      Function.comp_apply, relativeEntry_wickShell_physicalVertex, F, K, V,
      relativeEntry_wickShell_vertex, G, Complex.real_smul]
    ring
  change ‖relativeEntry_wickShell_normalizedCoeff w
    (relativeEntry_wickShell_physicalGapSymbol c b₀ b₁ b₂ R ρ ℓ χ P) n‖ ≤ _
  rw [hEq]
  refine (relativeEntry_wickShell_normalizedCoeff_bound w hw F n).trans ?_
  refine (mul_le_mul_of_nonneg_right (relativeEntry_wickShell_smoothCubeDecay hF
    (show 0 ≤ M by dsimp [M,E]; positivity) hDcomp n) (by positivity)).trans_eq ?_
  dsimp only [M,E,C]
  rw [pow_add]
  ring

end QG.Scalar.Fields
