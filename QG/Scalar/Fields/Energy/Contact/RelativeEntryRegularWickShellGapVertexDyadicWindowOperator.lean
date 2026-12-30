import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowBilin
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellOperator

/-! The original signed count-cut shell and both ordered averages on a free-energy window. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

/-- The exact physical coefficient for one triple of framed cubes. -/
def wickVertexDyadic_shellCoefficient {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    {I : Finset (WickVertexShellCell N)} (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) : ℂ :=
  let d (j : Fin 3) := (t.1 j).val.1
  let i (j : Fin 3) := (t.1 j).val.2
  let w := wickVertexCubeWidths (fun j => (2 : ℝ)^d j * (1 / (N : ℝ)))
  let G := wickVertexPlateauPhysicalSymbol c (t.2.2 0) (t.2.2 1) (t.2.2 2) R ρ ℓ s d i
    (wickVertexShellFrameMultiplier C i t.2.1 t.2.2)
  relativeEntry_wickShell_normalizedCoeff w G n

/-- The native fixed-sector coefficient contact, before adding its adjoint. -/
def wickVertexDyadic_shellContact {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    {I : Finset (WickVertexShellCell N)} (t : WickVertexShellIndex I)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (n : Fin 9 → ℕ) (m : ℕ) (u v : H.E) : ℂ :=
  let d (j : Fin 3) := (t.1 j).val.1
  let i (j : Fin 3) := (t.1 j).val.2
  let l := wickVertexCubeCoefficientLabels d i t.2.1
  (Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ t n *
    wickVertexCubeTranslatedForm C (l n) S c.hbar m cap F u v

/-- The full count-cut upward shell form on the specified energy window. -/
def wickVertexDyadic_windowForm {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) {H : Hilbert} (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (u v : H.E) : ℂ :=
  let Q := (S.fock c.hbar).energy.P (Iic D)
  ∑ t : WickVertexShellIndex I, ∑' n, ∑' m,
    wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (Q u) (Q v)

theorem wickVertexDyadic_proj_norm {H : Hilbert} (E : Spectrum H)
    {p : Set ℝ} (hp : MeasurableSet p) : ‖E.P p‖ ≤ 1 := by
  rw [← boundedInd E hp]
  apply boundedNorm E (indBB hp) zero_le_one
  intro x
  by_cases hx : x ∈ p <;> simp [ind, hx]

set_option maxHeartbeats 850000 in
/-- The clipped physical shell has a full Fock operator. The signed
operator and both consecutive Bochner averages keep the same window
price, with the two exact spectral transfer bounds after averaging. -/
theorem wickVertexDyadic_windowOperator {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
      (∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
        ∃! t, t ∈ I ∧ k ∈ t.region) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → (∀ a, cap < a → F a = 0) →
    ∀ {wE wSq : ℝ}, 2 * c.hbar / s ≤ wE → 2 * c.hbar^2 / s^2 ≤ wSq →
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let L := K * ℓ^121 * Real.sqrt ((cap : ℝ)+1) * D
    ∃ U : Op H, ‖U‖ ≤ L ∧
      (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) ∧
      let A := U + U.adjoint
      let M := relativeEntry_countOrderedAverages E Sq wE wSq A wickVertexPlateauWindow_integrable
      ‖A‖ ≤ 2 * L ∧
      ‖M‖ ≤ (∫ t, ‖wickVertexPlateauWindow t‖)^2 * (2 * L) ∧
      (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
        (∀ x ∈ p, ∀ y ∈ q, 2*wE ≤ |x-y|) → (E.P p).comp (M.comp (E.P q)) = 0) ∧
      (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
        (∀ x ∈ p, ∀ y ∈ q, 2*wSq ≤ |x-y|) → (Sq.P p).comp (M.comp (Sq.P q)) = 0) := by
  obtain ⟨K, hK, hPrice⟩ := wickVertexDyadic_shellForm_allSectors C c R hρ hρ₀ hρ₁
  refine ⟨K, hK, ?_⟩
  intro s ℓ hs hℓ I hI hCover H S D hD cap F hF hCap wE wSq hWidthE hWidthSq E Sq L
  let Q := E.P (Iic D)
  have hQ (u : H.E) : ‖Q u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using Q.le_of_opNorm_le (wickVertexDyadic_proj_norm E measurableSet_Iic) u
  have hContact (m : ℕ) : ∃ B : WickVertexShellIndex I → (Fin 9 → ℕ) → Op H,
      ∀ t n u v, ⟪u, B t n v⟫_ℂ = wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v := by
    obtain ⟨B, _, _, _, _, _, _, hB, _⟩ :=
      wickVertexPhysicalShell_assembled C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover
        S m cap F hF hCap 0 (fun a ha => False.elim ((Nat.cast_nonneg a).not_gt ha))
        (C₁ := 2*c.hbar) (C₂ := 2*c.hbar^2) le_rfl le_rfl
    refine ⟨fun t n => ((Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ t n) •
      B t n, fun t n u v => ?_⟩
    rw [smul_apply, inner_smul_right, hB]
    rfl
  choose B hB using hContact
  let V (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (m : ℕ) : Op H :=
    Q.adjoint.comp ((B m t n).comp Q)
  have hV (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (m : ℕ) (u v : H.E) :
      ⟪u, V t n m v⟫_ℂ = wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m (Q u) (Q v) := by
    rw [show V t n m v = Q.adjoint (B m t n (Q v)) from rfl,
      ContinuousLinearMap.adjoint_inner_right, hB]
  have hS (u v : H.E) := hPrice hs hℓ I hI S hD cap F hF u v
  have hInner (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (u v : H.E) :
      Summable (fun m => ⟪u, V t n m v⟫_ℂ) := by
    simp_rw [hV]
    exact ((hS u v).1 t n).of_norm.mul_left _
  have hOuter (t : WickVertexShellIndex I) (u v : H.E) :
      Summable (fun n => ∑' m, ⟪u, V t n m v⟫_ℂ) := by
    simp_rw [hV, wickVertexDyadic_shellContact, tsum_mul_left]
    exact ((hS u v).2.1 t).of_norm
  have hL : 0 ≤ L := by unfold L; positivity
  have hBound (u v : H.E) : ‖∑ t, ∑' n, ∑' m, ⟪u, V t n m v⟫_ℂ‖ ≤ L * ‖u‖ * ‖v‖ := by
    simp_rw [hV, wickVertexDyadic_shellContact, tsum_mul_left]
    exact ((hS u v).2.2).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hQ u) hL) (hQ v) (norm_nonneg _) (by positivity))
  obtain ⟨U, hU, hMat⟩ := wickVertexDyadic_windowBilin V hL hInner hOuter hBound
  refine ⟨U, hU, fun u v => ?_, ?_⟩
  · simpa only [hV, wickVertexDyadic_windowForm] using hMat u v
  · let A := U + U.adjoint
    let M := relativeEntry_countOrderedAverages E Sq wE wSq A wickVertexPlateauWindow_integrable
    have hA : ‖A‖ ≤ 2 * L := by
      unfold A
      calc
        _ ≤ ‖U‖ + ‖U.adjoint‖ := norm_add_le _ _
        _ = 2 * ‖U‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
        _ ≤ 2 * L := by gcongr
    have hM : ‖M‖ ≤ (∫ t, ‖wickVertexPlateauWindow t‖)^2 * (2 * L) :=
      (relativeEntry_countOrderedAverages_norm E Sq wE wSq A
        wickVertexPlateauWindow_integrable).trans (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
    exact ⟨hA, hM, wickVertexShellOrdered_transfer S c.hbar
      ((div_pos (by linarith [c.quantum]) hs).trans_le hWidthE)
      ((div_pos (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)) (sq_pos_of_pos hs)).trans_le hWidthSq) A⟩

end QG.Scalar.Fields
