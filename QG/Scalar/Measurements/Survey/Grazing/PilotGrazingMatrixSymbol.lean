import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedSymbol
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeries

/-! Entrywise Fourier quantization and uniform matrix coefficient bounds. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped Classical ContDiff Matrix InnerProductSpace SchwartzMap
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
variable {τ : Type} [Fintype τ] [DecidableEq τ]
def pilotGrazingConstant (G : τ → τ → Phase → ℂ) (B : Mat) : Matrix τ τ ℂ :=
  Matrix.of fun a b => G a b 0 + if a = b then Complex.I/2 * B.trace else 0
def pilotGrazingCoefficients {k : ℕ} (F : Phase → ℂ) (G : τ → τ → Phase → ℂ)
    (i : ℕ) (h : PilotGrazingPair k) : Matrix τ τ ℂ :=
  Matrix.of fun a b => pilotGrazingPairD (if a = b then F else 0) (G a b) i h
def pilotGrazingEnvelopeAction (l : ℝ) (F : Phase → ℂ) (G : τ → τ → Phase → ℂ)
    (g : τ → 𝓢(Space3, ℂ)) (a : τ) (X : Space3) : ℂ :=
  ∑ b, faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
    (fun z => pilotGrazingScaledSymbol l 2 (if a = b then F else 0) (X,z) +
      pilotGrazingScaledSymbol l 0 (G a b) (X,z)) (faceFlatComplexFourier (g b))) (-X)

private theorem grazingZeroSymbolBounds (l c : ℝ) (k d : ℕ) (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hl : 0 ≤ l) (hT : ∀ n, 0 ≤ T n) : PilotGrazingSymbolBounds l c k d m T 0 := by
  refine ⟨contDiff_zero_fun, ?_, ?_⟩
  · intro n z _
    simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using hT n
  · intro n z _
    simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hl _) (hT n)) (by positivity)

private theorem grazingZeroHamiltonJets : PilotGrazingHamiltonJets 0 0 0 0 0 0 0 := by
  simp [PilotGrazingHamiltonJets, iteratedFDeriv_zero]

theorem pilotGrazingMatrixSymbol (τ : Type) [Fintype τ] [DecidableEq τ]
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (k j : ℕ) {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (g : τ → 𝓢(Space3, ℂ)) (u : τ → (Fin 3 → ℝ) → ℂ),
    (∀ b (x : Space3), g b x = u b (fun i => x i)) →
    (∀ b q, schwartzSeminormFamily ℝ Space3 ℂ q (g b) ≤ S q) →
    ∀ (F : Phase → ℂ) (G : τ → τ → Phase → ℂ), PilotGrazingSymbolBounds l c k 2 m T F →
    (∀ a b, PilotGrazingSymbolBounds l c k 0 m T (G a b)) →
    ∀ (p v w : Space3) (A B C : Mat), PilotGrazingHamiltonJets F p v w A B C →
    ∀ (a : τ) (X : Space3),
    let x := fun i => X i
    let D := pilotGrazingCoefficients (k := k) F G
    let d := pilotGrazingConstant G B
    let higher := ∑ i ∈ Finset.range k, ((l⁻¹:ℝ):ℂ)^(i+1) * ∑ h : PilotGrazingPair k,
      ∑ b, D i h a b * ((pilotGrazingPairX i h).map (fun m => (x m:ℂ))).prod *
        (pilotGrazingPairP i h).foldr pilotGrazingMomentum (u b) x
    (1+‖X‖)^j * ‖pilotGrazingEnvelopeAction l F G g a X -
      (pilotGrazingLeading l p v w X A B C d u a + higher)‖ ≤ K * (l⁻¹)^(k+1) := by
  obtain ⟨K, hK, bound⟩ := pilotGrazingQuantizedSymbol S hS k j hc m T hT
  refine ⟨(Fintype.card τ : ℝ) * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro l hl g u hu hg F G hF hG p v w A B C hJets a X x D d higher
  let E (b : τ) := faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
    (fun z => pilotGrazingScaledSymbol l 2 (if a = b then F else 0) (X,z) +
      pilotGrazingScaledSymbol l 0 (G a b) (X,z)) (faceFlatComplexFourier (g b))) (-X)
  let main (b : τ) := (((l^2 * ⟪p,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) * u b x) +
    (l:ℂ) * (∑ i, (v i:ℂ) * pilotGrazingMomentum i (u b) x) +
    pilotGrazingWeyl A B C (u b) x
  let higherEntry (b : τ) := ∑ i ∈ Finset.range k, ((l⁻¹:ℝ):ℂ)^(i+1) * ∑ h : PilotGrazingPair k,
    D i h a b * ((pilotGrazingPairX i h).map (fun m => (x m:ℂ))).prod *
      (pilotGrazingPairP i h).foldr pilotGrazingMomentum (u b) x
  let approx (b : τ) := (if a = b then main b else 0) + d a b * u b x + higherEntry b
  have hEach (b : τ) : (1+‖X‖)^j * ‖E b - approx b‖ ≤ K * (l⁻¹)^(k+1) := by
    by_cases hab : a = b
    · subst b
      have hEntry := (bound hl (g a) (u a) (hu a) (hg a) F (G a a) hF (hG a a)
        p v w A B C hJets X).2
      simpa [E, approx, main, higherEntry, D, d, x, pilotGrazingCoefficients,
        pilotGrazingConstant, add_assoc] using hEntry
    · have hEntry := (bound hl (g b) (u b) (hu b) (hg b) 0 (G a b)
        (grazingZeroSymbolBounds l c k 2 m T (zero_le_one.trans hl) hT) (hG a b) 0 0 0 0 0 0
        grazingZeroHamiltonJets X).2
      simpa [E, approx, higherEntry, D, d, x, pilotGrazingCoefficients,
        pilotGrazingConstant, hab, pilotGrazingWeyl] using hEntry
  have hMain : (∑ b, if a = b then main b else 0) = main a := by simp
  have hHigher : (∑ b, higherEntry b) = higher := by
    dsimp only [higherEntry, higher]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hApprox : (∑ b, approx b) = pilotGrazingLeading l p v w X A B C d u a + higher := by
    simp only [approx, Finset.sum_add_distrib]
    rw [hMain, hHigher]
    simp only [pilotGrazingLeading, main, x, add_assoc]
  have hAction : pilotGrazingEnvelopeAction l F G g a X = ∑ b, E b := rfl
  rw [hAction, ← hApprox, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (1+‖X‖)^j * ∑ b, ‖E b - approx b‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ b, (1+‖X‖)^j * ‖E b - approx b‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _b : τ, K * (l⁻¹)^(k+1) := Finset.sum_le_sum fun b _ => hEach b
    _ = _ := by simp [mul_assoc]

private theorem grazingBoundJet {k d : ℕ} (hd : d ≤ 2) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (i : ℕ) (h : PilotGrazingJets d k) :
    (pilotGrazingJetX i h).length + (pilotGrazingJetP i h).length ≤ k+2 ∧
      ∀ H : Phase → ℂ, (∀ n, ‖iteratedFDeriv ℝ n H 0‖ ≤ T n) →
        ‖pilotGrazingJetD H i h‖ ≤ ∑ n ∈ Finset.range (k+3), T n := by
  have hn : d + (h.1.val + 1) ≤ k+2 := by
    have := h.1.isLt
    omega
  refine ⟨(pilotGrazingJet_bound 0 _ h.2).2.le.trans hn, ?_⟩
  intro H hNear
  by_cases hi : h.1.val = i
  · rw [pilotGrazingJetD, ite_eq_left hi]
    exact (pilotGrazingJet_bound H _ h.2).1.trans ((hNear _).trans
      (Finset.single_le_sum (fun n _ => hT n) (Finset.mem_range.mpr (by omega))))
  · rw [pilotGrazingJetD, ite_eq_right hi, norm_zero]
    exact Finset.sum_nonneg fun n _ => hT n

omit [Fintype τ] in
theorem pilotGrazingCoefficients_bounds {k : ℕ} {l c : ℝ} (hc : 0 < c)
    {m : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n)
    (F : Phase → ℂ) (G : τ → τ → Phase → ℂ) (hF : PilotGrazingSymbolBounds l c k 2 m T F)
    (hG : ∀ a b, PilotGrazingSymbolBounds l c k 0 m T (G a b)) :
    ∀ i (h : PilotGrazingPair k), (pilotGrazingPairX i h).length + (pilotGrazingPairP i h).length ≤ k+2 ∧
      ∀ a b, ‖pilotGrazingCoefficients F G i h a b‖ ≤ ∑ n ∈ Finset.range (k+3), T n := by
  have hNear (d : ℕ) (H : Phase → ℂ) (hH : PilotGrazingSymbolBounds l c k d m T H) (n : ℕ) :
      ‖iteratedFDeriv ℝ n H 0‖ ≤ T n := hH.2.1 n 0 (by simpa using hc.le)
  intro i h
  cases h with
  | inl h =>
    obtain ⟨hLength, hNorm⟩ := grazingBoundJet (by decide : 2 ≤ 2) T hT i h
    refine ⟨hLength, fun a b => hNorm _ (fun n => ?_)⟩
    by_cases hab : a = b
    · simpa only [ite_eq_left hab] using hNear 2 F hF n
    · simpa only [ite_eq_right hab, iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using hT n
  | inr h =>
    obtain ⟨hLength, hNorm⟩ := grazingBoundJet (by decide : 0 ≤ 2) T hT i h
    exact ⟨hLength, fun a b => hNorm _ (hNear 0 _ (hG a b))⟩

end QG.Scalar.Measurements.Stations
