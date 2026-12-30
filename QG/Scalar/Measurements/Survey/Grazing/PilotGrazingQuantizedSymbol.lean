import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingJetExpansion

/-! Uniform Fourier residual for the paired principal and lower grazing symbols. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

set_option autoImplicit false

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped Classical ContDiff Matrix InnerProductSpace SchwartzMap
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
abbrev PilotGrazingPair (k : ℕ) := PilotGrazingJets 2 k ⊕ PilotGrazingJets 0 k
def pilotGrazingPairX {k : ℕ} (i : ℕ) (h : PilotGrazingPair k) :=
  Sum.elim (pilotGrazingJetX i) (pilotGrazingJetX i) h
def pilotGrazingPairP {k : ℕ} (i : ℕ) (h : PilotGrazingPair k) :=
  Sum.elim (pilotGrazingJetP i) (pilotGrazingJetP i) h
def pilotGrazingPairD {k : ℕ} (F G : Phase → ℂ) (i : ℕ) (h : PilotGrazingPair k) : ℂ :=
  Sum.elim (pilotGrazingJetD F i) (pilotGrazingJetD G i) h
def PilotGrazingSymbolBounds (l c : ℝ) (k d : ℕ) (m : ℕ → ℕ) (T : ℕ → ℝ)
    (F : Phase → ℂ) : Prop :=
  ContDiff ℝ ∞ F ∧
  (∀ n, ∀ p : Phase, ‖p.2‖ ≤ c → ‖iteratedFDeriv ℝ n F p‖ ≤ T n) ∧
  (∀ n, ∀ p : Phase, c ≤ ‖p.2‖ →
      ‖iteratedFDeriv ℝ n F p‖ ≤ l^(m n) * T n * (1+‖p‖)^(d+k+1))
def PilotGrazingHamiltonJets (F : Phase → ℂ) (p v w : Space3) (A B C : Mat) : Prop :=
  F 0 = (⟪p,v⟫_ℝ:ℂ) ∧
  (∀ X z : Space3, fderiv ℝ F 0 (X,z) =
    -(⟪w,X⟫_ℝ:ℂ) + ∑ i, (v i:ℂ) * (z i:ℂ)) ∧
  (∀ X z : Space3, iteratedFDeriv ℝ 2 F 0 (fun _ => (X,z)) =
    (∑ i, ∑ j, A i j * ((X i:ℂ) * (X j:ℂ))) +
    2 * (∑ i, ∑ j, B i j * ((X i:ℂ) * (z j:ℂ))) +
    (∑ i, ∑ j, C i j * ((z i:ℂ) * (z j:ℂ))))

private theorem grazingPairHigher (l : ℝ) (X z : Space3) (k : ℕ) (F G : Phase → ℂ) :
    pilotGrazingLeftHigher (κ := PilotGrazingPair k)
      l X pilotGrazingPairX pilotGrazingPairP (pilotGrazingPairD F G) k z =
    pilotGrazingLeftHigher (κ := PilotGrazingJets 2 k)
      l X pilotGrazingJetX pilotGrazingJetP (pilotGrazingJetD F) k z +
    pilotGrazingLeftHigher (κ := PilotGrazingJets 0 k)
      l X pilotGrazingJetX pilotGrazingJetP (pilotGrazingJetD G) k z := by
  simp only [pilotGrazingLeftHigher, PilotGrazingPair, Fintype.sum_sum_type,
    pilotGrazingPairX, pilotGrazingPairP, pilotGrazingPairD, Sum.elim_inl, Sum.elim_inr,
    mul_add, Finset.sum_add_distrib]

theorem pilotGrazingQuantizedSymbol (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (k j : ℕ) {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (g : 𝓢(Space3, ℂ)) (a : (Fin 3 → ℝ) → ℂ),
    (∀ x : Space3, g x = a (fun i => x i)) →
    (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q g ≤ S q) →
    ∀ (F G : Phase → ℂ), PilotGrazingSymbolBounds l c k 2 m T F →
    PilotGrazingSymbolBounds l c k 0 m T G →
    ∀ (p v w : Space3) (A B C : Mat), PilotGrazingHamiltonJets F p v w A B C →
    ∀ X : Space3,
    let x := fun i => X i
    let R := fun z : Space3 =>
      pilotGrazingScaledSymbol l 2 F (X,z) + pilotGrazingScaledSymbol l 0 G (X,z)
    let D := pilotGrazingPairD (k := k) F G
    let d := G 0 + Complex.I/2 * B.trace
    let approx := (((l^2 * ⟪p,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) * a x) +
        (l:ℂ) * (∑ i, (v i:ℂ) * pilotGrazingMomentum i a x) +
        (pilotGrazingWeyl A B C a x + d * a x) +
        (∑ i ∈ Finset.range k, ((l⁻¹:ℝ):ℂ)^(i+1) * ∑ h : PilotGrazingPair k, D i h *
          ((pilotGrazingPairX i h).map (fun m => (x m:ℂ))).prod *
          (pilotGrazingPairP i h).foldr pilotGrazingMomentum a x)
    Function.HasTemperateGrowth R ∧
      (1+‖X‖)^j * ‖faceFlatComplexFourier
        (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X) - approx‖ ≤ K * (l⁻¹)^(k+1) := by
  obtain ⟨K₂, hK₂, bound₂⟩ := pilotGrazingScaledSymbol_bound S hS 2 k j (by decide) hc m T hT
  obtain ⟨K₀, hK₀, bound₀⟩ := pilotGrazingScaledSymbol_bound S hS 0 k j (by decide) hc m T hT
  refine ⟨K₂ + K₀, add_nonneg hK₂ hK₀, ?_⟩
  intro l hl g a ha hg F G hF hG p v w A B C hJets X x R D d approx
  obtain ⟨h0, h1, h2⟩ := hJets
  let E₂ := fun z : Space3 => pilotGrazingScaledSymbol l 2 F (X,z) -
    pilotGrazingTaylor (pilotGrazingScaledSymbol l 2 F) (2+k) (X,z)
  let E₀ := fun z : Space3 => pilotGrazingScaledSymbol l 0 G (X,z) -
    pilotGrazingTaylor (pilotGrazingScaledSymbol l 0 G) (0+k) (X,z)
  let P := fun z : Space3 => pilotGrazingLeft l p v w X A B C d z +
    pilotGrazingLeftHigher (κ := PilotGrazingPair k) l X pilotGrazingPairX pilotGrazingPairP D k z
  let Q := fun H : Space3 → ℂ => faceFlatComplexFourier
    (SchwartzMap.smulLeftCLM ℂ H (faceFlatComplexFourier g)) (-X)
  have hEval₂ := bound₂ hl g hg F hF.1 hF.2.1 hF.2.2 X
  have hEval₀ := bound₀ hl g hg G hG.1 hG.2.1 hG.2.2 X
  change E₂.HasTemperateGrowth ∧ (1+‖X‖)^j * ‖Q E₂‖ ≤ K₂ * (l⁻¹)^(k+1) at hEval₂
  change E₀.HasTemperateGrowth ∧ (1+‖X‖)^j * ‖Q E₀‖ ≤ K₀ * (l⁻¹)^(k+1) at hEval₀
  have hR : R = fun z => P z + (E₂ z + E₀ z) := by
    funext z
    have hTaylor₂ := pilotGrazingScaledSymbol_expansion hl 2 k F hF.1 X z
    have hTaylor₀ := pilotGrazingScaledSymbol_expansion hl 0 k G hG.1 X z
    have hLow := pilotGrazingScaledSymbol_low hl F G hF.1 p v w A B C h0 h1 h2 X z
    dsimp only at hTaylor₂ hTaylor₀
    dsimp only [P, D, d]
    rw [grazingPairHigher, ← hLow]
    dsimp only [R, E₂, E₀]
    linear_combination hTaylor₂ + hTaylor₀
  have hQuant := pilotGrazingQuantized g a ha l p v w X A B C d
    (pilotGrazingPairX (k := k)) pilotGrazingPairP D k
  change P.HasTemperateGrowth ∧ _ at hQuant
  have hE := hEval₂.1.add hEval₀.1
  have hFourier : Q (fun z => P z + (E₂ z + E₀ z)) = approx + Q (E₂ + E₀) :=
    hQuant.2 (E₂ + E₀) hE
  rw [← hR] at hFourier
  have hAdd : Q (E₂ + E₀) = Q E₂ + Q E₀ := by
    simp only [Q, SchwartzMap.smulLeftCLM_add hEval₂.1 hEval₀.1, add_apply,
      faceFlatComplexFourier_eq_grazing, map_add]
  refine ⟨hR ▸ hQuant.1.add hE, ?_⟩
  change (1+‖X‖)^j * ‖Q R - approx‖ ≤ _
  rw [hFourier, add_sub_cancel_left, hAdd]
  calc
    _ ≤ (1+‖X‖)^j * (‖Q E₂‖ + ‖Q E₀‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_add, add_mul]
      exact add_le_add hEval₂.2 hEval₀.2

end QG.Scalar.Measurements.Stations
