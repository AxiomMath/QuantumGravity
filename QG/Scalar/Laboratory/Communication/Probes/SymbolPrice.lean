import QG.Scalar.Laboratory.Communication.Probes.WickPrice

/-! Combining symbol prices on the common energy and joint graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {S : Sectors H} {R : Smoothing}

abbrev SplitSymbol := ℕ → ℝ × Space3 → Amp → Amp → ℂ

def symbolEntry (R : Smoothing) (ρ : ℝ) (r : Space3) (A : SplitSymbol) (n : ℕ)
    (f g : Amp) (p : ℝ × Space3) : ℂ :=
  ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) * A n p f g

def SymbolPrice (c : Constants) (S : Sectors H) (R : Smoothing) (A : SplitSymbol) : Prop :=
  ∃ B ≥ (0 : ℝ), ∀ ρ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ r : Space3,
    ∃ W : ℕ → Op H,
      (∀ (n : ℕ) (f g : Amp), Amplitude f → Amplitude g →
        ∀ y z, Graph ((S.fock c.hbar).energy.power 3) (S.expVec f) y →
          Graph ((S.fock c.hbar).energy.power 3) (S.expVec g) z →
          Integrable (symbolEntry R ρ r A n f g) ∧
            ⟪S.expVec f, W n z⟫_ℂ =
              (∫ p, symbolEntry R ρ r A n f g p) * Complex.exp (pairAmp f g)) ∧
      (∀ n, ‖W n‖ ≤ M) ∧
      ∀ v y z : H.E, Graph ((S.fock c.hbar).energy.power 3) v y →
        Graph ((S.jointEnergy c.hbar 1).power 5) v z →
        ∃ w, Tendsto (fun n => W n y) atTop (𝓝 w) ∧
          (2 ≤ ρ → ‖w‖ ≤ B * ρ^(-3:ℤ) * (1 + Real.log ρ)^B * ‖z‖)

variable {A D : SplitSymbol}

private theorem symbolDecay_mono {ρ B B' q : ℝ} (hρ : 2 ≤ ρ) (hB : B ≤ B') (hq : 0 ≤ q) :
    ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * q ≤ ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B' * q := by
  have hρ₁ : 1 ≤ ρ := (by norm_num : (1 : ℝ) ≤ 2).trans hρ
  have hwidth : 0 ≤ ρ ^ (-3 : ℤ) := zpow_nonneg (zero_le_one.trans hρ₁) _
  have hlog : 1 ≤ 1 + Real.log ρ := le_add_of_nonneg_right (Real.log_nonneg hρ₁)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog hB) hwidth) hq

theorem SymbolPrice.add (hA : SymbolPrice c S R A) (hD : SymbolPrice c S R D) :
    SymbolPrice c S R (A + D) := by
  obtain ⟨BA, hBA, hA⟩ := hA
  obtain ⟨BD, hBD, hD⟩ := hD
  refine ⟨BA + BD, add_nonneg hBA hBD, ?_⟩
  intro ρ hρ
  obtain ⟨MA, hMA, hA⟩ := hA ρ hρ
  obtain ⟨MD, hMD, hD⟩ := hD ρ hρ
  refine ⟨MA + MD, add_nonneg hMA hMD, ?_⟩
  intro r
  obtain ⟨WA, hEA, hNA, hLA⟩ := hA r
  obtain ⟨WD, hED, hND, hLD⟩ := hD r
  refine ⟨fun n => WA n + WD n, ?_, fun n => (norm_add_le _ _).trans (add_le_add (hNA n) (hND n)), ?_⟩
  · intro n f g hf hg y z hy hz
    obtain ⟨hIA, hEntryA⟩ := hEA n f g hf hg y z hy hz
    obtain ⟨hID, hEntryD⟩ := hED n f g hf hg y z hy hz
    have hEntry : symbolEntry R ρ r (A + D) n f g =
        symbolEntry R ρ r A n f g + symbolEntry R ρ r D n f g := by
      funext p
      simp only [symbolEntry, Pi.add_apply, mul_add]
    rw [hEntry]
    refine ⟨hIA.add hID, ?_⟩
    rw [add_apply, inner_add_right, hEntryA, hEntryD, integral_add' hIA hID, add_mul]
  · intro v y z hy hz
    obtain ⟨wA, hTA, hWA⟩ := hLA v y z hy hz
    obtain ⟨wD, hTD, hWD⟩ := hLD v y z hy hz
    refine ⟨wA + wD, ?_, ?_⟩
    · simpa only [add_apply] using hTA.add hTD
    · intro hρ₂
      have hPrice {B : ℝ} (hB : 0 ≤ B) (hle : B ≤ BA + BD) :
          B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * ‖z‖ ≤
            B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ (BA + BD) * ‖z‖ := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (symbolDecay_mono hρ₂ hle (norm_nonneg z)) hB
      calc
        _ ≤ ‖wA‖ + ‖wD‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ((hWA hρ₂).trans (hPrice hBA (le_add_of_nonneg_right hBD)))
          ((hWD hρ₂).trans (hPrice hBD (le_add_of_nonneg_left hBA)))
        _ = _ := by simp only [add_mul]

theorem SymbolPrice.smul (hA : SymbolPrice c S R A) (d : ℂ) :
    SymbolPrice c S R (d • A) := by
  obtain ⟨B, hB, hA⟩ := hA
  let B' := max B (‖d‖ * B)
  refine ⟨B', hB.trans (le_max_left _ _), ?_⟩
  intro ρ hρ
  obtain ⟨M, hM, hA⟩ := hA ρ hρ
  refine ⟨‖d‖ * M, mul_nonneg (norm_nonneg _) hM, ?_⟩
  intro r
  obtain ⟨W, hE, hN, hL⟩ := hA r
  refine ⟨fun n => d • W n, ?_, ?_, ?_⟩
  · intro n f g hf hg y z hy hz
    obtain ⟨hI, hEntryA⟩ := hE n f g hf hg y z hy hz
    have hEntry : symbolEntry R ρ r (d • A) n f g = d • symbolEntry R ρ r A n f g := by
      funext p
      simp only [symbolEntry, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rw [hEntry]
    refine ⟨hI.smul d, ?_⟩
    have hIntegral : (∫ p, (d • symbolEntry R ρ r A n f g) p) =
        d * ∫ p, symbolEntry R ρ r A n f g p := integral_smul d (symbolEntry R ρ r A n f g)
    rw [smul_apply, inner_smul_right, hEntryA, hIntegral, mul_assoc]
  · intro n
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hN n) (norm_nonneg d)
  · intro v y z hy hz
    obtain ⟨w, hT, hW⟩ := hL v y z hy hz
    refine ⟨d • w, ?_, ?_⟩
    · simpa only [smul_apply] using hT.const_smul d
    · intro hρ₂
      have hρ₁ : 1 ≤ ρ := (by norm_num : (1 : ℝ) ≤ 2).trans hρ₂
      have hlog : 0 ≤ 1 + Real.log ρ := add_nonneg zero_le_one (Real.log_nonneg hρ₁)
      have hFactor : 0 ≤ ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B' * ‖z‖ :=
        mul_nonneg (mul_nonneg (zpow_nonneg hρ.le _) (Real.rpow_nonneg hlog _)) (norm_nonneg _)
      calc
        ‖d • w‖ = ‖d‖ * ‖w‖ := norm_smul _ _
        _ ≤ ‖d‖ * (B * ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * ‖z‖) :=
          mul_le_mul_of_nonneg_left (hW hρ₂) (norm_nonneg _)
        _ = (‖d‖ * B) * (ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B * ‖z‖) := by simp only [mul_assoc]
        _ ≤ (‖d‖ * B) * (ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B' * ‖z‖) :=
          mul_le_mul_of_nonneg_left (symbolDecay_mono hρ₂ (le_max_left _ _) (norm_nonneg z))
            (mul_nonneg (norm_nonneg _) hB)
        _ ≤ B' * (ρ ^ (-3 : ℤ) * (1 + Real.log ρ) ^ B' * ‖z‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hFactor
        _ = _ := by simp only [mul_assoc]

end QG.Scalar.Measurements.Laboratory
