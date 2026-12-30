import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourUncutContact
import QG.Scalar.Scattering.DatedPackets.DatedGapSpectator
import QG.Scalar.Scattering.DatedPackets.DatedGapSymmetry
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint

/-! Coherent adjacent blocks of the uncompressed physical colour contact. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- The upward matrix of the owning-cell kernel, in the original spectator measure. -/
def idealColourContact (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H) (m n : ℕ) (x y : H.E) : ℂ :=
  ∫ p, wickVertexShellFramedKernel C c R ρ (wickVertexDyadicStageLength (w.J n))
    (idealColourCutRadius w n) (w.I n) (S.wave (2+m) x) (S.wave (1+m) y) p
    ∂relativeEntry_wickShellMeasure m

private theorem idealColourContact_cartesian
    (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (m n : ℕ) (x y : H.E) :
    idealColourContact C R ρ w S m n x y =
      ∫ p, cartesianShellContact c R ρ (wickVertexDyadicStageLength (w.J n))
        (idealColourCutRadius w n) (S.wave (2+m) x) (S.wave (1+m) y) p
          ∂relativeEntry_wickShellMeasure m :=
  integral_congr_ae (rareReturn_framedShell_cartesianContact C c R ρ hρ₀ hρ₁
    (zero_lt_one.trans_le (idealColourCut_stage w n).1)
    (zero_lt_one.trans_le (idealColourCut_radius_one w n)) (w.I n) (w.covers n) _ _)

/-- The square roots in the two removal maps leave exactly the original
spectator exponential pairing, with weight `(pairAmp a b)^m / m!`. -/
theorem idealColourContact_spectator
    (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (m n : ℕ) {a b : Amp}
    (ha : Amplitude a) (hb : Amplitude b) :
    idealColourContact C R ρ w S m n (datedGapPower S (2+m) a) (datedGapPower S (1+m) b) =
      (pairAmp a b ^ m / m.factorial) *
        idealColourContact C R ρ w S 0 n (datedGapPower S 2 a) (datedGapPower S 1 b) := by
  have hWave (k : ℕ) {f : Amp} (hf : Amplitude f) :
      S.wave k (datedGapPower S k f) =ᵐ[volume] exponentialSector f k :=
    (orderedCount_wave_same S k _).trans (S.exponential hf k)
  rw [idealColourContact_cartesian C R ρ hρ₀ hρ₁, idealColourContact_cartesian C R ρ hρ₀ hρ₁,
    ← exponential_inner]
  exact datedGap_spectator c R ρ _ _ m ha hb _ _ _ _
    (hWave (2+m) ha) (hWave (1+m) hb) (hWave 2 ha) (hWave 1 hb)

private theorem idealColourContact_reverse_zero
    (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (m n : ℕ) (a b : Amp) :
    idealColourContact C R ρ w S m n (datedGapPower S (1+m) a) (datedGapPower S (2+m) b) = 0 := by
  rw [idealColourContact_cartesian C R ρ hρ₀ hρ₁]
  exact datedGap_spectator_zero c R ρ _ _ _ _
    (Or.inl (orderedCount_wave_other S (by omega : 2+m ≠ 1+m) _))

private theorem idealColourContact_selfAdjoint (s : ℝ) (K : H.E → H.E → ℂ) (A : Op H)
    (hA : ∀ u v, ⟪u, A v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) :
    IsSelfAdjoint A := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ
  rw [← inner_conj_symm, hA, hA, map_mul, Complex.conj_ofReal, map_add, Complex.conj_conj, add_comm]

/-- After the actual Haar, scalar sign and antiunitary mate projection, both
adjacent orientations retain the same spectator weight in bra-ket order. -/
theorem idealColourContact_projected_blocks
    (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (m n : ℕ) (A B : Op H)
    (hA : ∀ x y, ⟪x, A y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
      (idealColourContact C R ρ w S m n x y + conj (idealColourContact C R ρ w S m n y x)))
    (hB : ∀ x y, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
      (idealColourContact C R ρ w S 0 n x y + conj (idealColourContact C R ρ w S 0 n y x)))
    {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    let U := wickVertexDyadic_physicalSymmetry S A
    let V := wickVertexDyadic_physicalSymmetry S B
    let z := pairAmp a b ^ m / m.factorial
    (⟪datedGapPower S (2+m) a, U (datedGapPower S (1+m) b)⟫_ℂ =
      z * ⟪datedGapPower S 2 a, V (datedGapPower S 1 b)⟫_ℂ) ∧
    (⟪datedGapPower S (1+m) a, U (datedGapPower S (2+m) b)⟫_ℂ =
      z * ⟪datedGapPower S 1 a, V (datedGapPower S 2 b)⟫_ℂ) := by
  intro U V z
  have hLift : DatedGapLift S m A B := by
    intro f g hf hg
    rw [hA, hB, idealColourContact_reverse_zero C R ρ hρ₀ hρ₁,
      idealColourContact_reverse_zero C R ρ hρ₀ hρ₁,
      idealColourContact_spectator C R ρ hρ₀ hρ₁ w S m n hf hg, datedGapPower_inner S m hf hg,
      exponential_inner]
    simp only [map_zero, add_zero]
    ring
  have hUp {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      ⟪datedGapPower S (2+m) f, U (datedGapPower S (1+m) g)⟫_ℂ =
        (pairAmp f g ^ m / m.factorial) * ⟪datedGapPower S 2 f, V (datedGapPower S 1 g)⟫_ℂ := by
    have h := hLift.symmetry f g hf hg
    rwa [datedGapPower_inner S m hf hg, exponential_inner] at h
  refine ⟨hUp ha hb, ?_⟩
  have hU : IsSelfAdjoint U :=
    wickVertexDyadic_physicalSymmetry_selfAdjoint S _ (idealColourContact_selfAdjoint _ _ _ hA)
  have hV : IsSelfAdjoint V :=
    wickVertexDyadic_physicalSymmetry_selfAdjoint S _ (idealColourContact_selfAdjoint _ _ _ hB)
  have hSwap (D : Op H) (hD : IsSelfAdjoint D) (u v : H.E) :
      ⟪u, D v⟫_ℂ = conj ⟪v, D u⟫_ℂ := by
    rw [inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD u v).symm
  rw [hSwap U hU, hUp hb ha, map_mul, ← hSwap V hV]
  simp only [z, map_div₀, map_pow, map_natCast, pair_conj]

end QG.Scalar.Dynamics.Radiation
