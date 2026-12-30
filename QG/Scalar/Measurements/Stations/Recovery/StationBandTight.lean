import QG.Scalar.Measurements.NullFaces.Operators.FaceBandwiseChart
import QG.Scalar.Measurements.Stations.QuantumFields.StationDyadicList

/-! Bandwise incident tightness using unused occupations only at radii
at least one, and dyadic data for the unused basis tail. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open private faceBandwise_unused_orthonormal from QG.Scalar.Measurements.NullFaces.Operators.FaceBandwiseCoherent

set_option autoImplicit false

/-- The unused-occupation estimate is needed only at the radius
`max 1 (E / η)` chosen by the incident tightness argument. -/
theorem stationInputTightness_of_bandwise
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b C : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}
    {H₀ : QG.ScalarModel.Null.Harmonics} {positive : Bool}
    (w : Field x) (J : Inverse H₀ D positive C) (W : ℝ)
    (hUnused : ∀ R ≥ (1 : ℝ), ∀ η > (0 : ℝ), ∃ a > (0 : ℝ),
      ∃ M : FaceBandwiseOneBody c.hbar R a, ∀ᶠ L : ℝ in atTop,
        ∀ ρ ∈ Promise w J L W, ∀ n,
          (ρ.read (faceFamilyOccupation x.F M.unused (Finset.range n))).re ≤ η) :
    FaceInputTightness w J W := by
  intro τ hτ
  let η : ℝ := τ / 9
  have hη : 0 < η := by dsimp [η]; positivity
  let E : ℝ := c.hbar * W / b
  let R : ℝ := max 1 (E / η)
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hHigh : E / R ≤ η := by
    have h := (div_le_iff₀ hη).mp (le_max_right (1 : ℝ) (E / η))
    exact (div_le_iff₀ hR).mpr (by simpa only [mul_comm] using h)
  obtain ⟨a, ha, B, hB⟩ := hUnused R hR₁ η hη
  let M := faceBandwiseChart x.F B
  obtain ⟨N, hN⟩ := exists_nat_gt (E / (a * η))
  have hCap : E / (a * (N + 1 : ℕ)) ≤ η := by
    have hQ : 0 < a * ((N + 1 : ℕ) : ℝ) := by positivity
    apply (div_le_iff₀ hQ).mpr
    calc
      E ≤ (N : ℝ) * (a * η) := ((div_lt_iff₀ (mul_pos ha hη)).mp hN).le
      _ ≤ ((N + 1 : ℕ) : ℝ) * (a * η) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (mul_nonneg ha.le hη.le)
      _ = η * (a * (N + 1 : ℕ)) := by ring
  let K := faceFockModeSpace x.F M.retained N
  let : FiniteDimensional ℂ K := faceFockModeSpace_finite x.F M.retained N
  let o : K := ⟨x.F.o, faceFockModeSpace_vacuum x.F M.retained M.valid N⟩
  let : Nontrivial K := nontrivial_of_ne o 0 (by
    intro h
    have ho : x.F.o = 0 := congrArg Subtype.val h
    have hNorm := vacuum_unit x.F
    rw [ho, inner_zero_left] at hNorm
    exact zero_ne_one hNorm)
  obtain ⟨hn, I, hI⟩ := faceRegister_of_finite_subspace K
  refine ⟨_, hn, I, ?_⟩
  filter_upwards [hB] with L hL ρ hρ
  rw [hI]
  exact (faceBandwiseMode_tail (F := x.F) M c.quantum.le hR ha N ρ hρ.1 (hL ρ hρ)).trans
    (by dsimp [η] at hHigh hCap ⊢; linarith)

/-- The tail identification from `stationDyadicList_exists` gives dyadic
support and energy bounds for every unused mode. Orthonormality comes
from the bandwise chart's one-body decomposition. -/
theorem stationDyadicList_data {hbar R R' a : ℝ}
    (b : HilbertBasis ℕ ℂ (faceOneBodyBand {k : Space3 | hbar * ‖k‖ ≤ R})) (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ R' ∧
      ∀ᵐ k ∂volume, faceDyadicSymbol hbar R' k ≠ w i → frameRep (b i) k = 0)
    {n : ℕ} {M : FaceBandwiseOneBody hbar R a}
    (hTail : ∀ j, M.unused j = frameRep (b (n + j))) :
    (∀ j, 0 < w (n + j)) ∧
    (∀ j, ∀ᵐ k ∂volume, faceDyadicSymbol hbar R' k ≠ w (n + j) → M.unused j k = 0) ∧
    (∀ j, w (n + j) ≤ R') ∧
    (∀ i j, pairAmp (M.unused i) (M.unused j) = if i = j then 1 else 0) := by
  refine ⟨fun j => (hw (n + j)).1, ?_, fun j => (hw (n + j)).2.1,
    faceBandwise_unused_orthonormal M⟩
  intro j
  rw [hTail j]
  exact (hw (n + j)).2.2

end QG.Scalar.Measurements.Stations
