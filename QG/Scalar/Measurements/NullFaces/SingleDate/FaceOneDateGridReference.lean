import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateGridInformation
import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeReferenceLimit

/-! The actual countable dyads give a bound on all native reference tests,
with the whole-mean and original marked component estimates as inputs. -/

noncomputable section

open scoped Classical ENNReal

namespace QG.Scalar.Laboratory.OneDateOrdinaryGuard

open QG.ScalarModel QG.Boson QG.Witness
open ReferenceCompression

variable {H : Hilbert} {hbar : ℝ} (G : OneDateOrdinaryGuard) (F : Fock H hbar)

/-- The arbitrary-reference bound uses the literal normalized input
dyads and the same accessible extraction on every finite head. The
constant is uniform in the state, algebra, reference and extraction. -/
theorem gridReferenceInformationBound (ratio K Kinfo : ℝ)
    (hratio : 1 ≤ ratio) (hK : 0 ≤ K) (hInfo : 1 ≤ Kinfo) :
    ∃ C ≥ 0, ∀ {M : Algebra H} {ρ : State H} {B m μ : ℝ},
      1 ≤ B → 1 ≤ m → 0 < μ → B ≤ ratio * m →
      MeanBound ρ (G.lowerSpectrum F) (K * m) →
      (∀ j : Bool × ℕ, 0 < dyadMass ρ (G.gridDyad F j.1 j.2) →
        ∀ (ρ' : State H) (I' : ℝ≥0∞),
        (∀ T, dyadRead ρ (G.gridDyad F j.1 j.2) T =
          (dyadMass ρ (G.gridDyad F j.1 j.2) : ℂ) * ρ'.read T) →
        Comm.referenceTest M ρ' I' →
        I' ≤ ENNReal.ofReal (Kinfo * oneDateComponentProfile B m j.1 ((2 : ℝ)^j.2))) →
      ∀ {I : ℝ≥0∞}, Comm.referenceTest M ρ I → I ≤ ENNReal.ofReal (C * m ^ (65/32 : ℝ)) := by
  obtain ⟨C, hC, hFinite⟩ := G.gridFiniteReferenceInformationBound F ratio K Kinfo hratio hK hInfo
  refine ⟨C, hC, ?_⟩
  intro M ρ B m μ hB hm hμ hBm hMean hComponent I hI
  obtain ⟨R, L, X, ω, hρ, n, E, Y, D, Λ, τ, hD, hprod, hτ, hτI⟩ := hI
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis ℂ R.E
  let _ := QG.Registration.countableBasisIndex b
  choose L' hX using fun q : Finset κ => hasSplit H (flaggedSpace (referenceHead b q))
  choose E' hY using fun q : Finset κ => hasSplit (Dits n) (flaggedSpace (referenceHead b q))
  let X' (q : Finset κ) := Classical.choice (hX q)
  let Y' (q : Finset κ) := Classical.choice (hY q)
  apply quantumInfo_le_of_finite_heads b Y E' Y' hτI
  intro q V hV
  let Q := headChannel b q
  exact hFinite (X' q) (Y' q) D (extract (X' q) (Y' q) D) hD
    (extract_action (X' q) (Y' q) D) (pushed_left X (X' q) Q hρ)
    (pushed_extraction X Y (X' q) (Y' q) D Λ Q hprod hτ) hV hB hm hμ hBm hMean
    (fun j hp _ ρ' _ I' _ _ hField _ _ hRef => hComponent j hp ρ' I' hField hRef)

end QG.Scalar.Laboratory.OneDateOrdinaryGuard
