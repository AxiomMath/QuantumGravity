import QG.Scalar.Measurements.Stations.Recovery.StationRecordedRecovery
import QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial
import QG.Scalar.Measurements.Stations.Recovery.StationRecovery

/-! Amplified privacy and leakage for the original weighted record mixture. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression (pushed pushed_reduced)

set_option autoImplicit false

variable {H K : Hilbert}

/-- The finite amplified comparison to replacement at every unit input. -/
def StationPairPrivate (Φ : Channel H K) (M : Algebra K) (δ : ℝ) : Prop :=
  ∀ {n : ℕ} (A : Fin n → Fin n → Op K), (∀ i j, A i j ∈ M) → matrixBound A →
    ∀ (v : Fin n → H.E), (∑ i, ‖v i‖^2) = 1 → ∀ u : H.E, ‖u‖ = 1 →
    ‖(∑ i, ∑ j, ⟪v i, Φ.pull (A i j) (v j)⟫_ℂ) -
      (∑ i, ∑ j, ⟪v i, (⟪u,Φ.pull (A i j) u⟫_ℂ • (1 : Op H)) (v j)⟫_ℂ)‖ ≤ δ

/-- Retain every original record weight and pay the receiver comparison once. -/
theorem stationRecordedPrivacy {ι : Type} [Fintype ι] [FiniteDimensional ℂ H.E]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h₁ : ∑ i, p i = 1)
    (A : ι → Channel H K) (C : Channel H K) (M : Algebra K)
    (hC : ∀ X, C.pull X = ∑ i, (p i : ℂ) • (A i).pull X)
    {Φ : Pull H K} {η : ℝ} (hΦ : ErrorLE Φ C.pull η)
    (good : ι → Prop) (loss : ι → ℝ)
    (h : ∀ i, good i → 0 ≤ loss i ∧ StationPairPrivate (A i) M (2*loss i))
    (u : H.E) (hu : ‖u‖ = 1) {t δ : ℝ} (ht : 0 < t)
    (hbudget : 2*((∑ i, p i * (if good i then loss i else 2)) + η) ≤ t)
    (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ H.E) t ≤ δ) :
    PrivateAccess Φ M δ := by
  let ρ := Density.pure u hu
  let B (i : ι) := prepare H (pushed (A i) ρ)
  let σ := pushed C ρ
  let D := prepare H σ
  have hPrepared (F : Channel H K) (X : Op K) :
      (prepare H (pushed F ρ)).pull X = ρ.read (F.pull X) • (1 : Op H) := by
    change (pushed F ρ).read X • (1 : Op H) = _
    rw [pushed_reduced]
  have hD (X : Op K) : D.pull X = ∑ i, (p i : ℂ) • (B i).pull X := by
    calc
      _ = ρ.read (C.pull X) • (1 : Op H) := hPrepared C X
      _ = _ := by
        rw [hC]
        change readFunctional ρ (∑ i, (p i : ℂ) • (A i).pull X) • (1 : Op H) =
          ∑ i, (p i : ℂ) • (B i).pull X
        simp only [map_sum, map_smul, Finset.sum_smul, B, hPrepared, smul_smul]
        rfl
  have hBranch (i : ι) (hi : good i) : restrictedError (A i).pull (B i).pull M (2*loss i) := by
    refine stationRestrictedPure ⟨A i, fun _ => rfl⟩ ⟨B i, fun _ => rfl⟩
      (mul_nonneg zero_le_two (h i hi).1) ?_
    intro n _ X hX hBound v hv
    simpa only [B, hPrepared, ρ, pureRead (H := H)] using (h i hi).2 X hX hBound v hv u hu
  have hMixed := stationRecordedRestricted p hp h₁ A B C D M hC hD good (fun i => 2*loss i) hBranch
  have hRestricted := station_restrictedError_triangle (station_restrictedError_of_errorLE hΦ) hMixed
  have hη : 0 ≤ η := by
    obtain ⟨F, G, _, hErr⟩ := hΦ
    exact (completeError_nonneg F G Set.univ).trans hErr
  have hTotal : η + (∑ i, p i * (if good i then 2*loss i else 2)) ≤ t := by
    calc
      _ ≤ η + ∑ i, p i * (2 * (if good i then loss i else 2)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
        by_cases hi : good i <;> norm_num [hi]
      _ = η + 2 * ∑ i, p i * (if good i then loss i else 2) := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ ≤ t := by linarith only [hbudget, hη]
  have hBlank (X : Op K) : D.pull X = σ.read X • (1 : Op H) := rfl
  have hPrivacy : RestrictedPrivacy Φ M t := by
    refine ⟨hRestricted.1, σ, ?_⟩
    intro n μ τ _ _ X hX hBound
    simpa only [hBlank] using (hRestricted.2.2 n μ X hX hBound).trans hTotal
  obtain ⟨F, hF⟩ := hRestricted.1
  have hExact : Φ = F.pull := funext hF
  rw [hExact] at hPrivacy ⊢
  exact station_private_of_restricted F hPrivacy ht htδ hinfo

end QG.Scalar.Measurements.Stations
