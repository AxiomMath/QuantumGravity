import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeries
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWaveExterior

/-! Exact Fourier identity and uniform weighted exterior bounds for the full grazing series. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Set MeasureTheory
open scoped SchwartzMap

open private complexFourierCLM from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ

theorem pilotGrazingSeries_exterior {τ : Type} (k : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {V : ℝ} (hV : 0 ≤ V) (j m : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (y p : Space3) (Z : Mat) (q : ℕ → τ → Poly)
      (g : ℕ → τ → 𝓢(Space3, ℂ)),
    ‖p‖ ≤ V →
    (∀ i ≤ k, ∀ d, (∀ x : Space3, g i d x = pilotGrazingEval Z (q i d) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i d) ≤ S j) →
    ∀ a, ∃ f : 𝓢(Space3, ℂ), (∀ z, f z = pilotGrazingSeries l y p Z q k a z) ∧
    (∀ u, faceFlatComplexFourier f u =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-u) y *
        ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (u-l^2 • p))) ∧
    ∀ P > (0:ℝ), ∀ U : Set Space3, MeasurableSet U →
    ((∀ z ∈ U, P ≤ l * ‖z-y‖) →
      IntegrableOn (fun z => ((1+l * ‖z-y‖)^j * ‖f z‖)^2) U ∧
      (∫ z in U, ((1+l * ‖z-y‖)^j * ‖f z‖)^2) ≤ (A/P^m)^2) ∧
    ((∀ u ∈ U, P ≤ l⁻¹ * ‖u-l^2 • p‖) →
      IntegrableOn (fun u => ((1+‖u‖/l^2)^j * ‖faceFlatComplexFourier f u‖)^2) U ∧
      (∫ u in U, ((1+‖u‖/l^2)^j * ‖faceFlatComplexFourier f u‖)^2) ≤ (A/P^m)^2) := by
  let S' (r : ℕ × ℕ) := ((k : ℝ)+1) * S r
  have hS' (r : ℕ × ℕ) : 0 ≤ S' r := mul_nonneg (by positivity) (hS r)
  obtain ⟨A, hA, hExterior⟩ := pilotGrazingWave_exterior S' hS' hV j m
  refine ⟨A, hA, ?_⟩
  intro l hl y p Z q g hp hg a
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let coeff (i : ℕ) := (l⁻¹)^i
  let e : 𝓢(Space3, ℂ) := ∑ i ∈ Finset.range (k+1), coeff i • g i a
  let envelope (x : Fin 3 → ℝ) :=
    ∑ i ∈ Finset.range (k+1), ((coeff i : ℝ) : ℂ) * pilotGrazingEval Z (q i a) x
  have he (x : Space3) : e x = envelope (fun i => x i) := by
    simp only [e, envelope, sum_apply, smul_apply, Complex.real_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a).1 x]
  have hSem (r : ℕ × ℕ) : schwartzSeminormFamily ℝ Space3 ℂ r e ≤ S' r := by
    let v := schwartzSeminormFamily ℝ Space3 ℂ r
    change v (∑ i ∈ Finset.range (k+1), coeff i • g i a) ≤ _
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), v (coeff i • g i a) :=
        Finset.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) _ _
      _ ≤ ∑ _i ∈ Finset.range (k+1), S r := by
        apply Finset.sum_le_sum
        intro i hi
        have hc : ‖coeff i‖ ≤ 1 := by
          rw [show coeff i = (l⁻¹)^i from rfl, norm_pow,
            Real.norm_of_nonneg (inv_nonneg.mpr hl₀.le)]
          exact pow_le_one₀ (inv_nonneg.mpr hl₀.le) (inv_le_one_of_one_le₀ hl)
        rw [map_smul_eq_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc).trans
          ((hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a).2 r)
      _ = _ := by simp [S']
  obtain ⟨f, hf, hFourier⟩ := pilotGrazingWave_fourier hl₀ y (l^2 • p) envelope e he
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z
    rw [hf z, pilotGrazingWave, pilotGrazingSeries]
    dsimp only [envelope]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pilotGrazingWave, coeff, Complex.ofReal_pow]
    ring
  · intro u
    rw [hFourier u]
    congr 1
    let x := l⁻¹ • (u-l^2 • p)
    change complexFourierCLM (∑ i ∈ Finset.range (k+1), coeff i • g i a) x =
      ∑ i ∈ Finset.range (k+1), ((l⁻¹ : ℝ) : ℂ)^i * complexFourierCLM (g i a) x
    simp only [map_sum, map_smul, sum_apply, smul_apply, Complex.real_smul, coeff, Complex.ofReal_pow]
  · intro P hP U hU
    have hScale : l ≤ l^2 := by
      simpa only [pow_two] using le_mul_of_one_le_right hl₀.le hl
    have hMomentum : ‖l^2 • p‖ ≤ V * l^2 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l), mul_comm (l^2)]
      exact mul_le_mul_of_nonneg_right hp (sq_nonneg l)
    exact hExterior hl₀ hScale hP y (l^2 • p) envelope e f hMomentum hSem he hf U hU

end QG.Scalar.Measurements.Stations
