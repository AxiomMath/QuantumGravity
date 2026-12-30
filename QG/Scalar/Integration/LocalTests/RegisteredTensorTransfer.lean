import QG.Scalar.Integration.LocalTests.RegisteredTensorMeasure
import QG.Scalar.Integration.LocalTests.RegisteredTensorLinear
import QG.Scalar.Integration.LocalTests.RegisteredTensorDaughters

/-! The normalized TT dyads on the labelled one- and two-leg spaces.
The whole incident low TT subspace is isometric. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.Removal
open Fields.ScalarConversion (lowBand closedLowBand)
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem total_ae {P : Modes 1 → Prop} (h : ∀ᵐ z ∂dm 1, P z) :
    ∀ᵐ z ∂dm 2, ∀ d : Component, P (fun _ => z.1 0 + z.1 1, fun _ => d) := by
  have he : ∀ᵐ k : Shell 1 ∂volume, ∀ t : Spins 1, P (k, t) :=
    (Measure.ae_ae_of_ae_prod h).mono fun _ hq => ae_count_iff.mp hq
  have ht := total_quasiMeasurePreserving.ae he
  change ∀ᵐ z ∂(volume : Measure (Shell 2)).prod (count : Measure (Spins 2)), _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz d
  exact hz (fun _ => d)

private def pairLinear {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Lp ℂ 2 (dm 1) →ₗ[ℂ] Lp ℂ 2 (dm 2) where
  toFun := pair ha j
  map_add' u v := by
    apply Lp.ext
    filter_upwards [pair_read ha j (u + v), pair_read ha j u, pair_read ha j v,
      Lp.coeFn_add (pair ha j u) (pair ha j v), total_ae (Lp.coeFn_add u v)] with z hw hu hv he h
    let p := z.1 0 + z.1 1
    have hRead : readOne (u + v) p = readOne u p + readOne v p := funext h
    change pair ha j (u + v) z = _
    rw [hw, he, Pi.add_apply, hu, hv]
    let A := column a j p (z.1 0) z.2
    change A (readOne (u + v) p) = A (readOne u p) + A (readOne v p)
    rw [hRead, map_add]
  map_smul' t u := by
    apply Lp.ext
    filter_upwards [pair_read ha j (t • u), pair_read ha j u, Lp.coeFn_smul t (pair ha j u),
      total_ae (Lp.coeFn_smul t u)] with z hw hu he h
    let p := z.1 0 + z.1 1
    have hRead : readOne (t • u) p = t • readOne u p := funext h
    change pair ha j (t • u) z = (t • pair ha j u) z
    rw [hw, he, Pi.smul_apply, hu]
    let A := column a j p (z.1 0) z.2
    change A (readOne (t • u) p) = t • A (readOne u p)
    rw [hRead, map_smul]

/-- Cartesian one-to-two conversion before the stage and frequency cuts. -/
def transfer {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2) :=
  (pairLinear ha j).mkContinuous 1 fun u => by
    rw [one_mul]
    exact pair_norm_le ha j u

theorem transfer_read {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    ∀ᵐ k : Shell 2 ∂volume, ∀ s : Spins 2, transfer ha j u (k, s) = readTwo a j u (k, s) :=
  (Measure.ae_ae_of_ae_prod (pair_read ha j u)).mono fun _ h => ae_count_iff.mp h

theorem transfer_norm_le {a : ℝ} (ha : 0 < a) (j : ℕ) : ‖transfer ha j‖ ≤ 1 :=
  (transfer ha j).opNorm_le_bound zero_le_one fun u => by
    rw [one_mul]
    exact pair_norm_le ha j u

/-- Isometry on every physical low tensor, with the scalar coordinate excluded. -/
theorem transfer_isometry {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1))
    (hu : ∀ᵐ p : Space3 ∂volume, readOne u p ≠ 0 →
      p ∈ lowBand a j ∧ Screen p (readOne u p) ∧ readOne u p sc = 0) :
    ‖transfer ha j u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖pair ha j u‖ ^ 2 = _
  rw [pair, (two_mode_norm ha j u).choose_spec, ← (one_mode_integral_sq u).2]
  apply integral_congr_ae
  filter_upwards [hu] with p hp
  have fixed : incident a j p (readOne u p) = readOne u p := by
    by_cases hz : readOne u p = 0
    · funext d
      by_cases h : p ∈ lowBand a j <;> simp [incident, h, hz, trialScreenProject]
    obtain ⟨h, hs, h₀⟩ := hp hz
    have hc : p ∈ closedLowBand a j := ⟨h.1.le, h.2.le⟩
    funext d
    simp only [incident, ite_eq_left h, project_fixed (low_ne_zero ha hc) hs]
    split
    · subst d
      exact h₀.symm
    · rfl
  rw [fixed]
  rfl

/-- The simultaneous representative is symmetric, lies on both daughter
screens and is supported at the required species and shell frequencies. -/
theorem transfer_output {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    let v := readTwo a j u
    ⇑(transfer ha j u) =ᵐ[dm 2] v ∧ ∀ (k : Shell 2) (s : Spins 2),
      (∀ σ : Equiv.Perm (Fin 2), v (k ∘ σ, s ∘ σ) = v (k, s)) ∧
      (∀ i, Screen (k i) (fun d => v (k, Function.update s i d))) ∧
      (v (k, s) ≠ 0 → k 0 + k 1 ∈ lowBand a j ∧
        ∀ i, s i ≠ sc ∧ k i ∈ Fields.ScalarConversion.annulus a j) := by
  intro v
  refine ⟨pair_read ha j u, ?_⟩
  intro k s
  let p := k 0 + k 1
  let w := incident a j p (readOne u p)
  refine ⟨?_, profile_screen a j w k s, fun h => ⟨?_, profile_support ha j w k s h⟩⟩
  · intro σ
    have he : (k ∘ σ) 0 + (k ∘ σ) 1 = p := by
      simpa only [Fin.sum_univ_two, Function.comp_apply] using Equiv.sum_comp σ k
    rw [show v (k ∘ σ, s ∘ σ) =
      profile a j p ((k ∘ σ) 0) w (s ∘ σ) by simp only [v, readTwo, outgoing, he, w]]
    have h := profile_perm a j w k s σ
    rw [he] at h
    exact h
  · by_contra hn
    exact h (by simp [v, readTwo, outgoing, incident, hn, profile, raw, contraction])

end QG.Scalar.Integration.RegisteredTensor
