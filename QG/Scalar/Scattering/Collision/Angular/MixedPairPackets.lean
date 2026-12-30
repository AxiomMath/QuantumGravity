import QG.Scalar.Scattering.Collision.Angular.MixedPairEvolution
import QG.Scalar.Scattering.Collision.Mixed.MixedTestValidity
import QG.Scalar.Scattering.Collision.Angular.PacketNorm

/-! Exact occupation and energy support of the canonical mixed tests. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel
variable {c : Constants} {x : Realized c}

theorem mixedTest_spin_zero (m δ : ℝ) (u : Angular) (k : Shell 2)
    (i : Spins 2) (hi : ¬mixedPairOccupation i) : mixedTest m δ u k i = 0 := by
  rw [mixedPairOccupation_two] at hi
  cases h₀ : i 0 with
  | inl a => simp [mixedTest, h₀]
  | inr a =>
    cases h₁ : i 1 with
    | inl b => exact (hi (Or.inl ⟨by cases a; exact h₀, by simp [h₁, sc]⟩)).elim
    | inr b => simp [mixedTest, h₀, h₁]

private theorem mixedTest_energy_zero (m δ : ℝ) (u : Angular) (k : Shell 2)
    (i : Spins 2) (hD : m + δ < (total k).1) : mixedTest m δ u k i = 0 := by
  have hf : (total k).1 - m ≤ ‖total k - (m, (0 : Space3))‖ :=
    (le_abs_self _).trans (by simpa only [Prod.fst_sub, Real.norm_eq_abs] using
      (norm_fst_le (total k - (m, (0 : Space3)))))
  have hn : ¬ ‖total k - (m, (0 : Space3))‖ < δ := by linarith
  cases h₀ : i 0 <;> cases h₁ : i 1 <;>
    simp [mixedTest, h₀, h₁, restWeight, hn]

private theorem total_shell_perm (k : Shell 2) (σ : Equiv.Perm (Fin 2)) :
    total (k ∘ σ) = total k :=
  Equiv.sum_comp σ (fun j => nullVec (k j))

/-- An ordered label supported on mixed spin slots lies in the exact
mixed-pair spectral subspace after packet injection. -/
theorem inject_mixed_spin_support (p : Packets x) {u : Sector 2}
    (hu : Ordered (cartesian c u))
    (hspin : ∀ k i, ¬mixedPairOccupation i → u k i = 0) :
    mixedPairProjection x (p.inject 2 u) = p.inject 2 u := by
  let ψ := p.inject 2 u
  have htwo := p.same 2 u hu
  have hother (n : ℕ) (hn : n ≠ 2) := p.others 2 u hu n hn.symm
  apply wave_extensionality x.F
  intro n
  by_cases hn : n = 2
  · subst n
    filter_upwards [mixedPairProjection_wave x 2 ψ, htwo] with k hp hk
    funext i
    rw [hp i]
    by_cases hi : mixedPairOccupation i
    · exact ite_eq_left hi
    · rw [ite_eq_right hi, hk]
      symm
      unfold symmetrize
      rw [Finset.sum_eq_zero fun σ _ => ?_, zero_div]
      unfold cartesian
      rw [hspin _ _
        (fun h => hi ((mixedPairOccupation_perm i σ).mp h)), zero_div]
  · filter_upwards [mixedPairProjection_wave x n ψ, hother n hn] with k hp hk
    funext i
    have hi : ¬mixedPairOccupation i := fun h => hn h.1
    rw [hp i, ite_eq_right hi, hk]
    rfl

/-- Ordered mixed labels retain their exact spin, count and energy support
after injection into the physical Fock space. -/
theorem inject_mixed_support (p : Packets x) {D : ℝ} {u : Sector 2}
    (hu : Ordered (cartesian c u))
    (hspin : ∀ k i, ¬mixedPairOccupation i → u k i = 0)
    (henergy : ∀ k i, D < (total k).1 → u k i = 0) :
    mixedPairProjection x (p.inject 2 u) = p.inject 2 u ∧
      boundedEnergy x D (p.inject 2 u) := by
  have htwo := p.same 2 u hu
  have hother (n : ℕ) (hn : n ≠ 2) := p.others 2 u hu n hn.symm
  constructor
  · exact inject_mixed_spin_support p hu hspin
  · apply (boundedEnergy_iff _ _).mpr
    intro n
    by_cases hn : n = 2
    · subst n
      filter_upwards [htwo] with k hk hE
      rw [hk]
      funext i
      unfold symmetrize
      simp only [Pi.zero_apply]
      suffices hz : ∀ σ : Equiv.Perm (Fin 2), cartesian c u (k ∘ σ) (i ∘ σ) = 0 by
        rw [Finset.sum_eq_zero fun σ _ => hz σ, zero_div]
      intro σ
      have he : total (c.hbar • (k ∘ σ)) = freeTotal c.hbar k := by
        rw [freeTotal_eq_total]
        exact total_shell_perm (c.hbar • k) σ
      unfold cartesian
      rw [henergy _ _ (he.symm ▸ hE), zero_div]
    · exact (hother n hn).mono fun _ hk _ => hk

/-- The canonical narrow packets use the upper endpoint of the total ball
as the lab-energy bound. -/
theorem mixedTest_inject_support (p : Packets x) (m δ : ℝ) (u : Angular)
    (hu : Ordered (cartesian c (mixedTest m δ u))) :
    mixedPairProjection x (p.inject 2 (mixedTest m δ u)) = p.inject 2 (mixedTest m δ u) ∧
      boundedEnergy x (m + δ) (p.inject 2 (mixedTest m δ u)) :=
  inject_mixed_support p hu (mixedTest_spin_zero m δ u) (mixedTest_energy_zero m δ u)

/-- At every sufficiently narrow positive radius the auxiliary phase
acts on the actual mixed packet by the bounded band exponential. -/
theorem mixedTest_collision_exp (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    {u : Angular} (hu : AngularTest u) (t : ℝ) :
    let ψ := p.inject 2 (mixedTest m δ u)
    collision x t ψ =
      NormedSpace.exp (t • (Complex.I • pairCompression p A hA (m + δ) 3)) ψ := by
  intro ψ
  obtain ⟨hp, hE⟩ := mixedTest_inject_support p m δ u (mixedTest_ordered c hm hδ hδm hu)
  exact collision_mixedPair_exp g hA hE hp t

end QG.Scalar.Scattering
