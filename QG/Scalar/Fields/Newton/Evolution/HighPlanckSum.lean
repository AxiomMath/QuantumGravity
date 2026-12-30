import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum

/-! The signed Planck cone bound on the moving high near list. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Scalar.Laboratory (newtonSignedValue)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

/-- Sum the signed values over the supplied near list. The local cone
edge is needed only where the physical flux exceeds half the energy
and both measured exteriors are active. -/
theorem high_planck_sum {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (hP : P.controls) (hC : 0 < C₀) (ha : a ≤ 1)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ u, Amplitude (weightAmp (labelWeight u) f)) → X 2 (toEnergy c f) →
      xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4 →
      let y := toEnergy c f
      let e := normAmp y ^ 2
      L^(99/100:ℝ)/4 ≤ L*e →
      ∀ I : Finset ℕ,
        (∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) →
        let γ (i : ℕ) := trialOrderedStageGamma (d.windows.stage (scale i))
        let w := newtonDyadWick d a (fun j => b j) ℓ f L
        (e/2 < ‖flux y‖ → ∀ i ∈ I, newtonGramValue d A f L i ≠ 0 →
          let z := trialOrderedShellAmplitude (scale i/L) y
          (-((normAmp z ^ 2)^2 * trialOrderedPhysicalDefect z)) ≤ (w i 1).1) →
        trialOrderedMarginFloor I γ / 2 * (e - ‖flux y‖) ≤
          e + (∑ i ∈ I, newtonSignedValue d P f L i) - ‖flux y‖ := by
  classical
  have hStage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((trialPlanckDyad_cone d P hP hC ha hSmall hb hslow hℓ S hFree).and
      ((hℓ.comp hStage).eventually_ge_atTop 1))
  have hma := mul_pos (planck_pos c) A.a_pos
  have hGrowth := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_ge_atTop
    (16*c.mass*a*scale N)
  filter_upwards [eventually_gt_atTop (0:ℝ), hGrowth] with L hL hLarge
  intro f hf hfW hE hY y e he I hI γ w hEdge
  have h₀ : 4*c.mass*a*scale N ≤ L*e := by linarith only [hLarge, he]
  have h₁ : 2*(c.mass*a) ≤ L*e := by
    have hN₀ : 1 ≤ scale N := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    linarith only [h₀, hma, mul_le_mul_of_nonneg_left hN₀ hma.le]
  have hy := (amplitude_norm_of_X hE).1
  let s (i : ℕ) := scale i/L
  let Q (i : ℕ) := newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L
  have hs (i : ℕ) : 0 < s i := div_pos (pow_pos (by norm_num : (0:ℝ) < 2) i) hL
  have hQ (i : ℕ) : |Q i| ≤ 1 := by
    unfold Q newtonActivationValue
    exact abs_newtonActivationSymbol_le _ _ _
  have hLate (i : ℕ) (hi : i ∈ I) : N ≤ i := by
    by_contra! hi'
    have hi₀ : scale i < scale N := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hi'
    have h₄ : L*e/4 ≤ c.mass*a*scale i := ((hI i).mp hi).1
    linarith only [h₄, h₀, mul_lt_mul_of_pos_left hi₀ hma]
  have hLower (i : ℕ) (hi : i ∈ I) (hActive : newtonGramValue d A f L i ≠ 0) :
      let z := trialOrderedShellAmplitude (s i) y
      (-((normAmp z ^ 2)^2 * trialOrderedPhysicalDefect z)) ≤ (w i 1).1 := by
    rcases le_or_gt ‖flux y‖ (e/2) with hFlux | hFlux
    · exact trialPlanckLower d P hP hSmall hL hf hE hY hFlux i (hN i (hLate i hi)).2 hActive 1
    · exact hEdge hFlux i hi hActive
  have ht (i : ℕ) (hi : i ∈ I) :=
    (hN i (hLate i hi)).1 hL hf hfW hE hY (hLower i hi)
  let T (i : ℕ) := if hi : i ∈ I then (ht i hi).choose else 0
  have hbound (i : ℕ) (hi : i ∈ I) :
      let z := trialOrderedShellAmplitude (s i) y;
      -(1 - γ i / 2) * ((normAmp z ^ 2)^2 * trialOrderedPhysicalDefect z) ≤ T i := by
    rw [show T i = (ht i hi).choose from dite_eq_left hi]
    exact (ht i hi).choose_spec.2
  have hpart : ∑ i ∈ I, AnnularFrame.chi (e/(s i * (c.mass*a)))^2 ≤ 1 := by
    refine le_of_eq (Eq.trans ?_ (newton_near_partition hma h₁ I hI))
    apply Finset.sum_congr rfl
    intro i _
    have hr : 0 < scale i := by unfold scale; positivity
    have hm := planck_pos c
    have hₐ := A.a_pos
    have : e/(s i * (c.mass*a)) = L*e/(c.mass*a)/scale i := by
      unfold s
      field_simp
    rw [this]
  have hCone := trialOrderedSoftSum_profile_cone I hy (c.mass*a) AnnularFrame.chi s Q γ T
    (fun i _ => hs i) (fun i _ => hQ i) (fun i _ => trialOrderedStageGamma_mem_Icc _)
    hpart hbound
  refine hCone.trans_eq ?_
  calc
    _ = trialOrderedPhysicalDefect y + (∑ i ∈ I, newtonSignedValue d P f L i) := by
      apply congrArg (trialOrderedPhysicalDefect y + ·)
      apply Finset.sum_congr rfl
      intro i hi
      rw [show T i = (ht i hi).choose from dite_eq_left hi]
      exact (ht i hi).choose_spec.1.symm
    _ = _ := by
      change e - ‖flux y‖ + (∑ i ∈ I, newtonSignedValue d P f L i) = _
      ring

end QG.Scalar.Fields
