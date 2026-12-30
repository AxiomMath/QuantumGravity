import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckDyad
import QG.Scalar.Fields.Newton.Activation.NewtonDyadicNormalization

/-! The physical cone margin on the actual finite near list, with both
exterior factors, the two copies and the free term in the same units. -/

noncomputable section

open Set Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)

set_option autoImplicit false
set_option maxRecDepth 8192

set_option maxHeartbeats 3600000 in
/-- Sum the fitted scalar before the distinguished-leg terms.
The local-cone test is on the actual raw first mass and is required
only where both measured exteriors are nonzero. -/
theorem trialPlanckSum_cone {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    (hP : P.controls) (hC : 0 < C₀) (ha : a ≤ 1)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ u, Amplitude (weightAmp (labelWeight u) f)) → X 2 (toEnergy c f) →
      xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4 →
      let y := toEnergy c f
      let e := normAmp y ^ 2
      e₀ ≤ e →
      ∃ I : Finset ℕ, I.card ≤ 5 ∧
        (∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) ∧
        let γ (i : ℕ) := trialOrderedStageGamma (d.windows.stage (scale i))
        let w := newtonDyadWick d a (fun j => b j) ℓ f L
        0 < trialOrderedMarginFloor I γ ∧
        ((∀ i ∈ I, newtonGramValue d A f L i ≠ 0 →
          let z := trialOrderedShellAmplitude (scale i/L) y
          (-((normAmp z ^ 2)^2 * trialOrderedPhysicalDefect z)) ≤ (w i 1).1) →
          trialOrderedMarginFloor I γ / 2 * trialOrderedPhysicalDefect y ≤
          trialOrderedPhysicalDefect y + ∑ i ∈ I, newtonDyadValue d P f L i (w i)) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (trialPlanckDyad_cone d P hP hC ha hSmall hb hslow hℓ S hFree)
  have hma := G.scale_pos
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*c.mass*a*scale N/e₀)]
    with L hL hlarge
  intro f hf hfW hE hY y e he
  have h₀ : 4*c.mass*a*scale N ≤ L*e :=
    ((div_le_iff₀ he₀).mp hlarge).trans (mul_le_mul_of_nonneg_left he hL.le)
  have h₁ : 2*(c.mass*a) ≤ L*e := by
    have hN₀ : 1 ≤ scale N := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    linarith only [h₀,hma,mul_le_mul_of_nonneg_left hN₀ hma.le]
  obtain ⟨I,hcard,hI,_⟩ := newton_far_shell G (mul_pos hL (he₀.trans_le he))
  let γ (i : ℕ) := trialOrderedStageGamma (d.windows.stage (scale i))
  refine ⟨I,hcard,hI,trialOrderedMarginFloor_pos I γ (fun _ _ => trialOrderedStageGamma_pos _),?_⟩
  intro hlower
  have hy := (amplitude_norm_of_X hE).1
  let s (i : ℕ) := scale i/L
  let Q (i : ℕ) := newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L
  have hs (i : ℕ) : 0 < s i := div_pos (pow_pos (by norm_num : (0:ℝ) < 2) i) hL
  have hQ (i : ℕ) : |Q i| ≤ 1 := by
    unfold Q newtonActivationValue
    exact abs_newtonActivationSymbol_le _ _ _
  have hlate (i : ℕ) (hi : i ∈ I) : N ≤ i := by
    by_contra! hi'
    have hi₀ : scale i < scale N := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hi'
    have h₄ : L*e/4 ≤ c.mass*a*scale i := ((hI i).mp hi).1
    linarith only [h₄,h₀,mul_lt_mul_of_pos_left hi₀ hma]
  have ht (i : ℕ) (hi : i ∈ I) :=
    hN i (hlate i hi) hL hf hfW hE hY (hlower i hi)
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
  have h := trialOrderedSoftSum_profile_cone I hy (c.mass*a) AnnularFrame.chi s Q γ T
    (fun i _ => hs i) (fun i _ => hQ i) (fun i _ => trialOrderedStageGamma_mem_Icc _)
    hpart hbound
  refine h.trans_eq (congrArg (trialOrderedPhysicalDefect y + ·) (Finset.sum_congr rfl ?_))
  intro i hi
  rw [show T i = (ht i hi).choose from dite_eq_left hi]
  exact (ht i hi).choose_spec.1.symm

end QG.Scalar.Scattering
