import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckSoft
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckGrams
import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad
import QG.Scalar.Fields.Newton.Spin.NewtonWickLimit

/-! The cone bound at the exact six Wick values on a physical dyad. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)
open private opening_radii from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit

set_option autoImplicit false
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A (fun j => b j) ℓ C₀)

set_option maxHeartbeats 1400000 in
/-- For every sufficiently late shell the only remaining pointwise lower estimate is
`sp:II:local-cone`, on the first unsaturated edge. The middle value includes both
polynomials and both reserve Grams. -/
theorem trialPlanckDyad_cone (hP : P.controls) (hC : 0 < C₀) (ha : a ≤ 1)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) :
    ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ}, 0 < L → ∀ {f : Amp}, Amplitude f →
      (∀ u, Amplitude (weightAmp (labelWeight u) f)) → X 2 (toEnergy c f) →
      xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4 →
      let y := trialOrderedShellAmplitude (scale i/L) (toEnergy c f)
      let w := newtonDyadWick d a (fun j => b j) ℓ f L i
      (newtonGramValue d A f L i ≠ 0 →
        -((normAmp y ^ 2)^2 * trialOrderedPhysicalDefect y) ≤ (w 1).1) →
      ∃ T : ℝ, newtonDyadValue d P f L i w =
        scale i/L * (trialOrderedEnergyProfile (c.mass*a) AnnularFrame.chi (normAmp y ^ 2) *
          newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L)^2 * T ∧
        -(1 - trialOrderedStageGamma (d.windows.stage (scale i)) / 2) *
          ((normAmp y ^ 2)^2 * trialOrderedPhysicalDefect y) ≤ T := by
  have hstage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [eventually_ge_atTop m,hstage.eventually (trialPlanckBudgets hb hslow),
    (hℓ.comp hstage).eventually_ge_atTop 1] with i hi hB hw
  intro L hL f hf hfW hE hY y w hlower
  let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
  let β (j : ℕ) := (b j:ℝ)
  have hₐ := A.a_pos
  have hm := planck_pos c
  have hr : 0 < scale i := by unfold scale; positivity
  have hs := div_pos hr hL
  have he := (amplitude_norm_of_X hE).1
  have hy : Amplitude y := trialOrderedShellAmplitude_valid hs he
  have hy' : normAmp y ^ 2 = L / scale i * normAmp (toEnergy c f)^2 := by
    rw [← inv_div,← (trialOrderedShellAmplitude_scaling hs he).1,inv_mul_cancel_left₀ hs.ne']
  rw [newtonDyadValue, dite_eq_left hi, newtonGramTerm]
  by_cases hActive : newtonGramValue d A f L i = 0
  · refine ⟨0,by rw [hActive]; ring,?_⟩
    have hD := (trialOrderedMeasured_bounds hy (Θ := fun _ => 1) measurable_const
      (fun _ => ⟨zero_le_one,le_rfl⟩)).2.1.1
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (sub_nonneg.mpr (by linarith only [(trialOrderedStageGamma_mem_Icc j).2])))
      (mul_nonneg (sq_nonneg _) hD)
  have hMass : movingOrderedWaitTaylorMassProfile c a
      (L/scale i * normAmp (toEnergy c f)^2) ≠ 0 :=
    left_ne_zero_of_mul (show movingOrderedWaitTaylorMassProfile c a
      (L/scale i * normAmp (toEnergy c f)^2) *
      newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L ≠ 0
      from hActive)
  have hW (q : ℝ) (hq : q = 1 ∨ q = 2) : |(w q).1| ≤ P.b₀*a^3 ∧
      |(w q).2.1| ≤ (4*c.mass*a)^3 ∧ |(w q).2.2| ≤ (4*c.mass*a)^3 / β j := by
    have hcap := newton_wick_margin hₐ (opening_radii hSmall).1 β ℓ j hw hL hr hf hE hY hMass q
    exact ⟨hcap.trans (half_le_self (by positivity [P.positive])),
      trialPlanckGrams S hFree hₐ β ℓ (P.start.trans j.property) (P.lower j j.property)
        (P.upper j j.property) (P.widths j j.property) hL hr hf hfW he hMass q hq⟩
  have hv : normAmp y ^ 2 ∈ Icc (c.mass*a/2) (2*(c.mass*a)) := by
    rw [hy']
    obtain ⟨hl,hu⟩ := movingOrderedWaitTaylorMassProfile_support c hₐ hMass
    have hpos := mul_pos hm hₐ
    constructor <;> linarith
  let t := newtonGramSoftValue (P.words j) f L (scale i) w
  have hcone := trialPlanckSoft_cone (hP j) hC hB.1 (hB.2 a ⟨hₐ.le,ha⟩)
    he hL hr w hW hv (hlower hActive)
  refine ⟨c.mass^2*t,?_,?_⟩
  · have hv' : movingOrderedWaitTaylorMassProfile c a (L/scale i * normAmp (toEnergy c f)^2) =
        c.mass * trialOrderedEnergyProfile (c.mass*a) AnnularFrame.chi (normAmp y ^ 2) := by
      rw [← hy', movingOrderedWaitTaylorMassProfile, trialOrderedEnergyProfile, div_div,
        div_div_eq_mul_div]
      ring
    rw [newtonGramValue,hv']
    dsimp only [t]
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcone (sq_nonneg c.mass))
    change _ = c.mass ^ 2 * (-(1 - trialOrderedStageGamma j / 2) *
      ((normAmp y ^ 2 / c.mass)^2 * trialOrderedPhysicalDefect y))
    field_simp
    dsimp only [j]
    ring

end QG.Scalar.Scattering
