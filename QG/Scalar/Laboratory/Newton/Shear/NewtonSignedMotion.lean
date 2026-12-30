import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadMotion
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLine
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Displaced variations of the actual two-copy rows on a signed path.
The near list, the scalar, the first derivative in ordinary amplitudes,
the velocity price and all linear Stone columns are supplied here. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X x_sub)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {U : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (S : Sectors x.H)

/-- First and second variations at one date. Use only the actual
list where the total scalar exceeds the norm of the flux. The
differential equation and the displaced expansion share the same
first variations, chosen before the incident vector. -/
def NewtonSignedVariation (C L p M K : ℝ) (f : ℝ → Amp) (u : ℝ) : Prop :=
  let h := toEnergy c (f u)
  let e := normAmp h ^ 2
  let B := newtonSignedValue d P (f u) L
  let E := S.jointEnergy c.hbar 1
  let V := (S.displacement (L • f u)).trans (S.scaling L)
  ∀ I : Finset ℕ, I.card ≤ 5 →
    (∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) →
    ‖flux h‖ < e + ∑ i ∈ I, B i →
    ∃ D : ℕ → Amp,
      (∀ i ∈ I, Amplitude (D i) ∧ Amplitude (weightAmp (labelWeight 17) (D i)) ∧
        normAmp (weightAmp (labelWeight 17) (D i)) ≤ L^(1/2:ℝ)) ∧
      HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (L • f s)))
        (ampLp (weightAmp (labelWeight 1) (newtonSignedVelocity c (f u) L I D))) u ∧
      ∀ v y, E.P (Iic (L^(1/8:ℝ))) v = v → Graph (E.power p) v y → ‖y‖ ≤ K →
        ∀ l : ℕ → x.H.E, (∀ i ∈ I,
          ‖l i‖ ≤ C * normAmp (weightAmp (labelWeight 1) (D i)) * ‖y‖ ∧
          ∀ Y : Spectrum x.H, Stone Y (fun r => S.displacement (r • D i)) →
            Graph Y.operator v (l i)) →
        ∃ q : ℕ → x.H.E, E.graphBound 16 (∑ i ∈ I, q i) (L/2) ∧
          (∀ w, Graph (E.power (p+p)) v w →
            |(⟪w, ∑ i ∈ I, q i⟫_ℂ).im| ≤ c.hbar * M * ‖y‖^2) ∧
          ∀ i ∈ I, ‖P.rows d i (V v) -
            V ((L*B i) • v + l i + L⁻¹ • q i)‖ ≤ L^(-255/128 : ℝ)

/-- The curve is compared in X₂ with a point of the sheared reference
at each time. The radius precedes the large-scale tail. -/
def NewtonSignedPath (Q : Set Amp) (C r L t p M K : ℝ) (f : ℝ → Amp) : Prop :=
  (∀ u, Amplitude (f u)) ∧ (∀ u, Amplitude (weightAmp (labelWeight 1) (f u))) ∧
    ∀ u ∈ uIcc 0 t, (∀ j, Amplitude (weightAmp (labelWeight j) (f u))) ∧
      normAmp (weightAmp (labelWeight 18) (f u)) ≤ L^(1/4:ℝ) ∧
      (∃ w ∈ Q, xNorm 2 (toEnergy c (f u) - w) ≤ r) ∧ NewtonSignedVariation d P S C L p M K f u

/-- The first variations give the signed velocity with its physical
scale and provide every linear Stone column. No scalar or energy
hypothesis on a moving near sum enters from the trajectory. -/
theorem newton_signed_motion (hP : P.controls) (hC : 0 < C₀)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hFree : x.F = S.fock c.hbar)
    {Q : Set Amp} (hQ : ∀ w ∈ Q, Amplitude w ∧ 0 < normAmp w)
    (hc : IsCompact (ampLp '' Q))
    (hX : ∀ w ∈ Q, X 2 w ∧ xNorm 2 w ≤ Real.sqrt (c.mass*a)/8)
    (cone : TrialPlanckPositive d P Q) :
    ∃ C > (0:ℝ), ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {r t p M K : ℝ} {f : ℝ → Amp}, 1 ≤ p →
        NewtonSignedPath d P S Q C (min ρ r) L t p M K f →
        NewtonDyadMotion c S (c.mass*a) (P.rows d) Q r L t p M K f .joint := by
  obtain ⟨C,hLine,lines⟩ := newton_signed_line c S
  obtain ⟨ρ,hρ,_,_,scalar⟩ := newton_signed_sum d P hP hC hSmall hb hℓ S hFree hQ hc hX cone
  refine ⟨C,hLine,ρ,hρ,?_⟩
  filter_upwards [scalar,newton_signed_velocity c] with L hScalar hVelocity
  intro r t p M K f hp path
  obtain ⟨hf,hw,follow⟩ := path
  refine ⟨hf,hw,?_⟩
  intro u hu
  obtain ⟨hW,h₁₈,⟨w,hwQ,close⟩,var⟩ := follow u hu
  have hE := (newton_energy_label c 2 (hf u) (hW 3)).1
  have hDist := (amplitude_norm_of_X (x_sub hE (hX w hwQ).1)).2.trans close
  obtain ⟨I,hcard,hI,positive,price⟩ :=
    hScalar w hwQ (hf u) hW hE (close.trans (min_le_left _ _))
  obtain ⟨D,hD,derivative,expand⟩ := var I hcard hI positive
  obtain ⟨hg,hg₁,hg₁₇,hgN⟩ := hVelocity (hf u) (hW 18) h₁₈ hcard hD
  have h₄ := (newton_lower_label (by decide : 4 ≤ 18) (hf u) (hW 18)).2.trans h₁₈
  have h₁₇ := (newton_lower_label (by decide : 17 ≤ 18) (hf u) (hW 18)).2.trans h₁₈
  have hd := (newton_label_derivative c hf hw hg hg₁ derivative).1
  refine ⟨(amplitude_norm_of_X hE).1,⟨w,hwQ,hDist.trans (min_le_right _ _)⟩,
    hW,h₄,h₁₇,_,hg,hg₁,hg₁₇,hgN,hd,derivative,?_⟩
  intro E v y hv hy hyN
  obtain ⟨l,hl⟩ := lines hp hy I D (fun i hi =>
    ⟨(hD i hi).1,(newton_lower_label (by decide : 1 ≤ 17) (hD i hi).1 (hD i hi).2.1).1⟩)
  obtain ⟨q,hq,form,rows⟩ := expand v y hv hy hyN l (fun i hi => (hl i hi).2)
  exact ⟨I,newtonSignedValue d P (f u) L,D,l,q,hI,price.trans (min_le_right _ _),
    EventuallyEq.rfl,hq,form,fun i hi => ⟨(hD i hi).1,(hl i hi).1,rows i hi⟩⟩

end QG.Scalar.Laboratory
