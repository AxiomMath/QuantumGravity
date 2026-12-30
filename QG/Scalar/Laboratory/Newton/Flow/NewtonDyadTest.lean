import QG.Scalar.Fields.Newton.Profiles.NewtonOrdinaryWait
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentFree
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentJoint
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! Pointwise tests on the quadratic coefficient of the fitted Newton wait. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral Fields
open Canonical.CellRegion (scale)

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The three ordinary coefficients at one vector. Only the sum of
the interaction quadratics is charged. The signed velocity includes
the displacement scale L. -/
def NewtonDyadTest {H : Hilbert} (c : Constants) (S : Sectors H)
    (a : ℝ) (O : ℕ → Op H) (L p M : ℝ) (f g : Amp) (v y : H.E)
    (weight : NewtonWeight := .energy) : Prop :=
  let e := normAmp (toEnergy c f)^2
  let U := (S.displacement (L • f)).trans (S.scaling L)
  let F := weight.spectrum c S
  ∃ (I : Finset ℕ) (b : ℕ → ℝ) (P : ℕ → Amp) (l q : ℕ → H.E),
    (∀ i, i ∈ I ↔ L*e/4 ≤ a * scale i ∧ a * scale i ≤ 4*(L*e)) ∧
    |e + ∑ i ∈ I, b i| ≤ L ∧
    g =ᵐ[volume] (-(L/c.hbar)) • (QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar f + ∑ i ∈ I, P i) ∧
    F.graphBound 16 (∑ i ∈ I, q i) (L/2) ∧
    (∀ w, Graph (F.power (p+p)) v w →
      |(⟪w, ∑ i ∈ I, q i⟫_ℂ).im| ≤ c.hbar * M * ‖y‖^2) ∧
    ∀ i ∈ I, Amplitude (P i) ∧
      (∃ Y : Spectrum H, Stone Y (fun r => S.displacement (r • P i)) ∧
        Graph Y.operator v (l i)) ∧
      ‖O i (U v) - U ((L*b i) • v + l i + L⁻¹ • q i)‖ ≤ L^(-255/128 : ℝ)

/-- Uniform substitution at one flat spectrum and one pulse. These
arguments are retained when changing the registration and chart. -/
def NewtonDyadResidual {H : Hilbert} (c : Constants) (S : Sectors H)
    (flat : Spectral H Four) (pulse : Unitary H H) (a : ℝ) (O : ℕ → Op H)
    (weight : NewtonWeight := .energy) : Prop :=
  ∀ P : Set Amp, (∀ f ∈ P, Amplitude f ∧ 0 < normAmp f) → IsCompact (ampLp '' P) →
    ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ h ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - h) ≤ r →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight 17) g) →
      normAmp (weightAmp (labelWeight 17) g) ≤ L^2 →
      let F := weight.spectrum c S
      let V := (S.displacement (L • f)).trans ((S.scaling L).trans pulse)
      ∀ {p M : ℝ}, 17 ≤ p → ∀ {v y}, Graph (F.power p) v y → ‖y‖ ≤ L/4 →
      NewtonDyadTest c S a O L p M f g v y weight →
      ∀ G : Spectrum H, Stone G (fun b => S.displacement (b • g)) →
      ∀ z, Graph G.operator v z →
        ∃ (d : ℝ) (K u : H.E), F.graphBound 16 K L ∧
          (∀ w, Graph (F.power (p+p)) v w → |(⟪w,K⟫_ℂ).im| ≤ c.hbar * M * ‖y‖^2) ∧
          Graph (flat.mult fun x => (x.1 : ℂ)) (V v) (V u) ∧
          ‖L • (u - (L*d) • v) + c.hbar • z - K‖ ≤ L^(-31/32:ℝ)

private theorem newton_weight_tangent {H : Hilbert} (c : Constants) (S : Sectors H)
    (weight : NewtonWeight) {p L : ℝ} (hp : 17 ≤ p) {v y q : H.E}
    (hy : Graph ((weight.spectrum c S).power p) v y) (hyN : ‖y‖ ≤ L / 4)
    (hq : (weight.spectrum c S).graphBound 16 q (L / 2)) :
    ∃ K, Graph (S.fock c.hbar).energy.operator v (K - q) ∧
      (weight.spectrum c S).graphBound 16 K L ∧
      ∀ b, Graph ((weight.spectrum c S).power (p + p)) v b →
        (⟪b, K⟫_ℂ).im = (⟪b, q⟫_ℂ).im := by
  cases weight
  · exact newton_tangent_free (NewtonWeight.energy.nonnegative c S) hp hy hyN hq
  · exact newton_tangent_joint c S hp hy hyN hq

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x} (R : RadialProduct.Data pack collision F)
    {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x R.d.windows R.V.blocks.a R.V.blocks.trialPower}
    {D : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) A D)
    (S : Sectors x.H)

open private near_rows from QG.Scalar.Fields.Newton.Profiles.NewtonNearRows
open private newton_rows_wait from QG.Scalar.Fields.Newton.Profiles.NewtonOrdinaryWait

private theorem newton_rows_residual (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (Real.sqrt (scale j)))
    (O : ℕ → Op x.H)
    (near : ∀ {P : Set Amp}, (∀ h ∈ P, Amplitude h ∧ 0 < normAmp h) →
      IsCompact (ampLp '' P) → near_rows S D O P)
    (weight : NewtonWeight) :
    NewtonDyadResidual c S R.upper.fit.flat R.pulse.apply a O weight := by
  intro P hP hCompact
  obtain ⟨r,hr,wait⟩ := newton_rows_wait R T S hFree hFlat hC hSpatial hζ hTransfer
    O near hP hCompact
  refine ⟨r,hr,?_⟩
  filter_upwards [wait, eventually_gt_atTop (0:ℝ)] with L hWait hL
  intro h hh f hE hDist hf hfw h₄ h₁₇ g hg hgw hgN B V p M hp v y hy hyN test G hG z hz
  obtain ⟨I,b,P₁,l,q,hI,hd,hVel,hq,hForm,hRows⟩ := test
  have hB : B.nonnegative := weight.nonnegative c S
  obtain ⟨K,hQuad,hK,hIm⟩ := newton_weight_tangent c S weight hp hy hyN hq
  obtain ⟨v₁,hv₁,hvN⟩ := powerMono hB hp hy
  have hIn : B.graphBound 17 v L := ⟨v₁,hv₁,hvN.trans (hyN.trans (by linarith))⟩
  have hInFree := weight.free (c := c) (S := S) (by norm_num : (0 : ℝ) ≤ 17) hIn
  have hKFree := weight.free (c := c) (S := S) (by norm_num : (0 : ℝ) ≤ 16) hK
  obtain ⟨u,hu,huN⟩ := hWait h hh hE hDist hf hfw h₄ h₁₇ hg hgw hgN hd hInFree hKFree
    (by
      intro I' hI'
      have he : I' = I := Finset.ext fun i => (hI' i).trans (hI i).symm
      subst I'
      exact ⟨b,P₁,l,q,rfl,hVel,hQuad,hRows⟩) G hG z hz
  refine ⟨_,K,u,hK,?_,hu,huN⟩
  intro w hw
  rw [hIm w hw]
  exact hForm w hw

/-- Apply the measured ordinary-row theorem to a single test column.
The free contribution is exactly real in the power form. -/
theorem newton_ordinary_residual (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (Real.sqrt (scale j)))
    {zeta : ℕ → ℝ → ℝ} (hzeta : ∀ i, Measurable (zeta i))
    (W : ℕ → MovingOrderedWaitShell x.H)
    (hInstall : ∀ᶠ i : ℕ in atTop, ∃ Q : QG.Scalar.Integration.RegisteredPhysicalCollisionStage R.d i,
      C i = (Q.installed A (hzeta i) (W i)).interaction (scale i) ∧
      registeredPhysicalCollision_signedRowPrice Q R.V.blocks.a ≤ scale i) :
    let O (i : ℕ) := (QG.Scalar.Integration.orderedGuardedShell A (zeta i) (hzeta i) (W i) i).guardedOrdinary (scale i)
    NewtonDyadResidual c S R.upper.fit.flat R.pulse.apply a O := by
  intro O
  exact newton_rows_residual R T S hFree hFlat hC hSpatial hζ hTransfer O
    (fun hP hc => newton_near_ordinary A hzeta W S hFree D hInstall hP hc) .energy

end QG.Scalar.Laboratory
