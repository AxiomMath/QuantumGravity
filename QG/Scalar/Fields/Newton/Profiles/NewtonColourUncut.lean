import QG.Scalar.Fields.Newton.Profiles.NewtonColourActive
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPlane
import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows

/-! Remove the translated occupation cutoff in the actual global series. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting (Scheduled occupation occupation_spec)
open Scattering.RadialRegistration (base)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert} {W : Windows} {j₀ : ℕ}
    {Ec δ a : ℝ} {B : ℕ → ℕ → Op completedHilbert}

/-- On every retained radius and every energy clip the two masked
adjacent blocks are the uncut framed cubic, with the same profiles on
both sides. All count cutoffs are absent from the plane integral. -/
theorem NewtonColourProfiles.uncut (h : NewtonColourProfiles w W Ec δ a B)
    (hB : ∀ j i, NewtonColourMask c (B j i))
    (hW : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hU : NewtonColourWindows C R ρ w U)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ j in atTop, ∀ i, r j ^ (2/3 : ℝ) ≤ r (w.d+i) →
      ∀ D ≥ (0 : ℝ), ∀ m : ℕ, ∃ L : Op completedHilbert,
      let s := r (w.d+i)
      let ℓ := wickVertexDyadicStageLength (w.J i)
      let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
      let E (b : ℕ) : Op completedHilbert := (base c).F.number.P {(b : ℝ)}
      let F := w.datedShell completedSectors (U D) i
      (∀ u v : completedHilbert.E,
        let K (x y : completedHilbert.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s (w.I i)
          (completedSectors.wave (2+m) x) (completedSectors.wave (1+m) y) p
            ∂relativeEntry_wickShellMeasure m
        ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) ∧
      ∀ b d : ℕ, (b = 2+m ∧ d = 1+m) ∨ (b = 1+m ∧ d = 2+m) →
        E b * (B j i * F * B j i) * E d = E b *
          (B j i * (Q * wickVertexDyadic_physicalSymmetry completedSectors L * Q) * B j i) * E d := by
  filter_upwards [h.active hW hδ ha] with j hj i hi D hD m
  let s := r (w.d+i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let t := occupation s (w.J i)
  have hs : 0 < s := radialDyad_pos _
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hOne (a : ℕ) (hat : a < t) : w.F i a = 1 := by
    rw [hW.value]
    exact (occupation_spec c (Nat.zero_le a |>.trans_lt hat) a).2.1 hat.le
  obtain ⟨L,hL,hBlock⟩ := newton_colour_plane C c R hρ hρ₀ hρ₁ hs hℓ (w.I i)
    (w.meets i) (w.covers i) completedSectors m (w.cap i) (w.F i) (w.bounded i)
    (w.cutoff i) t hOne w.energy w.square hD (U D i) (hU D hD i)
  refine ⟨L,?_⟩
  intro _ _ Q E F
  refine ⟨hL,?_⟩
  intro b d hbd
  let A := relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
    (wickVertexDyadic_annulus_measurable _ _)
  let P := (A.spectral completedSectors).P (Iio ((t : ℝ)+1))
  let V := Q * wickVertexDyadic_physicalSymmetry completedSectors L * Q
  have hP : P * B j i = B j i := hj i hi
  have hEq : E b * F * E d * P = E b * V * E d * P := hBlock b d hbd
  have hComm (n : ℕ) : Commute (B j i) (E n) := (hB j i).number (measurableSet_singleton _)
  have hRewrite (X : Op completedHilbert) :
      E b * (B j i * X * B j i) * E d = B j i * (E b * X * E d * P) * B j i := by
    simp only [mul_assoc, hP]
    rw [(hComm d).eq, ← mul_assoc (B j i) (E b), (hComm b).eq, mul_assoc]
  exact (hRewrite F).trans ((congrArg (fun X => B j i * X * B j i) hEq).trans (hRewrite V).symm)

end QG.Scalar.Fields
