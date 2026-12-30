import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadApprox
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadPositive

/-! Energy coordinates for the displaced broad-ball estimates. The radial
condition is the fixed power of the interval estimate used by the two exclusions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096


open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (legEnergy Windows)

variable {c : Constants} {L : ℕ → ℝ} {y : ℕ → Amp}

/-- Bounds at the moving energy centre. The label itself is allowed
inverse half weight, including arbitrarily small positive frequencies. -/
structure BroadLabels (c : Constants) (L : ℕ → ℝ) (y : ℕ → Amp) : Prop where
  smooth : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n))
  bounded : ∃ M : ℕ → ℝ, (∀ m, 0 ≤ M m) ∧ ∀ᶠ n in atTop, ∀ m, xNorm m (y n) ≤ M m
  small : Tendsto (fun n => xNorm 1 (y n)) atTop (𝓝 0)
  size : ∀ᶠ n in atTop, normAmp (toAmp c (y n)) ≤ L n^(1/20000:ℝ)

def BroadIntervals (c : Constants) (W : Windows) (L : ℕ → ℝ) (y : ℕ → Amp) : Prop :=
  ∀ᶠ n in atTop, ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L n^(1/100:ℝ) →
    hi-lo ≤ L n^(-1/3:ℝ) →
    normAmp (((legEnergy c) ⁻¹' Icc lo hi).indicator (y n)) ≤ 1/(1+(W.stage (L n):ℝ))^4

theorem BroadLabels.centre (h : BroadLabels c L y) :
    BroadCentre c L (fun n => L n • toAmp c (y n)) := by
  obtain ⟨M,hM,hPrice⟩ := h.bounded
  refine ⟨M,hM,fun ε hε => ?_⟩
  filter_upwards [h.smooth,hPrice,h.small.eventually_le_const hε] with n hy hN hs
  exact ⟨y n,hy.1,hN,hy.2,hs,rfl⟩

theorem BroadLabels.comp (h : BroadLabels c L y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BroadLabels c (L ∘ φ) (y ∘ φ) := by
  obtain ⟨M,hM,hPrice⟩ := h.bounded
  exact ⟨hφ.eventually h.smooth,⟨M,hM,hφ.eventually hPrice⟩,
    h.small.comp hφ,hφ.eventually h.size⟩

theorem BroadIntervals.comp {W : Windows} (h : BroadIntervals c W L y)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BroadIntervals c W (L ∘ φ) (y ∘ φ) := hφ.eventually h

theorem broad_positive_valid (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp c y)) (m : ℕ) :
    Amplitude (weightAmp (fun k => (1+‖k‖)^m) (toAmp c y)) := by
  obtain ⟨l,hl,h⟩ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20000)).eventually_ge_atTop
    (normAmp (toAmp c y)) |>.and (broad_positive_price c m (xNorm m y))).exists
  exact (h hy le_rfl hf hl).1

theorem BroadLabels.positive (hL : Tendsto L atTop atTop) (h : BroadLabels c L y) (m : ℕ) :
    ∀ᶠ n in atTop, normAmp (weightAmp (fun k => (1+‖k‖)^m) (toAmp c (y n))) ≤
      L n^(1/10000:ℝ) := by
  obtain ⟨M,_,hM⟩ := h.bounded
  filter_upwards [hL.eventually (broad_positive_price c m (M m)),h.smooth,hM,h.size]
    with n price hy hb hf
  exact (price hy.1 (hb m) hy.2 hf).2

end QG.Scalar.Dynamics.Radiation
