import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLocalResidual
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleArc

/-! All dates of a leading orbit in one estimate. Choose the dates
only after the incident columns and subsequence are fixed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec₀
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
variable {L b : ℕ → ℝ} {x : ℕ → Amp} {I : ℕ → Finset ℕ} {f : ℕ → ℝ → Amp}
    {z : Bool} {t : ℝ} {V : ℕ → ℝ → Auto} {θ : ℕ → ℝ → ℝ}

include Y in
theorem MiddleArc.uniform (h : MiddleArc cube Z.window I L b x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hr : ∀ n, b n ≤ openingRadius W 1 (L n))
    (hI : ∀ n, MiddleKept Z.window.d z (L n) (I n))
    (ht : t ∈ Icc (-1:ℝ) 1) (hV : BroadColourTransport c L t V)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {R D : ℕ → ℝ} {v : ℕ → CoreE}
    (hIn : BroadInputs (base c) (L ∘ φ) R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ p : ℝ × CoreE,
      (p.1 ∈ uIcc 0 t ∧ V (φ n) p.1 (v n).1 = p.2.1) →
      MiddleResidual cube Z.window (F z) (I (φ n)) (L (φ n))
        (toEnergy c (f (φ n) p.1)) p.2
        (|(-1/c.hbar:ℝ)| * (3*(L (φ n)^(-3:ℝ)*(L (φ n)*D n)))) := by
  apply broad_uniform
  intro ψ hψ p hp
  let τ := φ ∘ ψ
  have hτ : Tendsto τ atTop atTop := hφ.comp hψ
  let s := fun n => (p n).1
  let u := fun n => (p n).2
  have hs (n : ℕ) : s n ∈ uIcc 0 t := (hp n).1
  have hTime : uIcc 0 t ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc ⟨by norm_num,by norm_num⟩ ht
  have hX := h.input hτ (s := s) (fun n => hTime (hs n))
  have hOut := BroadInputs.transport (hL.comp hτ) (hIn.comp hψ) (hV τ hτ s hs) one_pos
  have hv : (fun n => V (τ n) (s n) (v (ψ n)).1) = (fun n => (u n).1) :=
    funext fun n => (hp n).2
  change BroadInputs (base c) (L ∘ τ) (R ∘ ψ) (fun n => L (τ n)^(1:ℝ)*D (ψ n))
    (fun n => V (τ n) (s n) (v (ψ n)).1) at hOut
  simp only [hv,Real.rpow_one] at hOut
  filter_upwards [middle_residual Y hF (v := u) hδ ha (hL.comp hτ) (hb.comp hτ)
    (fun n => hr (τ n)) hX hOut] with n hn
  exact hn z _ (hI (τ n))

end QG.Scalar.Dynamics.Einstein
