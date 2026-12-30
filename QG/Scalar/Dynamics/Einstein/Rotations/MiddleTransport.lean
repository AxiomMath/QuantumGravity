import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLeading
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleArcForm

/-! One common signed evolution suffices at every graph order and
every incident radius. The graph estimates are uniform in time. -/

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

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {L b : ℕ → ℝ} {x : ℕ → Amp} {I : ℕ → Finset ℕ} {f : ℕ → ℝ → Amp}
    {z : Bool} {t : ℝ} {V : ℕ → ℝ → Auto} {θ : ℕ → ℝ → ℝ}

theorem MiddleArc.leading (h : MiddleArc cube Z.window I L b x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (z : Bool)
    (hL : Tendsto L atTop atTop) (hr : ∀ n, b n ≤ openingRadius W 1 (L n))
    (ht : t ∈ Icc (-1:ℝ) 1) :
    ∃ (V : ℕ → ℝ → Auto) (θ : ℕ → ℝ → ℝ), BroadColourTransport c L t V ∧
      ∀ᶠ n in atTop, MiddleLeading cube Z.window (I n) (L n) t (F z)
        (fun s => toEnergy c (f n s)) (V n) (θ n) := by
  obtain ⟨K,_,hSol⟩ := middle_leading hF z
  let y (n : ℕ) := fun s => toEnergy c (f n s)
  let P (n : ℕ) := ∃ (hl : 1 ≤ L n) (hf : ∀ s, Amplitude (toAmp c (y n s))),
      MiddleCentre cube Z.window (I n) hl (y n) hf t
  have hP : ∀ᶠ n in atTop, P n := h.centre ht
  choose! A V θ hAct hV hGraph using fun n (hn : P n) =>
    hSol hn.choose_spec.choose_spec
  refine ⟨V,θ,?_,hP.mono hV⟩
  intro φ hφ s hs m _ ξ hξ
  let C := Real.exp (|(-1/c.hbar:ℝ)| * (K m+1) * |t|)+2
  have hSub : uIcc 0 t ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc ⟨by norm_num,by norm_num⟩ ht
  refine ⟨m,le_rfl,?_⟩
  filter_upwards [hφ.eventually hP,hφ.eventually (h.form Z.scheduled hL hr m),
    ((tendsto_rpow_atTop hξ).comp (hL.comp hφ)).eventually_ge_atTop C,
    (hL.comp hφ).eventually_ge_atTop 0] with n hn hM hPrice hPos
  intro R _ _ v D _ hv
  obtain ⟨w,hw,hwN⟩ := hv
  obtain ⟨u,hu,huN⟩ := hGraph _ hn m
    (fun q hq => hM q (hSub hq) _ _ _ (hAct _ hn q hq)) (s n) (hs n) v w hw
  refine ⟨u,hu,huN.trans ?_⟩
  rw [mul_assoc ((L ∘ φ) n ^ ξ)]
  exact mul_le_mul hPrice hwN (norm_nonneg _) (Real.rpow_nonneg hPos _)

end QG.Scalar.Dynamics.Einstein
