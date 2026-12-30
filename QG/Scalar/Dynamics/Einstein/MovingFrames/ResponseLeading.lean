import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLeading
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleArcForm
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseScaleTransfer

/-! One leading evolution controls the whole signed interval and all
energy orders. The two marginal bounds apply also after reindexing. -/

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


/-- Signed transport on all free-energy powers with a constant at
each order, uniform in both dates and the incident scale. -/
def ResponsePropagation {H : Hilbert} (E : Spectrum H) (t : ℝ)
    (U : ℕ → ℝ → ℝ → Unitary H H) : Prop :=
  ∀ m : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ r ∈ uIcc 0 t, ∀ s ∈ uIcc 0 t,
    ∀ v y, Graph (E.power m) v y → E.graphBound m (U n r s v) (C*‖y‖)

theorem ResponsePropagation.apply {H : Hilbert} {E : Spectrum H} {t : ℝ}
    {U : ℕ → ℝ → ℝ → Unitary H H} (h : ResponsePropagation E t U)
    {s : ResponseScale} {p : ℕ → ℝ} {v : ℕ → H.E} (hv : ScaleColumn E s p v)
    {r q : ℕ → ℝ} (hr : ∀ n, r n ∈ uIcc 0 t) (hq : ∀ n, q n ∈ uIcc 0 t) :
    ScaleColumn E s p (fun n => U n (r n) (q n) (v n)) := by
  apply hv.propagate
  intro m
  obtain ⟨C,hC,hb⟩ := h m
  exact ⟨C,hC,hb.mono fun n hn => hn (r n) (hr n) (q n) (hq n)⟩

theorem ResponsePropagation.reindex {H : Hilbert} {E : Spectrum H} {t : ℝ}
    {U : ℕ → ℝ → ℝ → Unitary H H} (h : ResponsePropagation E t U)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : ResponsePropagation E t (U ∘ φ) := by
  intro m
  obtain ⟨C,hC,hb⟩ := h m
  exact ⟨C,hC,hφ.eventually hb⟩

variable {L : ℕ → ℝ} {x : ℕ → Amp} {I : ℕ → Finset ℕ} {f : ℕ → ℝ → Amp} {t : ℝ}

theorem MiddleArc.two_date
    (h : MiddleArc cube Z.window I L (fun n => openingRadius W 1 (L n)) x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (z : Bool)
    (hL : Tendsto L atTop atTop) (ht : t ∈ Icc (-1:ℝ) 1) :
    ∃ (T : ℕ → ℝ → EndJ) (V : ℕ → ℝ → ℝ → Auto) (θ : ℕ → ℝ → ℝ),
      ResponsePropagation (base c).F.energy t V ∧
      ∀ᶠ n in atTop, ResponseEvolution Jc (T n) (V n) ∧
        MiddleEquation cube Z.window (I n) (L n) t (F z) (fun s => toEnergy c (f n s)) (T n) ∧
        MiddleLeading cube Z.window (I n) (L n) t (F z)
          (fun s => toEnergy c (f n s)) (V n 0) (θ n) := by
  obtain ⟨K,_,hSol⟩ := middle_two_date hF z
  let y (n : ℕ) := fun s => toEnergy c (f n s)
  let P (n : ℕ) := ∃ (hl : 1 ≤ L n) (hf : ∀ s, Amplitude (toAmp c (y n s))),
      MiddleCentre cube Z.window (I n) hl (y n) hf t
  have hP : ∀ᶠ n in atTop, P n := h.centre ht
  choose! A T V θ hAct hV hEv hEq hGraph using fun n (hn : P n) =>
    hSol hn.choose_spec.choose_spec
  refine ⟨T,V,θ,?_,hP.mono fun n hn => ⟨hEv n hn,hEq n hn,hV n hn⟩⟩
  intro m
  have hSub : uIcc 0 t ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc ⟨by norm_num,by norm_num⟩ ht
  refine ⟨Real.exp (|(-1/c.hbar:ℝ)| * (K m+1) * |t|)+2,by positivity,?_⟩
  filter_upwards [hP,h.form Z.scheduled hL (fun _ => le_rfl) m] with n hn hM
  exact hGraph n hn m (fun q hq => hM q (hSub hq) _ _ _ (hAct n hn q hq))

end QG.Scalar.Dynamics.Einstein
