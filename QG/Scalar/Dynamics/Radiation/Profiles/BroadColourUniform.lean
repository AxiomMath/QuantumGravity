import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourBound
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadTransport
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadPhase

/-! Uniformity over the signed time segment, with one phase
and one leading propagator for all the incident columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Interval ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {j : ℕ → ℕ} {b : Bool} {t : ℝ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

local notation "CoreEnd" => Module.End ℂ EnergyCore

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {y g : ℕ → ℝ → Amp} {α θ : ℕ → ℝ → ℝ} {V : ℕ → ℝ → Auto}


theorem BroadColourCentre.phase {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {j : ℕ} {l : ℝ} {y g : ℝ → Amp} {α : ℝ → ℝ}
    (h : BroadColourCentre C w δ a j b l t y g α) :
    ∃ θ, BroadColourPhase c l t y g α θ :=
  broad_phase t h.rate (fun s _ => h.label s) (fun s hs => (h.velocity s hs).1)
    (fun s hs => (h.derivative s hs).continuousAt.continuousWithinAt) h.speed

/-- The label bounds and interval estimates are tested along arbitrary
signed dates, before choosing an incident column. -/
def BroadColourLabels (c : Constants) (W : Windows) (L : ℕ → ℝ)
    (t : ℝ) (y : ℕ → ℝ → Amp) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc 0 t) →
    let u (n : ℕ) := y (φ n) (s n)
    BroadLabels c (L ∘ φ) u ∧ BroadIntervals c W (L ∘ φ) u ∧
      ∀ᶠ n in atTop, BroadInfrared (L (φ n)) (toAmp c (u n))

def BroadColourTransport (c : Constants) (L : ℕ → ℝ) (t : ℝ) (V : ℕ → ℝ → Auto) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc 0 t) →
    BroadTransport (base c) (L ∘ φ) (fun n => V (φ n) (s n))

theorem BroadColourLabels.comp (h : BroadColourLabels c W₀ L t y) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : BroadColourLabels c W₀ (L ∘ φ) t (y ∘ φ) :=
  fun ψ hψ => h (φ ∘ ψ) (hφ.comp hψ)

theorem BroadColourTransport.comp (h : BroadColourTransport c L t V) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : BroadColourTransport c (L ∘ φ) t (V ∘ φ) :=
  fun ψ hψ => h (φ ∘ ψ) (hφ.comp hψ)

theorem BroadColourTransport.exit (h : BroadColourTransport c L t V) (θ : ℕ → ℝ → ℝ) :
    BroadTransport (base c) L (fun n => broadPhased (V n t) (θ n t)) := by
  have hEnd := h id tendsto_id (fun _ => t) (fun _ => right_mem_uIcc)
  exact broad_transport_congr (θ := fun n => θ n t) hEnd (.of_forall fun _ _ => rfl)

/-- The graph comparison is simultaneous at every date on the signed
segment, even when the columns and dates vary together. -/
theorem BroadInputs.colourUniform {v : ℕ → EnergyCore}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hjL : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(102/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadColourLabels c W₀ L t y) (hV : BroadColourTransport c L t V)
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ p : ℝ × EnergyCore,
      (p.1 ∈ uIcc 0 t ∧ V n p.1 (v n).1 = p.2.1) →
      p.2.1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n p.1))) (b : Bool)
        (α : ℝ) (g : Amp) (Q : CoreEnd) (v' : completedHilbert.E),
        BroadQuadratic cube Z.window δ a (j n) b hl hf α g Q →
        BroadColourDerivative (F b) (L n) Q p.2 v' →
      ∀ G : BroadRawGroup Y true b (j n),
        let f := broadLabel c (L n) (y n) p.1
        BroadColourResidual c G.generator (L n) f g (α - (pairAmp f g).im) p.2.1 v'
          (|(-1/c.hbar : ℝ)| * (2*(L n^(-93/100:ℝ)*R n^(3/2:ℝ)*(L n^ξ*D n)))) := by
  apply broad_uniform
  intro φ hφ p hp
  let s := fun n => (p n).1
  let u := fun n => (p n).2
  have hs (n : ℕ) : s n ∈ uIcc 0 t := (hp n).1
  obtain ⟨hy',hI,hw⟩ := hy φ hφ s hs
  have hIn := BroadInputs.transport (hL.comp hφ) (h.comp hφ) (hV φ hφ s hs) hξ
  have hv : (fun n => V (φ n) (s n) (v (φ n)).1) = (fun n => (u n).1) :=
    funext fun n => (hp n).2
  change BroadInputs (base c) (L ∘ φ) (R ∘ φ) (fun n => L (φ n)^ξ * D (φ n))
    (fun n => V (φ n) (s n) (v (φ n)).1) at hIn
  rw [hv] at hIn
  exact BroadInputs.colourResidual Y hF (v := u) (hL.comp hφ) (hj.comp hφ) hδ ha
    hy' hI hw hIn (hφ.eventually hjL)

end QG.Scalar.Dynamics.Radiation
