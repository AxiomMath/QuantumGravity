import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseAgreement
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcMiddle
import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingPlacement

/-! `sp:II:dy:local`. The physical displacement, two-date unitaries and quadratic equations
at any interior strength. -/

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

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

private theorem response_roundtrip (c : Constants) (l : ℝ) {y : Amp} (hy : Amplitude y) :
    pulseLabFrame (base c) completedSectors l (l • toAmp c (toEnergy c y)) =
      scaleDisplacement completedSectors l y := by
  have h := toAmp_toEnergy c y
  have hy' := (amplitude_congr h).mpr hy
  exact congrArg (fun U : Auto => U.trans (completedSectors.scaling l))
    (completedSectors.displacement_congr (line_valid hy' l) (line_valid hy l) (h.const_smul l))

/-- The installed group between the two displaced endpoints of the same arc. -/
def responseLocalTurn (U : Auto) (l : ℝ) (x y : Amp) : Auto :=
  ((scaleDisplacement completedSectors l x).trans U).trans
    (scaleDisplacement completedSectors l y).symm

variable {s : ResponseScale} {I : ℕ → Finset ℕ} {x : ℕ → ℝ → Amp}
    {f : ℕ → ℝ → ℝ → Amp} {b : ℕ → ℝ} {z : Bool} {t : ℝ}

include Y in
/-- At each moving strength the installed local turn and its inverse
share the phase and the same two-date equation on joint energy. -/
theorem ResponseArc.local_comparison (h : ResponseArc cube Z.window W I s.L x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (hδ : 0 < δ) (ha : 0 < a)
    (hI : ∀ n, MiddleKeepTo Z.window.d z (s.L n^(W.stage (s.L n))) (I n))
    (ht : t ∈ Icc (-1:ℝ) 1)
    (hb : ∀ᶠ n in atTop, |b n| < responseWidth (responseRoot W (s.L n))) :
    let U := fun n => responseLocalTurn ((F z).flow ((-1/c.hbar)*t))
      (s.L n) (x n (b n)) (f n (b n) t)
    ScaleTransport (base c).F.energy s U U ∧
      ∃ (T : ℕ → ℝ → EndJ) (V : ℕ → ℝ → ℝ → Auto),
        ResponsePropagation (base c).F.energy t V ∧
        ResponseAgreement (base c).F.energy s U (fun n => V n 0 t) ∧
        ∀ᶠ n in atTop, ResponseEvolution Jc (T n) (V n) ∧
          MiddleEquation cube Z.window (I n) (s.L n) t (F z)
            (fun r => toEnergy c (f n (b n) r)) (T n) := by
  intro U
  obtain ⟨y,g,hg,he⟩ := h.middle s.large hb
  obtain ⟨T,V,θ,hV,hSol⟩ := hg.two_date hF z s.large ht
  obtain ⟨hMatch,hT⟩ := hg.agreement Y hF hδ ha hI ht hV
    (hSol.mono fun _ hn => hn.1.reverse 0 t) (θ := θ) (hSol.mono fun _ hn => hn.2.2)
  let D := fun n y => pulseLabFrame (base c) completedSectors (s.L n)
    (s.L n • toAmp c (toEnergy c y))
  have hu : (fun n => ((D n (y n)).trans ((F z).flow ((-1/c.hbar)*t))).trans
      (D n (g n t)).symm) =ᶠ[atTop] U := by
    filter_upwards [he] with n hn
    dsimp only [D,U,responseLocalTurn]
    rw [response_roundtrip c _ (hg.entry.valid n),response_roundtrip c _ (hg.valid n t),
      hn.1,hn.2]
    rfl
  refine ⟨hT.congr hu hu,T,V,hV,hMatch.congr hu,?_⟩
  filter_upwards [he,hSol] with n hn hs
  rw [← hn.2]
  exact ⟨hs.1,hs.2.1⟩

end QG.Scalar.Dynamics.Einstein
