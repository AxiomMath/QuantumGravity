import QG.Scalar.Dynamics.Einstein.Transport.OrbitIncident
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPositiveStep

/-! Data of the strict-cone clock at a moving signed date.
All derivative comparisons are on fixed annular labels. The
zero date is supplied by the same regular cuts. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open QG.Scalar.Geometry (AmpCore boundedReal_congr tangentId tangentBound_id)
open QG.Scalar.Geometry.DifferenceProof (normCongr)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private physical_eq from QG.Scalar.Geometry.Flow.EinsteinTransport

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}
variable {s : ℕ → ℝ}

structure OrbitHighFlight (e : Canonical.Background X) (f : Factors X)
    (A : Shear c) (S : Sectors X.H) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    (s : ℕ → ℝ) (q p : ℕ → Amp) (W : ℕ → Tangent) (u : Amp) (t : ℝ) : Prop where
  entry : BroadEntry c L (fun _ => 1) p
  cut : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (s n)
    (toEnergy c (q n)) (toEnergy c (p n))) W
  bound : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n)
  small : xNorm 6 u = 0 → ∀ g, Annular g →
    Tendsto (fun n => normAmp ((W n).direct g - freeFlight (s n) g)) atTop (𝓝 0)
  positive : 0 < xNorm 6 u → OrbitAnnular A hl W u (e.flow u t) t ∧
    Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (p n)) - e.flow u t))
      atTop (𝓝 0)

theorem OrbitHighFlight.subseq (flight : OrbitHighFlight e f A S hl s q p W u t)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OrbitHighFlight e f A S (L := L ∘ φ) (fun n => hl (φ n)) (s ∘ φ)
      (q ∘ φ) (p ∘ φ) (W ∘ φ) u t := by
  obtain ⟨B,hB⟩ := flight.bound
  have hTop := hφ.tendsto_atTop
  refine ⟨flight.entry.subseq hTop,flight.cut.subseq hφ (.of_forall fun n => (hl n).le),
    ⟨B,hTop.eventually hB⟩,fun hu g hg => (flight.small hu g hg).comp hTop,?_⟩
  intro hu
  obtain ⟨hAnn,hExit⟩ := flight.positive hu
  exact ⟨fun g hg => (hAnn g hg).comp hTop,hExit.comp hTop⟩

/-- A zero wait in a live letter still requires an observation
and inverse change. It costs no active clock estimate. -/
theorem orbit_stationary_flight (f : Factors X) (S : Sectors X.H) (A : Shear c)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (transport : OrbitTransport e T)
    (hq : BroadEntry c L (fun _ => 1) q)
    (hu : AmpCore c u) (hSize : xNorm 6 u ≤ e.small)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (q n)) - u))
      atTop (𝓝 0)) :
    OrbitHighFlight e f A S hl (fun _ => 0) q q (fun _ => tangentId) u 0 := by
  have hEq := (e.evolution u e.small hu.1 hSize ⟨e.positive.2.1,le_rfl⟩).1.1
  have hAmp := physical_eq c hEq
  refine ⟨hq,orbit_stationary_cut f S hL q,⟨1,.of_forall fun _ => tangentBound_id⟩,?_,?_⟩
  · intro _ g _
    simp only [freeFlight_zero,tangentId,id_eq,sub_self,normAmp_zero]
    exact tendsto_const_nhds
  · intro _
    refine ⟨fun g hg => ?_,hLimit.congr fun _ => xNorm_eq_of_ae _ (EventuallyEq.rfl.sub hEq.symm)⟩
    have hVariation := transport.initial hu.1 hSize hg
    have hExit := (amplitude_congr hAmp).mpr hu.2
    have hProbe := (amplitude_congr hVariation).mpr hg.1
    refine tendsto_const_nhds.congr fun n => ?_
    let D := kickTangent A (hl n) (toAmp c (e.flow u 0))
    have he := boundedReal_congr D.continuous.1 hProbe hg.1 hVariation
    have hForm := (scale_kick_congr A (hl n) hExit hu.2 hAmp).2
    simp only [scaleKickForm,dite_eq_left (hl n)] at hForm
    have hCentre : D.direct g = (kickTangent A (hl n) (toAmp c u)).direct g := by
      dsimp only [D]
      rw [(kickTangent_apply A (hl n) _ hg.1).1,(kickTangent_apply A (hl n) _ hg.1).1,hForm]
    change 0 = normAmp ((kickTangent A (hl n) (toAmp c u)).direct g -
      D.direct (orbitVariation c u 0 g))
    rw [← hCentre,normCongr (EventuallyEq.rfl.sub he),sub_self,normAmp_zero]

end QG.Scalar.Dynamics.Einstein
