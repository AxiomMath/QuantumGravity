import QG.Scalar.Dynamics.Einstein.Transport.OrbitTransport
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitFixedKicks
import QG.Scalar.Dynamics.Einstein.Transport.OrbitParticleNet
import QG.Scalar.Dynamics.Einstein.Transport.OrbitCompareNet

/-! The fixed annular comparison at a positive limiting restart
implies the moving suffix test through both actual rotations. -/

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
open QG.Scalar.Geometry (boundedReal_congr tangentComp tangentBound_comp)
open QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}
variable {z : ℕ → Amp}

def OrbitAnnular (A : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    (W : ℕ → Tangent) (u v : Amp) (t : ℝ) : Prop :=
  ∀ g, Annular g → Tendsto (fun n => normAmp
    ((W n).direct ((kickTangent A (hl n) (toAmp c u)).direct g) -
      (kickTangent A (hl n) (toAmp c v)).direct (orbitVariation c u t g))) atTop (𝓝 0)

theorem particle_directions_positive (transport : OrbitTransport e T)
    (hU : Canonical.GoodFamily e U) (hL : Tendsto L atTop atTop)
    (b : OrbitRestart e U L d h i a u t) (hu : 0 < xNorm 6 u)
    (ha : BroadEntry c L (fun _ => 1) (fun n => toAmp c (a n)))
    (hz : BroadEntry c L (fun _ => 1) (fun n => toAmp c (z n)))
    (hf : FittedCentre c L z) (hv : SmoothEnergy v)
    (hClose : Tendsto (fun n => xNorm 2 (z n - v)) atTop (𝓝 0))
    (hR : RotationLimit R) (hV : RotationLimit V)
    (hW : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n))
    (hAnnular : OrbitAnnular A hl W u v t) :
    ParticleDirections c T h i (particleTangent A hl a R) W
      (particleTangent A hl z V) := by
  obtain ⟨D,K,hK,hNext,hTest⟩ := transport.positive hU b hu
  let P n := kickTangent A (hl n) (toAmp c (a n))
  let Q n := kickTangent A (hl n) (toAmp c (z n))
  have haFit := b.fit.fitted
  have huCore := orbit_limit_core haFit ha b.smooth (b.close 2)
  have hvCore := orbit_limit_core hf hz hv hClose
  have hLeft : ∃ C : ℝ, ∀ᶠ n in atTop, TangentBound C (tangentComp (P n) (W n)) := by
    obtain ⟨B,hB⟩ := orbit_kick_bound A hl haFit (b.smooth 2) (b.close 2)
    obtain ⟨C,hC⟩ := hW
    exact ⟨B*C,(hB.and hC).mono fun _ h => tangentBound_comp h.1 h.2⟩
  have hRight : ∃ C : ℝ, ∀ᶠ n in atTop, TangentBound C (tangentComp (D n) (Q n)) := by
    obtain ⟨B,hB⟩ := orbit_kick_bound A hl hf (hv 2) hClose
    exact ⟨K*B,hB.mono fun n hn => tangentBound_comp (hK n) hn⟩
  have hFixed (g : Amp) (hg : Annular g) := orbit_fixed_kicks A hl haFit hf huCore hvCore
    (b.close 2) hClose hg.1 (hTest g hg).1 (hTest g hg).2 hW (hAnnular g hg)
  have hNet := (transport.directions hU b.member b.marked).1
  have hSuffix (g : Amp) (hg : Amplitude g) (j n : ℕ) :
      Amplitude (suffixLabel T h j n g) :=
    mapValid (T ((h n).take j)).continuous.1 (mapValid (T (h n)).continuous.2 hg)
  have hBare : ParticleDirections c T h i P W Q := by
    intro g hg
    have hIn := hSuffix g hg.1 i
    have hOut := hSuffix g hg.1 (i+1)
    have hCompare := orbit_compare_net (P := fun n => tangentComp (P n) (W n))
      (Q := fun n => tangentComp (D n) (Q n)) hLeft hRight hFixed hIn (hNet i g hg.1)
    refine hCompare.congr fun n => ?_
    exact normCongr (EventuallyEq.rfl.sub (boundedReal_congr (Q n).continuous.1
      (mapValid (D n).continuous.1 (hIn n)) (hOut n) (hNext n g hg.1)))
  refine hBare.rotation hR hV hW (fun g hg => ⟨?_,?_⟩)
  · exact orbit_kick_moving A hL hl haFit ha b.smooth (b.close 2)
      (hSuffix g hg.1 i) (hNet i g hg.1)
  · exact orbit_kick_moving A hL hl hf hz hv hClose
      (hSuffix g hg.1 (i+1)) (hNet (i+1) g hg.1)

end QG.Scalar.Dynamics.Einstein
