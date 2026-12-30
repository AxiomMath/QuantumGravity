import QG.Scalar.Dynamics.Einstein.Transport.OrbitSuccessor
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSoftPair
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSoftFlight
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFreeDirections

/-! The signed zero-limit step below the moving stage threshold. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (TangentBound xNorm_nonneg xNorm_zero xNorm_add_le xNorm_eq_of_ae x_zero)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp amplitude_norm_of_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {U : Set History}
    {L : ℕ → ℝ} {d h : ℕ → History} {y z : ℕ → Amp}

open Canonical.RadialDelay (Windows)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

variable {T : History → Tangent} {f : Factors x} {A : Shear c} {S : Sectors x.H}
    {W : Windows} {b : ℕ → ℝ} {a : ℕ → Amp}

theorem orbit_soft_step (pair : OrbitSoftPair f A S W) (clock : SoftOrbitFlight f S W.stage)
    (hU : Canonical.GoodFamily e U) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (i : ℕ) (hExact : Tendsto (fun n => xNorm 6 (Canonical.restart e (h n) i)) atTop (𝓝 0))
    (hSuffix : FreeSuffix c T h i)
    (hs : SmallSignal L b) (hl : ∀ n, 0 < L n)
    (hSmall : Tendsto (fun n => b n ^ 2 * (1 + (W.stage (L n ^ 5) : ℝ))) atTop (𝓝 0))
    (ha : FittedCentre c L a) (hEntry : BroadEntry c L b (fun n => toAmp c (a n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℕ → Amp, BroadEntry c (L ∘ φ) (b ∘ φ) z ∧
      OrbitSuccessor e T f A S (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ) i (a ∘ φ)
        (fun n => toEnergy c (z n)) := by
  let t (n : ℕ) := waitTime (h n) i
  obtain ⟨B,hB⟩ := orbit_wait_bounded e hU i
  have hTime (n : ℕ) : |t n| ≤ B := hB _ (hd n) _ (hm n)
  have hNext := marked_follow_take_succ_xNorm_tendsto_zero e hU hd hm i hExact
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  have ha0 : Tendsto (fun n => xNorm 2 (a n)) atTop (𝓝 0) :=
    ((hEntry.fitted hs.1 hb).2.1 2).congr fun n => xNorm_eq_of_ae 2 (toEnergy_toAmp c (a n))
  obtain ⟨φ,hφ,q,z,R,V,hq,hz,hR,hV,hStart,hEnd⟩ := pair hs hl hSmall hEntry t
  have hTop := hφ.tendsto_atTop
  have hL' := hs.1.comp hTop
  have hb' := hb.comp hTop
  obtain ⟨hzFit,hz0,_⟩ := hz.fitted hL' hb'
  obtain ⟨hqFit,hq0,_⟩ := hq.fitted hL' hb'
  obtain ⟨hg,he⟩ := orbit_entry_flight hq (t ∘ φ)
  have hp := hg.fitted hL' hb'
  simp only [he] at hp
  let p (n : ℕ) := freeFlight (t (φ n)) (toEnergy c (q n))
  have hP : FittedCentre c (L ∘ φ) p := hp.1
  have hP0 : Tendsto (fun n => normAmp (p n)) atTop (𝓝 0) := by
    simpa only [p, Function.comp_apply, xNorm_zero_eq_normAmp] using hp.2.1 0
  have hZ0 : Tendsto (fun n => normAmp (Canonical.follow e ((h n).take (i+1)))) atTop (𝓝 0) := by
    simpa only [xNorm_zero_eq_normAmp] using hNext 0
  have hFlight := clock hL' ⟨B,.of_forall fun n => hTime (φ n)⟩ hqFit hq0
    (hq.soft W hL' hb' (hSmall.comp hTop)) (t := t ∘ φ)
  have hDirs := particle_directions_free A (fun n => hl (φ n)) (ha.subseq hφ) hzFit
    (ha0.comp hTop) (hz0 2) hR hV (h ∘ φ) T i (t ∘ φ) (hSuffix.subseq hφ)
  refine ⟨φ,hφ,z,hz,?_,p,V,hEnd,?_,Or.inr ⟨hP,hP0,hZ0.comp hTop⟩⟩
  · exact OrbitFit.of_vanishing hzFit
      (fun n => (mark_bound e hU (hd (φ n)) (marked_take (hm (φ n)) (i+1))).1)
      hz0 (fun m => (hNext m).comp hTop)
  · exact ⟨_,R,_,hStart,hFlight,⟨1,.of_forall fun n => freeCutTangent_bound (t (φ n))⟩,hDirs⟩

end QG.Scalar.Dynamics.Einstein
