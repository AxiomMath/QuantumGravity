import QG.Scalar.Scattering.LateTime.Waves.LateManyBox
import QG.Scalar.Scattering.LateTime.Waves.LateManyImage
import QG.Scalar.Scattering.LateTime.Angles.LateAngularInput

/-! Split the actual gated raw Cartesian input into a finite sum of
measurable single phases. The same decomposition serves both directions. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private late_cartesian_box from QG.Scalar.Scattering.LateTime.Waves.LateManyImage

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

variable {c : Constants} {x : Realized c} {m n N J : ℕ} {t E B D L : ℝ}

def lateManySlot (c : Constants) (t : ℝ) (p : SignedPhasePartition (2+m+n))
    (f : Sector (2+m+n)) (a : Spins n) (i : Spins (2+m)) (k : Shell n × Shell (2+m)) : ℂ :=
  signedPhaseFactor c p t (Fin.append k.2 k.1) * lateSlotInput f a i k

theorem LateManyProfile.measurable_slot {f : Sector (2+m+n)} (hf : LateManyProfile c E D L f)
    (hL : 0 ≤ L) (t : ℝ) (p : SignedPhasePartition (2+m+n)) (a : Spins n) (i : Spins (2+m)) :
    Measurable (lateManySlot c t p f a i) :=
  ((signedPhaseFactor_measurable c p t).mul (hf.continuous hL (Fin.append i a)).measurable).comp
    (append_swap_volume_preserving (2+m) n).measurable

theorem LateManyWave.raw {u : x.H.E} (hu : LateManyWave x N t E D L u) (ϑ : Cutoff)
    (a : Spins n) (i : Spins (2+m)) (hE : E < B)
    (hcap : E ≤ c.mass * Real.exp (-(((2+m+n : ℕ) : ℝ)^2))) (hJ : 2+m+n ≤ J)
    (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∃ v : SignedPhasePartition (2+m+n) → LowerClockCartesianL2 m n,
      lowerClock_rawColumn ϑ m n a i (Canonical.LowerClock.cut x B J u) = ∑ p, v p ∧
        ∀ p, v p = 0 ∨ (FieldMany p ∧ ∃ f : Sector (2+m+n), LateManyProfile c E D L f ∧
          ⇑(v p) =ᵐ[(volume : Measure (Shell n)).prod volume] lateManySlot c t p f a i) := by
  obtain ⟨f,hf,hz,hw⟩ := hu.cut hE hcap (by omega) hJ hD hL
  obtain ⟨_,_,hbox⟩ := late_cartesian_box m n
  let g (p) := lateManySlot c t p (f p) a i
  have hs (p) (k) (h : g p k ≠ 0) : ‖Fin.append k.2 k.1‖ ≤ 1 :=
    ((hf p).support _ (Fin.append i a) (right_ne_zero_of_mul h)).1
  have hb (p) (k) : ‖g p k‖ ≤ D := by
    unfold g
    rw [lateManySlot,norm_mul,signedPhaseFactor_norm,one_mul]
    exact (hf p).size _ _
  choose v hv _ using fun p => hbox hD (g p) ((hf p).measurable_slot hL t p a i) (hs p) (hb p)
  refine ⟨v,?_,?_⟩
  · apply Lp.ext
    filter_upwards [late_raw_input ϑ hw a i,Lp.coeFn_finsetSum Finset.univ v,
      ae_all_iff.mpr hv] with k hk he hg
    rw [hk,he,Finset.sum_apply]
    exact Finset.sum_congr rfl fun p _ => (hg p).symm
  intro p
  by_cases hp : FieldMany p
  · exact Or.inr ⟨hp,f p,hf p,hv p⟩
  left
  apply Lp.ext
  refine (hv p).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 _).symm)
  exact .of_forall fun k => by simp only [g,lateManySlot,lateSlotInput,hz p hp,Pi.zero_apply,mul_zero]

end QG.Scalar.Scattering
