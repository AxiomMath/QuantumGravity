import QG.Scalar.Measurements.Stations.Optics.StationInverseDerivative
import QG.Scalar.Measurements.Survey.Apparatus.PilotWeakTangentDerivative
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! The inverse Hamiltonian velocity of a fixed laboratory column,
in the scaled clock of the same Einstein history. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingDatePairs
open private physicalVelocity_continuousOn from QG.Scalar.Measurements.Survey.Apparatus.PilotWeakTangentDerivative
open private bounded_inverse_continuousOn from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants} {F : EinsteinFlow c} {K T l r B : ℝ} {x : Amp}

theorem stationInverse_pair (U : Tangent) {f a : Amp} (hf : Amplitude f) (ha : Amplitude a) :
    (pairAmp (U.inverse f) a).im = (pairAmp f (U.direct a)).im := by
  rw [← U.symplectic _ _ (mapValid U.continuous.2 hf) ha,
    realFrame_pair_congr (U.onto f hf).1 EventuallyEq.rfl]

/-- Pull back the negative Hamiltonian generator evaluated at the
instantaneous solution. The test is held fixed in comoving units. -/
def stationInverseVelocity (F : EinsteinFlow c) (x : Amp) (R : ℝ → Tangent) (t : ℝ) (f : Amp) :=
  -(R t).inverse (toAmp c (vectorField (F.gradient.linearization (F.flow x t) (toEnergy c f))))

theorem stationInverse_derivative (I : F.TangentInterval K x T) (hl : -T ≤ l) (hr : r ≤ T)
    (R : ℝ → Tangent) (hB : 1 ≤ B) (bounds : ∀ t ∈ Icc l r, TangentBound B (R t))
    (matched : ∀ t ∈ Icc l r, ∀ v, AmpCore c v →
      (R t).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent x v t))
    (strong : ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) (Icc l r))
    {t : ℝ} (ht : t ∈ Ioo l r) {f : Amp} (hf : Amplitude f) (hs : SmoothEnergy (toEnergy c f)) :
    L2Limit (𝓝[≠] (0 : ℝ)) (fun s => s⁻¹ • ((R (t+s)).inverse f - (R t).inverse f))
      (stationInverseVelocity F x R t f) := by
  let q := toEnergy c f
  have he : toAmp c q =ᵐ[volume] f := QG.Scalar.Fields.toAmp_toEnergy c f
  have hq : AmpCore c q := ⟨hs,amplitude_congr he.symm hf⟩
  let p (s : ℝ) := F.gradient.linearization (F.flow x s) q
  let Q (s : ℝ) := toAmp c (vectorField (p s))
  have hQ (s : ℝ) : Amplitude (Q s) :=
    amplitude_velocity c (F.gradient.linearization_X (F.flow x s) q)
  have hJ : Icc l r ⊆ Icc (-T) T := Icc_subset_Icc hl hr
  have hy (s : ℝ) (hu : s ∈ Icc l r) :
      inBall F.gradient.radius (F.flow x s) ∧ SmoothEnergy (F.flow x s) := by
    obtain ⟨h,hsm,_⟩ := I.solved.2 s (hJ hu)
    exact ⟨⟨h.1,h.2.trans_le F.subset⟩,hsm⟩
  have hyC (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ F.flow x) (Icc l r) :=
    contDiffOn_zero.mpr fun s hu =>
      (solves_coordinates_hasDerivAt I.solved m s (hJ hu)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s => ampLp (Q s)) (Icc l r) :=
    physicalVelocity_continuousOn (g := p) (fun s _ => F.gradient.linearization_X (F.flow x s) q)
      (F.gradient.contDiffOn_linearization hy (fun _ _ => hq.1) hyC
        (fun _ => contDiffOn_const) 2).continuousOn
  have hi := bounded_inverse_continuousOn hB bounds strong hQ hc
  apply stationStrongDerivative_of_skew (g := fun s => (R s).inverse f)
    (v := fun s => -(R s).inverse (Q s)) (fun _ => mapValid (R _).continuous.2 hf)
    (fun s => amplitude_neg (mapValid (R s).continuous.2 (hQ s)))
  · have hn : ContinuousOn (fun s => ampLp (-(R s).inverse (Q s))) (Icc l r) :=
      hi.neg.congr fun s _ => ampLp_neg (mapValid (R s).continuous.2 (hQ s))
    exact hn.continuousAt (Icc_mem_nhds ht.1 ht.2)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu a ha
  have h := (matchedEinstein_test_derivative I hl hr hq R hB
    (fun s h b hb => ((bounds s h).2 b hb).1) matched strong ha).2 u hu
  rw [← neg_one_smul ℝ ((R u).inverse (Q u)), pairRealLeft, Complex.im_ofReal_mul, neg_one_mul,
    stationInverse_pair (R u) (hQ u) ha]
  apply h.congr_of_eventuallyEq
  exact .of_forall fun s => by
    dsimp only
    rw [stationInverse_pair (R s) hf ha, realFrame_pair_congr he EventuallyEq.rfl]

end QG.Scalar.Measurements.Stations
