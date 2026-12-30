import QG.Scalar.Measurements.Stations.Writing.StationCopyControl
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Geometry.Flow.StrongTransport

/-! The fixed angular spaces for all data and pilot factors, and the unprojected time paths. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical.Stations Canonical.StationFlags
open private tangent_inverse_continuousOn from QG.Scalar.Geometry.Flow.StrongTransport

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {w : Field x}
  {χ : Test} {b L C : ℝ} {P : Prior e χ b modes} {N : ℕ}

/-- Six independent fields in addition to the data fields. The two
bumps of each grazing arm use the same field. -/
def stationCopySpaces (B : StationAzimuthBasis modes) (T : PilotPlan w P N L C)
    (q : Finset ℕ) (a : ℝ) (s : ℕ) : Fin s ⊕ Fin 6 → Submodule ℂ RealFrameAmbient :=
  Sum.elim (fun i => B.space q (stationAzimuthWindow N a i))
    (fun i => B.space (T.bands i).band univ)

instance stationCopySpacesComplete (B : StationAzimuthBasis modes) (T : PilotPlan w P N L C)
    (q : Finset ℕ) (a : ℝ) (s : ℕ) (i : Fin s ⊕ Fin 6) :
    CompleteSpace (stationCopySpaces B T q a s i) := by
  cases i <;> exact B.spaceComplete _ _

theorem StationAzimuthBasis.copies (B : StationAzimuthBasis modes) (T : PilotPlan w P N L C)
    {q : Finset ℕ} (hq : ∀ i, Disjoint q (T.bands i).band)
    {a : ℝ} (ha : 0 < a) (s : ℕ) (basis : WhiteBasis) :
    Nonempty (StationCopies x (stationCopySpaces B T q a s)) := by
  refine stationCopies x basis ?_ (B.separated T hq ha s)
  intro i
  cases i <;> exact B.space_screen _ _

variable {F : Geometry.EinsteinFlow c} {S : History → Tangent} {H : Harmonics}
    {Q : Prior e χ b H} {ι : Type} [Fintype ι]

/-- The frame at the true date, with its programmed centre held fixed. -/
theorem stationCopyAxes (hF : QG.Scalar.Integration.PilotBounds F e S) (β : Q.box) (hL : 0 < L)
    (t : ℝ) (T : OscFrame w ι) (I : Finset ι) :
    let g := fun s => returnedGroup w S (Q.z β.val) L t T I (s-t)
    (∀ s, Shift (fun j => g s (j,false)) (fun j => g s (j,true))) ∧
      ∀ u ∈ Icc 0 Q.time, ∀ j,
        Tendsto (fun s => normAmp (g s j - g u j)) (𝓝[Icc 0 Q.time] u) (𝓝 0) := by
  intro g
  have h (s : ℝ) : Shift (fun j => g s (j,false)) (fun j => g s (j,true)) := by
    simpa only [g,returnedGroup,add_zero,add_sub_cancel] using
      stationReturnedGroup_shift S (Q.z β.val) hL s T I
  refine ⟨h,?_⟩
  intro u hu j
  obtain ⟨K,hK,hS⟩ := stationPrior_transport hF
  have ha : Amplitude (axis T (j.1.val,j.2)) := by
    cases j with
    | mk i b =>
      cases b
      · exact (T.skew.1 i.val).1
      · exact (T.skew.1 i.val).2
  have hc := tangent_inverse_continuousOn hK (fun r hr => ((hS β).1 r hr).1) (hS β).2
    (dilate_valid (inv_pos.mpr hL) ha)
  have hc' : ContinuousOn (fun s => ampLp (g s j)) (Icc 0 Q.time) := by
    simpa only [g,returnedGroup,add_sub_cancel] using hc
  refine (tendsto_iff_dist_tendsto_zero.mp (hc' u hu)).congr fun s => ?_
  have hs := stationAxis_valid (h s) j
  have ht := stationAxis_valid (h u) j
  rw [dist_eq_norm,← ampLp_sub hs ht,ampLp_norm (amplitude_sub hs ht)]

end QG.Scalar.Measurements.Stations
