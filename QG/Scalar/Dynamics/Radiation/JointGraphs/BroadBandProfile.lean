import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLiftSpace
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadLiftNorm
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFactor

/-! Compression on the tested band, including the unrestricted exterior
factor. The endpoints of both rotations use the same detector list. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096


open QG.Scalar.Integration.RegisteredSplitting
open private split from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct

variable {c : Constants} {V : Set Space3}

def broadBandQ {V : Set Space3} (hV : MeasurableSet V) (n : ℕ) : Op completedHilbert :=
  ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n:ℝ))

theorem broad_band_project (hV : MeasurableSet V) (n : ℕ) :
    IsStarProjection (broadBandQ hV n) := by
  let N := (relativeEntry_countBandNumber V hV).spectral completedSectors
  have h := N.inter (Iic (n:ℝ)) (Iic (n:ℝ)) measurableSet_Iic measurableSet_Iic
  rw [inter_self] at h
  exact ⟨h.symm,N.symm _ measurableSet_Iic⟩

theorem broad_selected_lift (c : Constants) (hV : MeasurableSet V)
    {k : ℕ} {R : Op completedHilbert} (hR : NewtonHitSelected V k R) :
    ∃ K, R = bandLift c hV K := by
  obtain ⟨_,e,he,ho,hs,rfl⟩ := hR
  exact newton_hit_occupation_tail_bandLift e he ho c hV hs k

theorem broad_one_sub_lift {hV : MeasurableSet V}
    {R : Op completedHilbert} (hR : ∃ K, R = bandLift c hV K) :
    ∃ K, 1-R = bandLift c hV K := by
  obtain ⟨K,rfl⟩ := hR
  refine ⟨1-K,?_⟩
  have sub : bandLift c hV (1-K) = bandLift c hV 1 - bandLift c hV K :=
    map_sub (split (x := base c) hV).right.pull 1 K
  rw [sub,broad_lift_one]

theorem broad_mul_lift {hV : MeasurableSet V} {A B : Op completedHilbert}
    (hA : ∃ K, A = bandLift c hV K) (hB : ∃ K, B = bandLift c hV K) :
    ∃ K, A*B = bandLift c hV K := by
  obtain ⟨K,rfl⟩ := hA
  obtain ⟨M,rfl⟩ := hB
  exact ⟨K*M,(broad_lift_mul hV K M).symm⟩

/-- A total-count square estimate holds at the same band count for any
lift, with the same postselection on both squares. -/
theorem broad_band_selected_norm (hV : MeasurableSet V)
    {A R : Op completedHilbert} (hA : ∃ K, A = bandLift c hV K)
    {k : ℕ} (hR : NewtonHitSelected V k R) (n : ℕ) :
    ‖(1-R) * (broadBandQ hV n * A * broadBandQ hV n)‖ ≤
      ‖(1-R) * (newtonHitQ n * A * newtonHitQ n)‖ := by
  have hB : Commute (broadBandQ hV n) (1-R) :=
    (Commute.one_right _).sub_right (hR.band_count hV n).symm
  have hQ : Commute (newtonHitQ n) (1-R) :=
    (Commute.one_right _).sub_right (hR.count n).symm
  have h : ‖broadBandQ hV n * ((1-R)*A) * broadBandQ hV n‖ ≤
      ‖newtonHitQ n * ((1-R)*A) * newtonHitQ n‖ :=
    broad_band_lift_norm c hV
      (broad_mul_lift (broad_one_sub_lift (broad_selected_lift c hV hR)) hA) n
  have eq (Q : Op completedHilbert) (hQ' : Commute Q (1-R)) :
      Q * ((1-R)*A) * Q = (1-R) * (Q*A*Q) := by
    rw [← mul_assoc,hQ'.eq,mul_assoc (1-R) Q A,mul_assoc]
  rwa [eq _ hB,eq _ hQ] at h

variable {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C q ε j₀ W} {D : Bool → NewtonLocalGroup c}

theorem broad_path_lift (rot : NewtonLocalRotation Z D) :
    ∀ᶠ j in atTop, ∀ P : Op completedHilbert,
      (∀ n, newtonHitQ n * P * newtonHitQ n ∈ newtonHitSpace (newtonHitBand c j) n) →
      ∀ i t, ∃ K, newtonHitPath D i P t = bandLift c (nearBand_measurable c j) K := by
  filter_upwards [newton_hit_two_colours rot] with j bands P hP i t
  obtain ⟨V₀,V₁,h₀,h₁,h₂,first,last⟩ := bands
  let s : ℝ := if i then -1/c.hbar else 0
  have inner := fun m => (first.rotate (fun n => newtonHitSpace_mono h₀ n (hP n)) m s).1
  apply broad_lift_space
  intro n
  cases i
  · exact newtonHitSpace_mono (h₁.trans h₂) n ((first.rotate inner n t).1)
  · exact newtonHitSpace_mono h₂ n
      ((last.rotate (fun m => newtonHitSpace_mono h₁ m (inner m)) n t).1)

end QG.Scalar.Dynamics.Radiation
