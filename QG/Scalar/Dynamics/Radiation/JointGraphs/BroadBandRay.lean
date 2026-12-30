import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSpectral
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadBandProfile
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadRay
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadRaySplit

/-! Sharp total-energy intervals on selected columns with arbitrary
spectators. First restrict the additive weight to the tested band,
then allow every exterior energy as a parameter. -/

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


variable {V U : Set Space3} {n k : ℕ} {R : Op completedHilbert}

theorem broad_band_shell_commute (hV : MeasurableSet V) (n : ℕ) (A : ShellObservable ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Commute (broadBandQ hV n) ((A.spectral completedSectors).P S) :=
  shell_commute completedSectors _ _ measurableSet_Iic hS

private theorem broad_band_absorb {A B : Op completedHilbert}
    (hB : IsStarProjection B) (h : Commute B A) : B * A * B = A * B := by
  rw [h.eq,mul_assoc,hB.isIdempotentElem.eq]

theorem broad_band_ray (hV : MeasurableSet V) (hU : U ⊆ V)
    (A : ShellObservable ℝ) (h : Space3 → ℝ) (hh : Measurable h)
    (hA : ∀ n (p : Shell 1) (q : Shell n),
      A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q)
    (hP : (∃ a, ∀ p ∈ U, h p = a) ∨ ∀ t : ℝ, ∀ᵐ p ∂volume, p ∈ U → h p ≠ t)
    (n : ℕ) (hR : NewtonHitSelected U k R) :
    NewtonHitUniform U k (fun s : ℝ => (A.spectral completedSectors).P (Iic s) *
      (R * broadBandQ hV n)) := by
  let c := ScalarModel.BH.units
  let B := broadBandQ hV n
  obtain ⟨I,O,hAdd,hI,hIn,hOut⟩ := broad_ray_split c hV A h hh hA
  have hPI : (∃ a, ∀ p ∈ U, V.indicator h p = a) ∨
      ∀ t : ℝ, ∀ᵐ p ∂volume, p ∈ U → V.indicator h p ≠ t := by
    rcases hP with ⟨a,ha⟩|hP
    · exact .inl ⟨a,fun p hp => (indicator_of_mem (hU hp) h).trans (ha p hp)⟩
    · exact .inr fun t => (hP t).mono fun p hp hu => by rw [indicator_of_mem (hU hu)]; exact hp hu
  have hY := broad_selected_lift c hV (hR.mono hU)
  obtain ⟨K,hK⟩ := broad_mul_lift hY (broad_band_count_lift c hV n)
  have hYO (S : Set ℝ) (hS : MeasurableSet S) :
      Commute (R*B) ((O.spectral completedSectors).P S) := by
    rw [show R*B = _ from hK]
    exact hOut S hS K
  intro ε hε
  filter_upwards [newton_hit_ray I (V.indicator h) (hh.indicator hV) hI hPI n hR ε hε]
    with F hF s
  have hSel := (F.selected k).mono hU
  obtain ⟨M,hM⟩ := broad_one_sub_lift (broad_selected_lift c hV hSel)
  have hX (S : Set ℝ) (hS : MeasurableSet S) :
      Commute (1-F.high k) ((O.spectral completedSectors).P S) := by
    rw [hM]
    exact hOut S hS M
  rw [← mul_assoc]
  apply broad_spectator_ray hAdd hX hYO hε
  intro t
  let P := (I.spectral completedSectors).P (Iic t)
  have hB : Commute B (P*R) :=
    (broad_band_shell_commute hV n I measurableSet_Iic).mul_right (hR.mono hU |>.band_count hV n).symm
  have hQ : Commute (newtonHitQ n) P :=
    shell_commute completedSectors ShellObservable.number I measurableSet_Iic measurableSet_Iic
  have norm := broad_band_selected_norm hV
    (broad_mul_lift (hIn (Iic t) measurableSet_Iic) hY) hSel n
  change ‖(1-F.high k) * (B * (P * R) * B)‖ ≤
    ‖(1-F.high k) * (newtonHitQ n * (P * R) * newtonHitQ n)‖ at norm
  rw [broad_band_absorb (broad_band_project hV n) hB,
    broad_band_absorb (newtonHitQ_project n) (hQ.mul_right (hR.count n).symm),
    mul_assoc P,mul_assoc P] at norm
  rw [mul_assoc]
  exact norm.trans (hF t)

end QG.Scalar.Dynamics.Radiation
