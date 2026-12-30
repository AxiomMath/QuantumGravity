import QG.Scalar.Integration.LocalTests.RegisteredNearbyOuter
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRestoration
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadRowTransfer
import QG.Scalar.Integration.LocalTests.RegisteredTransferNewton

/-! The two exterior windows restrict the incoming and outgoing near tests to their transfer clip. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide narrow_borel wide_borel wide_of_narrow)
open QG.Scalar.Integration.RegisteredNearby (nearTest nearbyLift_transfer)
open private wideSupport wide_off_support from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

theorem broad_near_floor (c : Constants) (g : Bump) :
    ∃ floor : ℕ → ℝ, ∀ space : ℕ → ℝ, floor ≤ space →
      ∀ j, NewtonPositionTransfer c j (nearTest c g space j) 1 := by
  choose floor hf using fun j => eventually_atTop.mp (nearbyLift_transfer c g j zero_lt_one)
  exact ⟨floor,fun _ hs j => hf j _ (hs j)⟩

theorem broad_window_clip (c : Constants) (s : Schedule) (j : ℕ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let Q := E.P (Icc 0 (64*(c.mass*r j)))
    let A := E.bounded (fun e => narrow c s j e * narrow c s j e)
    let B := E.bounded (wide c j)
    ∀ x, A (Q x) = A x ∧ B (Q x) = B x := by
  intro E Q A B x
  let I := Icc 0 (64*(c.mass*r j))
  have hI : MeasurableSet I := measurableSet_Icc
  have hR : 0 < c.mass*r j := mul_pos (mass_pos c) (by unfold r; positivity)
  have hSub : wideSupport c j ⊆ I :=
    fun _ he => ⟨(by positivity : 0 ≤ c.mass*r j/4).trans he.1.le,
      he.2.le.trans (by linarith only [hR])⟩
  have hw (e : ℝ) (he : e ∉ I) : wide c j e = 0 :=
    wide_off_support (fun h => he (hSub h))
  have fix {f : ℝ → ℂ} (hf : IsBoundedBorel f) (h : ∀ e ∉ I, f e = 0) :
      E.bounded f (Q x) = E.bounded f x := by
    have eq : f * ind I = f := by
      funext e
      by_cases he : e ∈ I
      · simp [ind,he]
      · simp [ind,he,h e he]
    change E.bounded f (E.P I x) = _
    rw [← boundedInd E hI,boundedMul E hf (indBB hI),eq]
  refine ⟨fix (bbMul (narrow_borel c s j) (narrow_borel c s j)) ?_,fix (wide_borel c j) hw⟩
  intro e he
  have hn : narrow c s j e = 0 := by
    by_contra h
    exact zero_ne_one ((hw e he).symm.trans (wide_of_narrow h))
  exact mul_eq_zero_of_left hn _

end QG.Scalar.Dynamics.Radiation
