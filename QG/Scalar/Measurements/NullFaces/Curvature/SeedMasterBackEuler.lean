import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShiftMomentum
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShiftRows
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackClock
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSpatial
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesisEuler

/-! Recovery of the Cartesian field equations on neighborhoods of every
positive interior graph sphere, with precisely the physical column data. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

/-- A single column solves the full Euler equation on an open neighborhood
of each graph sphere. All directions use a common quotient neighborhood. -/
theorem SeedMasterAmplitude.Realizes.euler {v : SeedMasterAmplitude} {j : ModeIndex}
    (h : v.Realizes P hχ hz positive s Y j)
    (A : SeedMasterAnnularChart P hχ hz positive s O) (H : Harmonics) :
    let D := P.realize hχ hz
    let W := v.metric P H j
    ∀ r ∈ Ioo 0 P.rim, ∀ᶠ a in 𝓝 (s*(P.rim-r),r), ∀ n : Space3, ‖n‖ = 1 →
      HasDerivAt (fun t : ℝ => fieldEq c (D.g+t • W.1) (D.field+t • W.2)
        (radialMap P.q a n)) 0 0 := by
  intro D W r hr
  have hNear : ∀ᶠ a in 𝓝 (s*(P.rim-r),r), a ∈ O ∧ v.SmoothAt a ∧
      (if j.type = .odd then v.OddAt D (angular j) a else v.EvenAt P positive j a) := by
    filter_upwards [A.isOpen.mem_nhds (A.graph r hr).1,(h r hr).1] with a ha hv
    obtain ⟨hs,hRows⟩ := hv
    refine ⟨ha,hs,?_⟩
    by_cases hj : j.type = .odd
    · rw [ite_eq_left hj] at hRows ⊢
      exact hRows.1
    · rw [ite_eq_right hj] at hRows ⊢
      exact hRows.1
  obtain ⟨U,hSub,hU,hp⟩ := mem_nhds_iff.mp hNear
  have hPatch : U ⊆ D.patch := fun _ ha => A.patch (hSub ha).1
  have hFlat (a : QuotientPoint) (ha : a ∈ U) (hf : positive = false) (_ : j.degree < 2) :
      D.φ =ᶠ[𝓝 a] 0 :=
    (A.isOpen.eventually_mem (hSub ha).1).mono fun q hq => (A.flat hf q hq).2.2.2
  have hEuler := v.metric_euler_of_time P hχ hz H j positive U hU hPatch
    (fun _ ha => (hSub ha).2.1) (fun _ ha => (hSub ha).2.2) hFlat
  refine (hU.eventually_mem hp).mono fun a ha n hn =>
    hEuler ?_ _ ⟨a,ha,n,hn,rfl⟩
  intro R q hq T h01 h12 h13
  obtain ⟨_,hs,hRow⟩ := hSub hq
  have hShift (i : Index) (hi : i = 2 ∨ i = 3) (h1 : T 1 i = 0) : T 0 i = 0 := by
    have hDiff : T 0 i - D.V q/q.2 * T 1 i = 0 :=
      (v.metric_timeAngular_rows P hχ hz H j R (hPatch hq) hs i hi).trans
        (v.timeAngular_zero P hχ hz H j R positive (hPatch hq) hs hRow (hFlat q hq) _ i)
    simpa only [h1,mul_zero,sub_zero] using hDiff
  exact ⟨v.metric_time_zero P hχ hz H j R positive (hPatch hq) hs hRow (hFlat q hq) h01,
    hShift 2 (.inl rfl) h12,hShift 3 (.inr rfl) h13⟩

/-- Euler equation of the finite synthesis, for the same harmonic system
used by the normalized reads. -/
theorem SeedMasterAmplitudeFamily.euler
    (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (A : SeedMasterAnnularChart P hχ hz positive s O) (H : Harmonics) :
    let D := P.realize hχ hz
    ∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
      let V := U.physical H
      ∀ᶠ q in 𝓝 (radialMap P.q (s*(P.rim-r),r) n),
        HasDerivAt (fun t : ℝ => fieldEq c (D.g + t • V.1) (D.field + t • V.2) q) 0 0 :=
  U.euler_of_columns A H fun j hj => (U.realizes j hj).euler A H

end QG.Scalar.Measurements.Stations
