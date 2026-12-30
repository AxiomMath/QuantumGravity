import QG.Scalar.Integration.Experiments.RegisteredMarkedSquare
import QG.Scalar.Integration.Experiments.RegisteredPrincipalSquare
import QG.Scalar.Integration.Emission.RegisteredPolygonCopies

/-! A single positive free-energy interval for both ordered columns
and every finite order of the dated colour expansion. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields Scattering
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (PolygonCopies)
open private response_square_enclosure from QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable (c : Constants)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

private theorem square_interval {J b : ℝ} (hJ : 0 < J) (hb : 0 < b) :
    ∃ a ∈ Ioc (0 : ℝ) b, ∀ v, boundedEnergy X₀ a v →
      SquareCap X₀ (Real.sqrt (J/2)) v := by
  have hl : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let j := (J/2)/c.length^2
  have hj : 0 < j := div_pos (half_pos hJ) (pow_pos hl _)
  let a := min b (c.hbar * Real.sqrt j / 2)
  have hm := mul_pos c.quantum (Real.sqrt_pos.mpr hj)
  have ha : 0 < a := lt_min hb (half_pos hm)
  have h : a / c.hbar < Real.sqrt j :=
    (div_lt_iff₀ c.quantum).mpr ((min_le_right _ _).trans_lt
      ((half_lt_self hm).trans_eq (mul_comm _ _)))
  have gap : (a / c.hbar)^2 < j :=
    (pow_lt_pow_left₀ h (div_pos ha c.quantum).le (by decide : (2 : ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hj.le)
  refine ⟨a, ⟨ha, min_le_left _ _⟩, fun v hv => ?_⟩
  have low := response_square_enclosure (H := (X₀).H) completedSectors j v
  rw [response_square_cut_zero_of_boundedEnergy (S := completedSectors) rfl gap hv, add_zero] at low
  have hcap := SquareCap.spectral (x := X₀) completedSectors rfl hJ.le v
  rw [← low]
  exact hcap

set_option backward.isDefEq.respectTransparency false in
/-- The energy interval precedes the opening floor. It works for all
counts at once, hence in particular at n+d for each requested d. -/
theorem eventually_datedFloor {J b : ℝ} (hJ : 0 < J) (hb : 0 < b) :
    ∃ a > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
      (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)
      {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan (L.family H P).finalLaws axes m)
      (o : OperatingData completedHilbert)
      (d : Canonical.BH.HighClock (finalCut (L.family H P) p o)
        (registeredFactors (L.family H P) p o) J) (E : FieldPrincipalEnclosure d),
      N ≤ d.s.floor → (ofClock (L.family H P) p o d).OnCarrier P.placement →
      O.Q = (ofClock (L.family H P) p o d).Q P.placement.map →
      PolygonCopies L.generators C₀ N →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported X₀ u
        (fun _ k _ => J/2 ≤ ∑ i, frequency c (k i) ^ 2)) →
      ∀ Q : FactorMap (elementaryBoundary c), (∀ v, boundedEnergy X₀ b v → Q.map v = v) →
      let F := L.family H P
      let f := registeredFactors F p o
      ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
        ∀ v, boundedEnergy (finalCut F p o) a v → U v = v := by
  obtain ⟨a, ⟨ha, hab⟩, interval⟩ := square_interval (c := c) hJ hb
  refine ⟨a, ha, (eventually_late_square c (Real.sqrt (J/2)) (Real.sqrt_nonneg _)).mono ?_⟩
  intro N hN τ C₀ S T O L H P axes m p o d E floor carrier head copies reserve Q outer F f U hU v hv
  have low := interval v hv
  have fix := hN L H P (Z := ofClock F p o d) floor carrier head copies.tuples low
  have hs := Real.sq_sqrt (half_pos hJ).le
  have place : f.placement v = v := SquareCap.placement E
    (hs.trans_le (half_le_self hJ.le)) (by rw [hs]; exact reserve) low
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fix.1
  · exact fix.2.1
  · exact fix.2.2.1
  · exact fix.2.2.2.1
  · exact place
  · exact outer v (boundedEnergy_mono hab hv)

end QG.Scalar.Integration.Marked
