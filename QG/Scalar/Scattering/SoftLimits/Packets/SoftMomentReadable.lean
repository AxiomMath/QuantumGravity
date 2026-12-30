import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticOperator
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical

open private softQuarticCut_measurable from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticOperator
open private conversion_slotBound conversion_slotForm_entry conversionRestMass
  from QG.Scalar.Scattering.Clustering.FastConversionOperatorCore
open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_slotMeasure from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

theorem softMoment_readable {c : Constants} {x : Realized c}
    (p : Packets x) (d : ActiveBands.Data) (A : CollisionData)
    (hc : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    (k : ℕ) {P Q : Set (Shell 2)} (hP : IsCompact P) (hQ : IsCompact Q)
    (hPf : ∀ q ∈ P, total q ∈ futureCone) (hQf : ∀ q ∈ Q, total q ∈ futureCone)
    {u v : Sector 2} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    RadialForms.readable p (softQuarticCut d A c P Q k 0) u v := by
  let K := softQuarticCut d A c P Q k 0
  have hK (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j) :=
    softQuarticCut_measurable d A c hP.measurableSet hQ.measurableSet k 0 i j
  obtain ⟨B, hB, hb, _⟩ := softQuartic_band d A c hc k hP hQ hPf hQf
  have hbound (q r : Shell 2) (i j : Spins 2) (he : total q = total r) :
      ‖K q r i j‖ ≤ B := by
    by_cases hm : q ∈ P ∧ r ∈ Q
    · simpa only [K, softQuarticCut, hm, true_and, ite_true, lt_irrefl, ite_false] using
        hb q hm.1 r hm.2 he i j
    · simpa only [K, softQuarticCut, hm, ite_false, norm_zero] using hB
  let o : Shell 0 := Fin.elim0
  let : IsFiniteMeasure (volume : Measure (Shell 0)) := by
    rw [Measure.volume_pi_eq_dirac o]
    infer_instance
  have hU (i : Spins 2) : MemLp (fun z : Shell 0 × Shell 2 => cartesian c u z.2 i)
      2 (lowerClock_cartesianMeasure 0 0) := (hu.1 i).comp_snd _
  have hV (j : Spins 2) : MemLp (fun z : Shell 0 × Shell 2 => cartesian c v z.2 j)
      2 (lowerClock_cartesianMeasure 0 0) := (hv.1 j).comp_snd _
  let U (i : Spins 2) : LowerClockCartesianL2 0 0 := (hU i).toLp _
  let V (j : Spins 2) : LowerClockCartesianL2 0 0 := (hV j).toLp _
  have hInt := (conversion_slotForm_entry p (m := 0) (l := 0) (n := 0) K
    (fun _ => u) (fun _ => v) U V (fun _ _ => B * conversionRestMass)
    (conversion_slotBound p K 0 hK hB hbound)
    (fun i => (hU i).coeFn_toLp) (fun j => (hV j).coeFn_toLp)).1
  let μ := p.measure 2 2
  let : SigmaFinite μ := conservation_sigmaFinite (p.coarea 2 2 le_rfl le_rfl)
  change Integrable (fun z : Shell 0 × (Shell 2 × Shell 2) => contraction K u v z.2)
    ((volume : Measure (Shell 0)).prod μ) at hInt
  have hrow := hInt.prod_right_ae
  rw [Measure.volume_pi_eq_dirac o, MeasureTheory.ae_dirac_eq] at hrow
  change Integrable (contraction K u v) μ
  simpa only [Filter.eventually_pure] using hrow

end QG.Scalar.Scattering
