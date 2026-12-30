import QG.Scalar.Fields.Peierls.WaitEulerLagrange
import QG.Scalar.Fields.Slices.WaitGreenReciprocity

/-! The explicit Lagrange identity on the matched signed Einstein wait. -/

noncomputable section

open Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry (EinsteinFlow)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)

/-- The exact linearized Euler equations on a regular wait obey the local Einstein–scalar
Lagrange identity for both Green fields. -/
theorem wait_green_eulerLagrange {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {J K u v : Source}
    (hu : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K u true)
    (hv : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J v false) :
    EulerPairLagrangeIdentity c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) u v
      (einsteinScalarLagrangeCurrent c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) u v) := by
  let I := interior d i
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let S : Set Four := Prod.fst ⁻¹' I
  have hI : IsOpen I := isOpen_Ioo
  have hS : IsOpen S := hI.preimage continuous_fst
  have hG (a b : Index) : ContDiffOn ℝ ∞ (fun q => g q a b) S :=
    (waitWaveCoefficient_smooth e hd hi (.metric a b)).mono fun _ hp => ⟨hp, mem_univ _⟩
  have hΦ : ContDiffOn ℝ ∞ φ S :=
    (waitWaveCoefficient_smooth e hd hi .scalar).mono fun _ hp => ⟨hp, mem_univ _⟩
  have hentries {m : Metric4} (hm : ContDiffOn ℝ ∞ m S) (a b : Index) :
      ContDiffOn ℝ ∞ (fun q => m q a b) S := fun p hp =>
    (contDiffAt_metric_iff.mp (hm.contDiffAt (hS.mem_nhds hp)) a b).contDiffWithinAt
  have hum : ContDiffOn ℝ ∞ u.1 S := contDiffOn_infty.mpr fun n => (hu.1 n).1
  have hus : ContDiffOn ℝ ∞ u.2 S := contDiffOn_infty.mpr fun n => (hu.1 n).2
  have hvm : ContDiffOn ℝ ∞ v.1 S := contDiffOn_infty.mpr fun n => (hv.1 n).1
  have hvs : ContDiffOn ℝ ∞ v.2 S := contDiffOn_infty.mpr fun n => (hv.1 n).2
  have hreg := (actualWait_metric_regularity (e := e) hd hi).2.2
  intro p hp
  exact einsteinScalar_euler_lagrange_at_solution hS hG (fun q hq => (hreg q hq).1)
    (fun q hq => (hreg q hq).2) hΦ (hentries hum) hus (fun q hq => (hu.2 q hq).1)
    (hentries hvm) hvs (fun q hq => (hv.2 q hq).1) hp (wait_fieldEq_interior e hd hi hp)

/-- On one common entrance radius, the advanced and retarded selections
satisfy both crossed Green identities, Peierls antisymmetry, and vanishing
between causally separated complete sources. -/
theorem EinsteinFlow.wait_Green_reciprocity {c : Constants} (F : EinsteinFlow c) :
    ∃ ρ > (0 : ℝ), ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let I := interior d i
        ∃ (ret adv : Source → Source),
          (∀ J, CompleteSource g φ I J → Green c g φ I J (ret J) true ∧ Green c g φ I J (adv J) false) ∧
          ∀ J K, CompleteSource g φ I J → CompleteSource g φ I K →
            sourcePair g J (ret K) = sourcePair g K (adv J) ∧
            sourcePair g J (adv K) = sourcePair g K (ret J) ∧
            sourcePair g J (ret K - adv K) = -sourcePair g K (ret J - adv J) ∧
            ((∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) →
              sourcePair g J (ret K - adv K) = 0) := by
  obtain ⟨ρ, hρ, hsize, h⟩ := EinsteinFlow.wait_Green_reciprocity_of_eulerLagrange F
  refine ⟨ρ, hρ, hsize, ?_⟩
  intro x e hflow hlift hsmall htime d i hd hi
  exact h e hflow hlift hsmall htime hd hi (fun hU hV => wait_green_eulerLagrange e hd hi hU hV)

end QG.Scalar.Fields
