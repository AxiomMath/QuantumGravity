import QG.Scalar.Fields.Peierls.WaitCausalGaugeLift
import QG.Scalar.Fields.Peierls.WaitFlatGaugeDeformation
import QG.Scalar.Fields.Peierls.WaitCausalHomogeneous

/-! The smooth spacetime vector from the exact Legendre gauge correction. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- The normal and tangential components of the strong multiplier,
expressed as the infinitesimal spacetime point change of this wait. -/
def wait_flatGaugeCorrectionVector {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (d : History) (i : ℕ) (u : ℝ → Potential 2) :
    Four → Four :=
  flatGaugeVector (waitLapse e d i)
    (fun p => (realizeAux ((0,u p.1) : Auxiliary 2)).2.1 p.2)
    (fun k p => waitShift e d i p k)
    (fun k p => (realizeAux ((0,u p.1) : Auxiliary 2)).2.2 k p.2)

/-- Evaluating the strong solution's translation orbit gives the smooth
spacetime correction on the unchanged signed wait. -/
theorem wait_flatGaugeCorrectionVector_smooth {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) :
    ContDiffOn ℝ ∞ (wait_flatGaugeCorrectionVector e d i u) (interior d i ×ˢ univ) := by
  obtain ⟨U,hU⟩ := wait_openADM e hd hi
  have hsub : interior d i ×ˢ (univ : Set Space3) ⊆ U ×ˢ univ :=
    prod_mono hU.interior_subset subset_rfl
  exact contDiffOn_flatGaugeVector (hU.lapse_smooth.mono hsub)
    (contDiffOn_flatGaugeMultiplier hu none) (fun k => (hU.shift_smooth k).mono hsub)
    (fun k => contDiffOn_flatGaugeMultiplier hu (some k))
    (fun p hp => (wait_ADM_positive e hd hi hp.1).2.1.ne')

/-- The exact weak Legendre correction on the open wait gives a spatially
smooth restoring vector, and the restored causal difference obeys the
homogeneous covariant linearized equation at every interior point. -/
theorem EinsteinFlow.wait_causalDifference_legendreRestoration {c : Constants}
    (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let y := Canonical.segment e d i
        ∀ J, CompleteSource g φ I J →
          ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
            WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
            ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
              ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
                (I ×ˢ univ) ∧
              (let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
               ∀ p : Four, p.1 ∈ I → HasDerivAt
                (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) p) 0 0) ∧
              let trP := gaugeLegendreTraceRate c (waitSpatialMetric e d i) (waitLapse e d i)
                (fun k p => waitShift e d i p k) (ret.1 - adv.1)
              ∀ t ∈ I, ∀ b : TestAux, b.2 = 0 →
                HasDerivAt (fun s : ℝ => weakVariation c (y t)
                  (realizeAux (F.base.w (coordinates 2 (y t)) + s • ((0,u t) : Auxiliary 2)))
                  (testAux (ellipticAux b)))
                  (∑ k : AuxiliarySlot, ∫ z, flatGaugeDefectCoefficient
                    (causalDifferenceSpatialMetric ret adv) trP k (t,z) *
                    testSlot k (ellipticAux b) z) 0 := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_legendreCorrection F
  refine ⟨r,hr,hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hs ht d i hd hi I g φ y J hJ
  obtain ⟨ret,adv,hr,ha,hrCarry,haCarry,u,hu,hOrbit,hTests⟩ := hSolve e he hf hl hs ht hd hi J hJ
  exact ⟨ret,adv,hr,ha,hrCarry,haCarry,u,hu,hOrbit,
    wait_causalDifference_movePoints_homogeneous e hd hi hr ha
      (wait_flatGaugeCorrectionVector_smooth e hd hi hOrbit), hTests⟩

end QG.Scalar.Fields
