import QG.Scalar.Fields.Peierls.WaitRestoredConstraintPair
import QG.Scalar.Fields.Peierls.WaitGaugeRestoredAddition
import QG.Scalar.Fields.Peierls.WaitGaugeRatePair
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! The spatial boundary form of two complete causal differences. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.ProperChange QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

private theorem fullCanonicalForm_add_right
    {U V G : Space3 → Direction} (hU : CanonicalDirectionL2 U) (hV : CanonicalDirectionL2 V)
    (hG : CanonicalDirectionL2 G) (hz : fullCanonicalForm G U = 0) :
    fullCanonicalForm U (fun x => addCanonicalDirection (V x) (G x)) = fullCanonicalForm U V := by
  rw [fullCanonicalForm_skew U, (fullCanonicalForm_add_compactGauge
    (integrable_canonical_pairing_of_l2 hV hU) ⟨integrable_canonical_pairing_of_l2 hG hU,hz⟩).2,
    ← fullCanonicalForm_skew]

/-- The selected smooth lapse and shift restorations of both compact
Green differences preserve their uncut spatial canonical form. This
uses the linearized constraints of each compact difference and the
mixed gauge identity on the same stationary background. -/
theorem wait_causalDifferences_eq_restoredCanonicalForm {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {t : ℝ} (ht : t ∈ interior d i)
    (H : let y := Canonical.segment e d i t
      let a := e.lift y
      let z := Canonical.Energy.data y
      HamiltonianRateJetBounds (z.metric c (Canonical.Energy.potentials a))
        (z.momentum c (Canonical.Energy.potentials a)) (1 + a.2.1) a.2.2 z.pi (partialD z.phi))
    {J K r a s b : Source}
    (hjr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (hja : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hkr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K s true)
    (hka : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K b false)
    (hjrC : WaitSpatialCarrier d i r) (hjaC : WaitSpatialCarrier d i a)
    (hkrC : WaitSpatialCarrier d i s) (hkaC : WaitSpatialCarrier d i b)
    {u v : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,v p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let X := wait_flatGaugeCorrectionVector e d i u
    let Y := wait_flatGaugeCorrectionVector e d i v
    fullCanonicalForm (fun z => boundaryLegendreDirection c g φ (r - a) (t,z))
      (fun z => boundaryLegendreDirection c g φ (s - b) (t,z)) =
    fullCanonicalForm (fun z => boundaryLegendreDirection c g φ (Null.movePoints g φ (r - a) X) (t,z))
      (fun z => boundaryLegendreDirection c g φ (Null.movePoints g φ (s - b) Y) (t,z)) := by
  intro g φ X Y
  let y := Canonical.segment e d i t
  let p := Canonical.Energy.potentials (e.lift y)
  let z := Canonical.Energy.data y
  let C : Auxiliary 2 := (0,u t)
  let D : Auxiliary 2 := (0,v t)
  let U (ξ : Space3) := boundaryLegendreDirection c g φ (r - a) (t,ξ)
  let V (ξ : Space3) := boundaryLegendreDirection c g φ (s - b) (t,ξ)
  let G := generator c z p (realizeAux C).2.1 (realizeAux C).2.2
  let R := generator c z p (realizeAux D).2.1 (realizeAux D).2.2
  have hBr := segment_branch e hd hi ht
  have hφ := Canonical.Energy.position_smooth hBr.smooth sc
  have hπ := Canonical.Energy.velocity_smooth hBr.smooth sc
  have hReg := Canonical.Energy.regularPoint_of_stationary hBr.stationary hBr.smooth
  have hreg : RegularState c z p :=
    ⟨regularMetric_of_posDef hReg.metric hReg.positive,hReg.symmetric,hReg.momentum,
      hφ.of_le (by simp), hπ.of_le (by simp)⟩
  have heq := stationary_adm_equations hBr.smooth hBr.stationary
  have hC : ContDiff ℝ ∞ (fun ξ : Space3 => auxShift ξ C) := waitGauge_multiplierOrbit_slice hu ht
  have hD : ContDiff ℝ ∞ (fun ξ : Space3 => auxShift ξ D) := waitGauge_multiplierOrbit_slice hv ht
  have hU := wait_causalDifferenceLegendre_memLp e hd hi hjr hja hjrC hjaC ht
  have hV := wait_causalDifferenceLegendre_memLp e hd hi hkr hka hkrC hkaC ht
  have hG := (gaugeGenerator_sliceNorms (gaugeRateJetBounds_of_translation H hC)).1
  have hR := (gaugeGenerator_sliceNorms (gaugeRateJetBounds_of_translation H hD)).1
  have hφ₃ : ContDiff ℝ 3 z.phi := position_smooth_order hBr.smooth sc 3
  have hGR := fullCanonicalForm_realizedGauge_pair H hreg heq hφ₃ hC hD
  have hGU : fullCanonicalForm R U = 0 := by
    have hh := (wait_restoringGauge_paired_with_causalDifference e hd hi hjr hja hjrC hjaC ht hv).2
    have he : (fun ξ => boundaryLegendreDirection c g φ
        (Null.lie g Y, fun q => fderiv ℝ φ q (Y q)) (t,ξ)) = R :=
      funext fun ξ => wait_correction_boundaryLegendreDirection_eq_generator e hd hi hv (p := (t,ξ)) ht
    change fullCanonicalForm (fun ξ => boundaryLegendreDirection c g φ
      (Null.lie g Y, fun q => fderiv ℝ φ q (Y q)) (t,ξ)) U = 0 at hh
    rwa [he] at hh
  have hGV : fullCanonicalForm G V = 0 := by
    have hh := (wait_restoringGauge_paired_with_causalDifference e hd hi hkr hka hkrC hkaC ht hu).2
    have he : (fun ξ => boundaryLegendreDirection c g φ
        (Null.lie g X, fun q => fderiv ℝ φ q (X q)) (t,ξ)) = G :=
      funext fun ξ => wait_correction_boundaryLegendreDirection_eq_generator e hd hi hu (p := (t,ξ)) ht
    change fullCanonicalForm (fun ξ => boundaryLegendreDirection c g φ
      (Null.lie g X, fun q => fderiv ℝ φ q (X q)) (t,ξ)) V = 0 at hh
    rwa [he] at hh
  have hRG : fullCanonicalForm R G = 0 := by rw [fullCanonicalForm_skew R G,hGR.2,neg_zero]
  have hGVR := (fullCanonicalForm_add_right hG hV hR hRG).trans hGV
  have hAddU : (fun ξ => boundaryLegendreDirection c g φ (Null.movePoints g φ (r - a) X) (t,ξ)) =
      fun ξ => addCanonicalDirection (U ξ) (G ξ) := funext fun ξ =>
    wait_restoredLegendreDirection_eq_add_generator e hd hi hjr hja hu ht ξ
  have hAddV : (fun ξ => boundaryLegendreDirection c g φ (Null.movePoints g φ (s - b) Y) (t,ξ)) =
      fun ξ => addCanonicalDirection (V ξ) (R ξ) := funext fun ξ =>
    wait_restoredLegendreDirection_eq_add_generator e hd hi hkr hka hv ht ξ
  rw [hAddU,hAddV, (fullCanonicalForm_add_compactGauge
    (integrable_canonical_pairing_of_l2 hU (hV.add hR))
      ⟨integrable_canonical_pairing_of_l2 hG (hV.add hR),hGVR⟩).2]
  exact (fullCanonicalForm_add_right hU hV hR hGU).symm

end QG.Scalar.Fields
