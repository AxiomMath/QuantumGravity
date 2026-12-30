import QG.Scalar.Fields.Peierls.WaitGaugeGeneratorJets
import QG.Scalar.Fields.Peierls.WaitGaugeRestoredAddition
import QG.Geometry.Constraints.WeakCoordinates

/-! Spatial regularity of the actual corrected causal direction. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open private spatial_compact from QG.Geometry.Constraints.WeakCoordinates
set_option maxHeartbeats 1500000

private theorem smoothCompact_spatialJets {f : Function3} {n : ℕ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : SpatialLpJets 2 n f :=
  ⟨fun m => hf.of_le (by simp), fun l _ =>
    (QG.Geometry.spatial_smooth (fun m => hf.of_le (by simp)) l 0).continuous
      |>.memLp_of_hasCompactSupport (spatial_compact hc l)⟩

/-- The actual gauge-corrected causal Legendre direction has spatial
Lebesgue (L^2) jets through orders three, two, two, and one in its
four slots. The stationary jet bounds are needed at this same date. -/
theorem wait_causalDifferenceRestored_spatialJets {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hrCarry : WaitSpatialCarrier d i ret) (haCarry : WaitSpatialCarrier d i adv)
    {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {t : ℝ} (ht : t ∈ interior d i) :
    let y := Canonical.segment e d i t
    let a := e.lift y
    let z := Canonical.Energy.data y
    let p := Canonical.Energy.potentials a
    let W := Null.movePoints (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
    let Z (r : Space3) := boundaryLegendreDirection c (Canonical.waitMetric e d i)
      (Canonical.waitScalar e d i) W (t,r)
    HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) (1 + a.2.1) a.2.2 z.pi
      (partialD z.phi) →
    (∀ j k, SpatialLpJets 2 3 (fun r => (Z r).metric j k)) ∧
    (∀ j k, SpatialLpJets 2 2 (fun r => (Z r).momentum j k)) ∧
    SpatialLpJets 2 2 (fun r => (Z r).phi) ∧ SpatialLpJets 2 1 (fun r => (Z r).pi) := by
  intro y a z p W Z hBounds
  let U (r : Space3) := boundaryLegendreDirection c (Canonical.waitMetric e d i)
    (Canonical.waitScalar e d i) (ret - adv) (t,r)
  let b : Auxiliary 2 := (0,u t)
  let G := generator c z p (realizeAux b).2.1 (realizeAux b).2.2
  have hOrbit : ContDiff ℝ ∞ (fun r : Space3 => auxShift r b) :=
    waitGauge_multiplierOrbit_slice hu ht
  obtain ⟨hGm,hGp,hGφ,hGπ,_⟩ := gaugeGenerator_spatialJets (c := c)
    (gaugeRateJetBounds_of_translation hBounds hOrbit)
  obtain ⟨hUm,hUp,hUφ,hUπ,K,hK,h₀⟩ :=
    wait_causalDifferenceLegendre_compact e hd hi hr ha hrCarry haCarry ht
  have hOff (r : Space3) (hrK : r ∉ K) : U r = ⟨0,0,0,0⟩ := h₀ r hrK
  have hMem {f : Space3 → ℝ} {n : ℕ} (hf : ContDiff ℝ ∞ f) (h : ∀ r ∉ K, f r = 0) :
      SpatialLpJets 2 n f := smoothCompact_spatialJets hf (HasCompactSupport.intro hK h)
  have hUmJ (j k : Axis) : SpatialLpJets 2 3 (fun r => (U r).metric j k) :=
    hMem (hUm j k) (fun r hrK => congrArg (fun q : Direction => q.metric j k) (hOff r hrK))
  have hUpJ (j k : Axis) : SpatialLpJets 2 2 (fun r => (U r).momentum j k) :=
    hMem (hUp j k) (fun r hrK => congrArg (fun q : Direction => q.momentum j k) (hOff r hrK))
  have hUφJ : SpatialLpJets 2 2 (fun r => (U r).phi) :=
    hMem hUφ (fun r hrK => congrArg Direction.phi (hOff r hrK))
  have hUπJ : SpatialLpJets 2 1 (fun r => (U r).pi) :=
    hMem hUπ (fun r hrK => congrArg Direction.pi (hOff r hrK))
  have hSplit (r : Space3) : Z r = addCanonicalDirection (U r) (G r) :=
    wait_restoredLegendreDirection_eq_add_generator e hd hi hr ha hu ht r
  refine ⟨fun j k => ?_,fun j k => ?_,?_,?_⟩
  · have he : (fun r => (Z r).metric j k) = fun r => (U r).metric j k + (G r).metric j k :=
      funext fun r => congrArg (fun q : Direction => q.metric j k) (hSplit r)
    exact he.symm ▸ (hUmJ j k).add (hGm j k)
  · have he : (fun r => (Z r).momentum j k) = fun r => (U r).momentum j k + (G r).momentum j k :=
      funext fun r => congrArg (fun q : Direction => q.momentum j k) (hSplit r)
    exact he.symm ▸ (hUpJ j k).add (hGp j k)
  · have he : (fun r => (Z r).phi) = fun r => (U r).phi + (G r).phi :=
      funext fun r => congrArg Direction.phi (hSplit r)
    exact he.symm ▸ hUφJ.add hGφ
  · have he : (fun r => (Z r).pi) = fun r => (U r).pi + (G r).pi :=
      funext fun r => congrArg Direction.pi (hSplit r)
    exact he.symm ▸ hUπJ.add hGπ

end QG.Scalar.Fields
