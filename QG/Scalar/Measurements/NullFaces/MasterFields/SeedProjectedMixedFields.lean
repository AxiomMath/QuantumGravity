import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockSphere
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciPhysicalMixed

/-! Radial jets of the physical shift and screen block in the mixed row. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatRicci_cutDerivative_hasDerivAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

def seedSphereBlockJet (D : Diamond e b z) (v : Metric4) (p : QuotientPoint × Space3) : Mat3 :=
  Matrix.of fun i j => flatRicciCutDerivative (fun w => seedSphereBlock D v w i j) p

def seedSphereMixedFluxAt (D : Diamond e b z) (v : Metric4)
    (a : QuotientPoint) (i : Axis) (n : Space3) : ℝ :=
  let r := a.2
  let m := seedSphereShift D v i
  let m₁ := flatRicciCutDerivative m
  let k := D.k a
  let k₁ := deriv (fun s => D.k (a.1,s)) r
  (flatRicciCutDerivative m₁ (a,n) - 2*m (a,n)/r^2)/k -
    k₁*(m₁ (a,n)-2*m (a,n)/r)/k^2

def seedSphereMixedFlux (D : Diamond e b z) (v : Metric4) (r : ℝ) (i : Axis) (n : Space3) : ℝ :=
  seedSphereMixedFluxAt D v (0,r) i n

theorem seedSphere_blockJet_screen (D : Diamond e b z) (v : Metric4) (hBondi : Bondi D v)
    (hv : ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      ContDiffAt ℝ 2 v (radialMap D.q a n) ∧ (v (radialMap D.q a n)).IsSymm)
    {a : QuotientPoint} (ha : a ∈ D.patch) {n : Space3} (hn : ‖n‖ = 1) :
    (seedSphereBlockJet D v (a,n))ᵀ = seedSphereBlockJet D v (a,n) ∧
      TTproject n (seedSphereBlockJet D v (a,n)) = seedSphereBlockJet D v (a,n) := by
  have hAlong : ∀ᶠ s in 𝓝 a.2, (a.1,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds ha)
  have hScreen (s : ℝ) (hs : (a.1,s) ∈ D.patch) :=
    seedSphere_block_screen D v hs hn (hv (a.1,s) hs n hn).2 hBondi
  have hB (i j : Axis) := (seedSphere_block_contDiffAt D v (p := (a,n)) ha (hv a ha n hn).1 i j).differentiableAt two_ne_zero
  exact ⟨flatRicci_cutBlockDerivative_symmetric hB (hAlong.mono fun s hs => (hScreen s hs).1),
    flatRicci_cutBlockDerivative_tt hB (hAlong.mono fun s hs => (hScreen s hs).2)⟩

theorem seedSphere_shiftJet₂_normal (D : Diamond e b z) (v : Metric4)
    (a : QuotientPoint) {n : Space3} (hn : ‖n‖ = 1)
    (hm : ∀ᶠ s in 𝓝 a.2, ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) ((a.1,s),n)) :
    (∑ i : Axis, n i * flatRicciCutDerivative (flatRicciCutDerivative (seedSphereShift D v i)) (a,n)) = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (flatRicci_cutDerivative_hasDerivAt ((((hm.self_of_nhds i).fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).differentiableAt_one)).const_mul (n i)
  apply h.unique
  apply (hasDerivAt_const a.2 (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [hm] with s hs
  exact seedSphere_shiftJet_normal D v (a.1,s) hn (fun i => (hs i).differentiableAt two_ne_zero)

end QG.Scalar.Laboratory
