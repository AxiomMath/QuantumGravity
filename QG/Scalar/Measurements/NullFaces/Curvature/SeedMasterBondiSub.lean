import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiAdd

/-! Differences of regular Bondi moves and their displacements. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null (Bondi Diamond tangentMix tangentBlock)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {D : Diamond e b z} {a : QuotientPoint} {v w : Source}

private theorem bondi_sub {m k : Metric4} (hm : Bondi D m) (hk : Bondi D k) :
    Bondi D (m-k) := by
  intro p hp n hn
  have he (x y : Four) (q : Four) :
      metricPair ((m-k) q) x y = metricPair (m q) x y - metricPair (k q) x y := by
    simp only [metricPair,Pi.sub_apply,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have hB : tangentBlock D (m-k) p n = tangentBlock D m p n - tangentBlock D k p n := by
    ext i j
    exact he _ _ _
  obtain ⟨hr,hi,ht⟩ := hm p hp n hn
  obtain ⟨hr',hi',ht'⟩ := hk p hp n hn
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [he,hr,hr',sub_zero]
  · unfold Canonical.Null.tangentMix at hi hi' ⊢
    rw [he,hi i,hi' i,sub_zero]
  · rw [hB,Matrix.trace_sub,ht,ht',sub_zero]

private theorem lie_sub (g : Metric4) {X Y : Four → Four} {q : Four}
    (hx : DifferentiableAt ℝ X q) (hy : DifferentiableAt ℝ Y q) :
    lie g (X-Y) q = lie g X q - lie g Y q := by
  have hC (i : Index) : (fun p => at4 ((X-Y) p) i) =
      (fun p => at4 (X p) i) - fun p => at4 (Y p) i := by
    funext p
    simp only [Pi.sub_apply,← coordinate_apply,map_sub]
  have hd (i j : Index) : d4 (fun p => at4 ((X-Y) p) i) j q =
      d4 (fun p => at4 (X p) i) j q - d4 (fun p => at4 (Y p) i) j q := by
    have hx' : DifferentiableAt ℝ (fun p => at4 (X p) i) q := by
      simp only [← coordinate_apply]
      exact (coordinate i).differentiableAt.comp q hx
    have hy' : DifferentiableAt ℝ (fun p => at4 (Y p) i) q := by
      simp only [← coordinate_apply]
      exact (coordinate i).differentiableAt.comp q hy
    rw [hC,d4,fderiv_sub hx' hy']
    rfl
  ext i j
  simp only [lie,Matrix.of_apply,Matrix.sub_apply,hd,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show at4 ((X-Y) q) k = at4 (X q) k - at4 (Y q) k from congrFun (hC k) q]
  ring

private theorem regularSphere_move
    {J R A : Source}
    (hR : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J R true)
    (hA : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J A false)
    (V : SeedMasterMove P hχ hz (A-R)) (ha : a ∈ (P.realize hχ hz).patch) :
    let d := P.realize hχ hz
    seedMasterRegularSphere d (movePoints d.g d.field (A-R) V.ξ) a := by
  intro d n
  have h := P.seedSphere_signed_regular hχ hz hR hA V.gauge _ ha _
    (mem_sphere_zero_iff_norm.mp n.property) 3
  exact ⟨h.1,h.2.1⟩

private theorem seedMasterRegularSphere.sub (hv : seedMasterRegularSphere D v a)
    (hw : seedMasterRegularSphere D w a) : seedMasterRegularSphere D (v-w) a :=
  fun n => ⟨(hv n).1.sub (hw n).1,(hv n).2.sub (hw n).2⟩

private theorem seedMasterBondiWave_sub (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool) (H : Harmonics) (j : ModeIndex) :
    let d := P.realize hχ hz
    a ∈ d.patch → seedMasterRegularSphere d v a → seedMasterRegularSphere d w a →
    seedMasterBondiWave P hχ hz positive H (v-w) j =ᶠ[𝓝 a]
      seedMasterBondiWave P hχ hz positive H v j - seedMasterBondiWave P hχ hz positive H w j := by
  intro d ha hv hw
  filter_upwards [d.chart.1.mem_nhds ha,(hv.sub hw).eventually ha,hw.eventually ha]
    with p hp h h'
  rw [Pi.sub_apply,eq_sub_iff_add_eq,← seedMasterBondiWave_add P hχ hz positive H j hp h h',
    sub_add_cancel]

/-- Two regular moves which before displacement differ locally by a given
variation leave a local Lie field after subtracting it. -/
private theorem move_difference_germ (D : Diamond e b z) {h : Source} {X Y : Four → Four}
    {p : Four} (hx : ContDiffAt ℝ 2 X p) (hy : ContDiffAt ℝ 2 Y p)
    (hm : v.1 =ᶠ[𝓝 p] (h+w).1) (hf : v.2 =ᶠ[𝓝 p] (h+w).2) :
    let m := movePoints D.g D.field v X - h - movePoints D.g D.field w Y
    ∀ᶠ q in 𝓝 p, m.1 q = lie D.g (X-Y) q ∧ m.2 q = fderiv ℝ D.field q ((X-Y) q) := by
  intro m
  filter_upwards [hx.eventually (by decide),hy.eventually (by decide),hm,hf] with q hx' hy' hm' hf'
  rw [lie_sub D.g (hx'.differentiableAt two_ne_zero) (hy'.differentiableAt two_ne_zero)]
  simp only [m,movePoints,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,Pi.add_apply,hm',hf',
    Prod.fst_add,Prod.snd_add,map_sub]
  constructor <;> abel

end QG.Scalar.Measurements.Stations
