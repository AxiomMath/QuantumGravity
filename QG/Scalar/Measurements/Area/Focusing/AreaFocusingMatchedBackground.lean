import QG.Scalar.Measurements.Area.Focusing.AreaFocusingMatchedSkyChart
import QG.Scalar.Geometry.Spacetime.ADMAlgebra

/-! Apply the original-sky focusing chart to the canonical signed development. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry (xNorm_smul x_smul)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private vacuum_metric_of_ae from QG.Scalar.Measurements.Area.VacuumArea

set_option maxHeartbeats 700000 in
/-- The canonical evolution supplies the vacuum, field equation, nonsingularity,
and scalar differentiability for the original matched cone. The remaining
regularity is joint C⁶ in amplitude and spacetime for its actual metric. -/
theorem weakBundle_physicalFocusing_of_signedMetric {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hy : SmoothEnergy (toEnergy c f)) {B b : ℝ} (hB : 0 < B) (hBb : B < b)
    {V : Set (ℝ × Four)} (hV : IsOpen V)
    (hTube : ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Icc 0 b,
      (0,((2*I.center,0) : Four) + t • ((-1,n) : Four)) ∈ V) :
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • toEnergy c f))
    let φ := fun a : ℝ => scalarPath (e.flow (a • toEnergy c f))
    (∀ i j, ContDiffOn ℝ 6 (fun p : ℝ × Four => g p.1 p.2 i j) V) →
    Nonempty (MatchedSkyFocusingChart c g φ U B) := by
  intro g φ hg
  let y := toEnergy c f
  let tip : Four := (2*I.center,0)
  have hb : 0 < b := hB.trans hBb
  let M := |tip.1| + b + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := min e.small (e.time / (2*M))
  have hd : 0 < δ := lt_min e.positive.2.1 (div_pos e.positive.2.2.1 (by positivity))
  have hδ : δ ∈ Ioc 0 e.small := ⟨hd,min_le_left _ _⟩
  have hLong : M < e.time / δ := by
    have hBound : δ * (2*M) ≤ e.time :=
      (le_div_iff₀ (by positivity : 0 < 2*M)).mp (min_le_right _ _)
    exact (lt_div_iff₀ hd).mpr (by nlinarith [mul_pos hd hM])
  let V' := V ∩ {p : ℝ × Four | |p.1| * xNorm 6 y < δ} ∩
    {p : ℝ × Four | |p.2.1| < e.time/δ}
  have hV' : IsOpen V' := (hV.inter
    (isOpen_lt (continuous_fst.abs.mul continuous_const) continuous_const)).inter
      (isOpen_lt continuous_snd.fst.abs continuous_const)
  have hTube' (n : Space3) (hn : n ∈ sphere (0 : Space3) 1) (t : ℝ) (ht : t ∈ Icc 0 b) :
      (0,tip + t • ((-1,n) : Four)) ∈ V' := by
    refine ⟨⟨hTube n hn t ht, ?_⟩, ?_⟩
    · change |(0 : ℝ)| * xNorm 6 y < δ
      simpa only [abs_zero,zero_mul] using hd
    · change |tip.1 + t * (-1)| < e.time / δ
      calc
        |tip.1 + t * (-1)| ≤ |tip.1| + |t * (-1)| := abs_add_le _ _
        _ ≤ |tip.1| + b := by simpa only [abs_mul, abs_neg, abs_one, mul_one, abs_of_nonneg ht.1]
            using add_le_add_right ht.2 |tip.1|
        _ < M := lt_add_of_pos_right _ zero_lt_one
        _ < e.time / δ := hLong
  have hGeo : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n ∈ sphere (0 : Space3) 1,
      geodesic (g a) (U a n) (Icc 0 b) := by
    filter_upwards [(hBundle.2.2 b hb).1] with a ha
    obtain ⟨E,hGram,hTime,hReg,hRays⟩ := ha.2
    exact fun n hn => (hRays n (mem_sphere_zero_iff_norm.mp hn)).2.2.1
  have hVac : g 0 = fun _ => assemble 1 1 0 :=
    vacuum_metric_of_ae e (by rw [zero_smul])
  have hFields (p : ℝ × Four) (hp : p ∈ V') :
      (g p.1 p.2).IsSymm ∧ (g p.1 p.2).det ≠ 0 ∧
      fieldEq c (g p.1) (φ p.1) p.2 = 0 ∧ DifferentiableAt ℝ (φ p.1) p.2 := by
    have hScaled : SmoothEnergy (p.1 • y) := fun m => x_smul p.1 (hy m)
    have hSmall : xNorm 6 (p.1 • y) ≤ δ := by
      rw [xNorm_smul p.1 (hy 6)]
      exact hp.1.2.le
    have ht : p.2.1 ∈ Ioo (-(e.time / δ)) (e.time / δ) :=
      abs_lt.mp (show |p.2.1| < e.time / δ from hp.2)
    have htClosed : p.2.1 ∈ Icc (-(e.time / δ)) (e.time / δ) := Ioo_subset_Icc_self ht
    obtain ⟨hSol,_,hEq⟩ := e.evolution (p.1 • y) δ hScaled hSmall hδ
    obtain ⟨hBall,hSmooth,_⟩ := hSol.2 p.2.1 htClosed
    have hMargins := ((e.constrained _ hBall hSmooth).1.margins p.2.2)
    have hSym : (g p.1 p.2).IsSymm := QG.Scalar.Geometry.ADM.assemble_symm _ _ _
      (Matrix.isHermitian_iff_isSymm.mp hMargins.1.1)
    obtain ⟨D,hD,hDates,hS⟩ := (e.regularSlices (p.1 • y) δ hScaled hSmall hδ).smooth
    have hD' := (hS.scalar.contDiffAt ((hD.prod isOpen_univ).mem_nhds
      ⟨hDates htClosed,mem_univ _⟩)).differentiableAt (by simp)
    refine ⟨hSym, ?_, (hEq p.2.1 (abs_le.mpr htClosed)).2.2.2 p.2.2, hD'⟩
    simpa only [g,metricPath, Pi.zero_apply, add_zero] using hMargins.2.2.2.ne
  exact matchedSky_physicalFocusing_of_signedFields hBundle.2.1 hBundle.1 hB hBb hGeo hV'
    (fun i j => (hg i j).mono fun _ hp => hp.1.1) (fun p hp => (hFields p hp).1)
    (fun p hp => (hFields p hp).2.1) (fun p hp => (hFields p hp).2.2) hVac hTube'

end QG.Scalar.Laboratory
