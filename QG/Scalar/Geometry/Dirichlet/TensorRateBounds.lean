import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Geometry.Dirichlet.StationaryGauge

/-! Square-integrability of the local ADM metric rate on the strong chart. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

/-- A compact positive coefficient range and the strong rate bounds put
every entry of the metric velocity in physical (L^2). -/
theorem metric_rate_memLp {c : Constants} {y : Amp} (hy : SmoothEnergy y) (p : Auxiliary 2)
    {K : Set ValueCoordinates} (hK : IsCompact K)
    (hPos : ∀ z ∈ K, 0 < (DensityValues.ofCoords z).metric.det)
    (hrange : ∀ x, (baseDensityValues c y (realizeAux p) x).coords ∈ K)
    (ha : Energy.Stationary c y 0 (realizeAux p)) :
    ∀ i j, MemLp (fun x => (generator c (Energy.data y) (Energy.potentials (realizeAux p))
      (1 + (realizeAux p).2.1) (realizeAux p).2.2 x).metric i j) 2 volume := by
  let a := realizeAux p
  let H := baseDensityValues c y a
  let D := baseDensityRates c y a
  have hr := Energy.regularPoint_of_stationary ha hy
  have Hc : Continuous (fun x => (H x).coords) :=
    (continuous_pi fun i => continuous_pi fun j => (hr.metric i j).continuous).prodMk
      (hr.n.continuous.prodMk (continuous_pi fun j => (hr.v j).continuous))
  have hTop (f : ValueCoordinates → ℝ) (hf : ContinuousOn f K) :
      MemLp (fun x => f (H x).coords) ∞ volume := by
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
    exact memLp_top_of_bound (hf.comp_continuous Hc hrange).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC _ (hrange x))
  have hH (i j : Axis) : MemLp (fun x => (H x).metric i j) ∞ volume :=
    hTop (fun z => z.1 i j) (((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).continuousOn)
  have hV (i : Axis) : MemLp (fun x => (H x).shift i) ∞ volume :=
    hTop (fun z => z.2.2 i) (((continuous_apply i).comp continuous_snd.snd).continuousOn)
  have hN : MemLp (fun x => 1 + (H x).lapseCorrection) ∞ volume :=
    hTop (fun z => 1 + z.2.1) (continuous_const.add continuous_snd.fst).continuousOn
  have hvol : MemLp (fun x => (Real.sqrt ((H x).metric.det))⁻¹) ∞ volume :=
    hTop (fun z => (Real.sqrt ((DensityValues.ofCoords z).metric.det))⁻¹)
      ((Real.continuous_sqrt.comp valueCoord_det_continuous).continuousOn.inv₀
        (fun z hz => (Real.sqrt_pos.mpr (hPos z hz)).ne'))
  have hD (i : RateIndex) : MemLp (fun x => (D x).entry i) 2 volume :=
    (memLp_congr_ae (fieldRate_ae c hy p i)).mp (Lp.memLp _)
  have hP (i j : Axis) : MemLp (fun x => (D x).momentum i j) 2 volume :=
    hD (.inr (.inl (i,j)))
  have hg (k i j : Axis) : MemLp (fun x => (D x).metricGrad k i j) 2 volume :=
    hD (.inl (k,i,j))
  have hs (i j : Axis) : MemLp (fun x => (D x).shiftGrad i j) 2 volume :=
    hD (.inr (.inr (.inr (.inr (.inr (i,j))))))
  have htrace : MemLp (fun x => dot3 (H x).metric (D x).momentum) 2 volume := by
    unfold dot3
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (hH i j).fun_mul (hP i j)
  have htriple (i j : Axis) :
      MemLp (fun x => ((H x).metric * (D x).momentum * (H x).metric) i j) 2 volume := by
    simp only [Matrix.mul_apply]
    refine memLp_finsetSum Finset.univ fun k _ => ?_
    have hM : MemLp (fun x => ∑ l, (H x).metric i l * (D x).momentum l k) 2 volume :=
      memLp_finsetSum Finset.univ fun l _ => (hH i l).fun_mul (hP l k)
    exact hM.fun_mul (hH k j)
  intro i j
  simp only [metric_component, metricRate, normalSpeed, lieMetric]
  change MemLp (fun x => (1 + (H x).lapseCorrection) *
    (2 * c.gamma * (((H x).metric * (D x).momentum * (H x).metric) i j -
      (H x).metric i j * dot3 (H x).metric (D x).momentum / 2) /
      Real.sqrt ((H x).metric.det)) +
    ∑ k, ((H x).shift k * (D x).metricGrad k i j +
      (H x).metric k j * (D x).shiftGrad i k + (H x).metric i k * (D x).shiftGrad j k)) 2 volume
  simp only [div_eq_mul_inv]
  have hcheck := ((htriple i j).sub (((hH i j).fun_mul htrace).mul_const (2 : ℝ)⁻¹)).const_mul (2*c.gamma)
  have hnormal : MemLp (fun x => (1 + (H x).lapseCorrection) *
      (2 * c.gamma * (((H x).metric * (D x).momentum * (H x).metric) i j -
        (H x).metric i j * dot3 (H x).metric (D x).momentum * 2⁻¹)) *
      (Real.sqrt ((H x).metric.det))⁻¹) 2 volume := by
    have hn : MemLp (fun x => (1 + (H x).lapseCorrection) *
        (2 * c.gamma * (((H x).metric * (D x).momentum * (H x).metric) i j -
          (H x).metric i j * dot3 (H x).metric (D x).momentum * 2⁻¹))) 2 volume :=
      hN.fun_mul hcheck
    exact hn.fun_mul hvol
  have hlie (k : Axis) : MemLp (fun x => (H x).shift k * (D x).metricGrad k i j +
      (H x).metric k j * (D x).shiftGrad i k + (H x).metric i k * (D x).shiftGrad j k) 2 volume := by
    have hf : MemLp (fun x => (H x).shift k * (D x).metricGrad k i j) 2 volume :=
      (hV k).fun_mul (hg k i j)
    have hg' : MemLp (fun x => (H x).metric k j * (D x).shiftGrad i k) 2 volume :=
      (hH k j).fun_mul (hs i k)
    have hh : MemLp (fun x => (H x).metric i k * (D x).shiftGrad j k) 2 volume :=
      (hH i k).fun_mul (hs j k)
    exact (hf.add hg').add hh
  refine (memLp_congr_ae ?_).mp (hnormal.add (memLp_finsetSum Finset.univ fun k _ => hlie k))
  exact Eventually.of_forall fun _ => by simp only [Pi.add_apply, mul_assoc]

end QG.Scalar.Geometry.Dirichlet
