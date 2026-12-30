import QG.Boson.LabelBounds
import QG.Approximation.Symbols.Control
import QG.Approximation.Symbols.Fourier

/-! Weighted Fourier tests on the original labels. The same scalar weight controls both slots of the cut amplitude, including its singularity at zero. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

open QG.Boson (labelWeight)

variable {p q : ℕ}

def gain (p : ℕ) (k : Space3) := 1 + labelWeight p k * radialBound k

theorem radial_pos (k : Space3) : 0 ≤ radialBound k :=
  (abs_nonneg _).trans (positionWeight_le_radialBound k)

theorem labelWeight_pos (p : ℕ) (k : Space3) : 0 ≤ labelWeight p k := by
  unfold labelWeight
  positivity

theorem gain_ge (p : ℕ) (k : Space3) : 1 ≤ gain p k :=
  le_add_of_nonneg_right (mul_nonneg (labelWeight_pos _ _) (radial_pos _))

theorem gain_mono (hp : p ≤ q) (k : Space3) : gain p k ≤ gain q k := by
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (radial_pos _)
  unfold labelWeight
  gcongr
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem radial_measurable : Measurable radialBound :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_momentumWeight (by fun_prop)

def readSpectrum (p : ℕ) : SpectrumTest →L[ℝ] MomentumLp :=
  SchwartzMap.toLpCLM ℝ ℂ 2 volume + weightedSchwartz p radial_measurable
    (fun k => (abs_of_nonneg (radial_pos k)).le)

theorem readSpectrum_ae (p : ℕ) (u : SpectrumTest) :
    (readSpectrum p u : Space3 → ℂ) =ᵐ[volume] fun k => (gain p k : ℂ) * u k := by
  let v := weightedSchwartz p radial_measurable (fun k => (abs_of_nonneg (radial_pos k)).le)
  filter_upwards [u.coeFn_toLp 2 volume,weightedSchwartz_coe p radial_measurable
    (fun k => (abs_of_nonneg (radial_pos k)).le) u,
    Lp.coeFn_add (u.toLp 2 volume) (v u)] with k hu hv h
  change (u.toLp 2 volume + v u : MomentumLp) k = _
  rw [h,Pi.add_apply,hu,show v u k = _ from hv,gain,Complex.ofReal_add,
    Complex.ofReal_one,add_mul,one_mul]

abbrev FrequencyRow := Component → MomentumLp

def row (p : ℕ) : Slice →L[ℝ] FrequencyRow :=
  ContinuousLinearMap.pi fun i => (readSpectrum p).comp (spectrum i)

theorem row_ae (p : ℕ) (x : Slice) (i : Component) :
    (row p x i : Space3 → ℂ) =ᵐ[volume] fun k => (gain p k : ℂ) * spectrum i x k :=
  readSpectrum_ae p (spectrum i x)

theorem row_mono (hp : p ≤ q) (x : Slice) : ‖row p x‖ ≤ ‖row q x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  refine le_trans ?_ (norm_le_pi_norm (row q x) i)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [row_ae p x i,row_ae q x i] with k ha hb
  rw [ha,hb,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (gain_ge ..)),
    Real.norm_of_nonneg (zero_le_one.trans (gain_ge ..))]
  exact mul_le_mul_of_nonneg_right (gain_mono hp k) (norm_nonneg _)

def gauge (p : ℕ) : Label →L[ℝ] FrequencyRow × FrequencyRow := (row p).prodMap (row p)

theorem gauge_mono (hp : p ≤ q) (z : Label) : ‖gauge p z‖ ≤ ‖gauge q z‖ :=
  max_le_max (row_mono hp z.1) (row_mono hp z.2)

theorem gauge_dist (hp : p ≤ q) (z w : Label) :
    dist (gauge p z) (gauge p w) ≤ dist (gauge q z) (gauge q w) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact gauge_mono hp _

end QG.Approximation
