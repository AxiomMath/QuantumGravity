import QG.Geometry.Hamiltonian.VolumeSeries
import QG.Geometry.Hamiltonian.ShiftVertex
import QG.Geometry.Hamiltonian.PureRicci
import QG.Geometry.Hamiltonian.PotentialCoeff

/-! Connection coefficients and their spatial derivatives on the pure TT ray. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Geometry
open ScalarModel

theorem pureMetric_germ (q : TT) : MetricGerm 5 (pureMetric q) := by
  simpa only [mul_one] using pure_metric_germ_scale 1 q

private theorem rayCoeff_id_mul {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    rayCoeff n (fun t => t * f t) = if n = 0 then 0 else rayCoeff (n - 1) f := by
  rw [rayCoeff_mul n (f := fun t : ℝ => t) analyticAt_id hf]
  simp only [rayCoeff_id]
  cases n with
  | zero => simp
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp
    · intro i _ hi
      simp [hi]

def gammaTerm (q : TT) (n : ℕ) (a i j : Axis) (x : Space3) : ℝ :=
  if n = 0 then 0 else
    ∑ b, ((-tensorAt q x)^(n - 1)) a b * flatGamma (tensorAt q) b i j x

theorem gamma_series (q : TT) (n : ℕ) (a i j : Axis) (x : Space3) :
    rayCoeff n (fun t => gamma3 (pureMetric q t) x a i j) = gammaTerm q n a i j x := by
  let B (t : ℝ) := (pureMetric q t x)⁻¹
  let G (b : Axis) := flatGamma (tensorAt q) b i j x
  let f (t : ℝ) := ∑ b, G b * B t a b
  have hB (b : Axis) : AnalyticAt ℝ (fun t => B t a b) 0 :=
    ((pureMetric_germ q).inverse a b).decay.eval x
  have hf : AnalyticAt ℝ f 0 :=
    Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.mul (hB b)
  have hgamma : (fun t => gamma3 (pureMetric q t) x a i j) = (fun t => t * f t) := by
    funext t
    simp only [gamma_formula, flatGamma_pureMetric, f, G, B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hb (k : ℕ) (b : Axis) : rayCoeff k (fun t => B t a b) = ((-tensorAt q x)^k) a b :=
    congrArg (fun A : Mat3 => A a b) (inverse_series (tensorAt q x) k)
  have hc (k : ℕ) : rayCoeff k f = ∑ b, ((-tensorAt q x)^k) a b * G b := by
    rw [rayCoeff_sum (F := fun b t => G b * B t a b) k Finset.univ
      (fun b _ => analyticAt_const.mul (hB b))]
    simp only [rayCoeff_scale, hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hgamma, rayCoeff_id_mul hf, hc, gammaTerm]

private theorem SobGerm.ray_diff {s d : ℕ} {q : Bool} {f : ℝ → Function3}
    (h : SobGerm (s+1) d q f) (n : ℕ) (k : Axis) :
    rayField n (Geometry.diff k f) = partialD (rayField n f) k := by
  obtain ⟨F, _, hF, hrepr, _⟩ := h
  have hv : rayField n f = ⇑(sobValue (s+1) d (banachCoeff n F)) := by
    funext x
    exact (eval_banachCoeff (sobEval (s+1) d x) hF n
      (hrepr.mono fun _ ht => (congrFun ht x).symm)).symm
  rw [hv, sobValue_deriv]
  funext x
  let D := sobEval s (d+1) x ∘L sobDeriv (s+1) d k
  have hDf : D ∘ F =ᶠ[𝓝 0] fun t => Geometry.diff k f t x := by
    filter_upwards [hrepr] with t ht
    change sobValue s (d+1) (sobDeriv (s+1) d k (F t)) x = partialD (f t) k x
    rw [ht, sobValue_deriv]
  exact (eval_banachCoeff D hF n hDf).symm

theorem gamma_deriv_series (q : TT) (n : ℕ) (a i j k : Axis) (x : Space3) :
    rayCoeff n (fun t => partialD (fun y => gamma3 (pureMetric q t) y a i j) k x) =
      partialD (gammaTerm q n a i j) k x := by
  have he : rayField n (fun t y => gamma3 (pureMetric q t) y a i j) = gammaTerm q n a i j :=
    funext (gamma_series q n a i j)
  have hd := ((pureMetric_germ q).connection a i j).ray_diff n k
  rw [he] at hd
  exact congrFun hd x

end QG.Geometry
