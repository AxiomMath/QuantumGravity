import QG.Geometry.Hamiltonian.WeakBounds
import QG.Geometry.Hamiltonian.SquareEstimates
import QG.Geometry.Hamiltonian.BulkTests

/-! Weighted control of the coefficients and pointwise energy control
of each momentum and first derivative. -/

noncomputable section
open Matrix Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

def solvedMetric (c : Constants) (z : Label) := metric c z (einsteinSolve c z)
def solvedMomentum (c : Constants) (z : Label) := piTensor c z (einsteinSolve c z)
def ambientMetric (c : Constants) (Z : FreeData 5) :=
  (readData Z).metric c (readPotential ((einsteinGerm c 5).solve Z))

theorem metric_family (c : Constants) : MetricGerm 5 (ambientMetric c) :=
  (einsteinGerm c 5).bounds.metric c

theorem metric_at_label (c : Constants) (z : Label) :
    ambientMetric c (includeLabel 5 z) = solvedMetric c z := by
  rw [ambientMetric, readData_include]
  rfl

theorem solved_smooth (c : Constants) (z : Label) : MatSmooth 2 (solvedMetric c z) :=
  metric_smooth₂ c z (readPotential_smooth _).1

namespace Weak

variable (c : Constants)

theorem u :
    Weak c 0 (fun z => (einsteinSolve c z).u) (fun _ _ => 0) := by
  have h := (einsteinGerm c 5).bounds.u
  exact coefficient 0 h.adjoin (fun x => congrFun h.at_zero x) c

theorem Y (i : Axis) :
    Weak c 0 (fun z => (einsteinSolve c z).Y i) (fun _ _ => 0) := by
  have h := (einsteinGerm c 5).bounds.Y i
  exact coefficient 0 h.adjoin (fun x => congrFun h.at_zero x) c

theorem metric_entry (i j : Axis) :
    Weak c 0 (fun z x => solvedMetric c z x i j) (fun _ _ => kr i j) := by
  have H := metric_family c
  simpa only [metric_at_label] using coefficient (kr i j) (H.entry i j)
    (fun x => by rw [H.origin]; rfl) c

theorem inverse (i j : Axis) :
    Weak c 0 (fun z x => (solvedMetric c z x)⁻¹ i j) (fun _ _ => kr i j) := by
  have H := metric_family c
  simpa only [metric_at_label] using coefficient (kr i j) (H.inverse i j)
    (fun x => by simp [H.origin, Matrix.one_apply, kr]) c

theorem volume :
    Weak c 0 (fun z x => Real.sqrt (solvedMetric c z x).det) (fun _ _ => 1) := by
  have H := metric_family c
  simpa only [metric_at_label] using coefficient 1 H.density
    (fun x => by simp [H.origin]) c

theorem inv_volume :
    Weak c 0 (fun z x => (Real.sqrt (solvedMetric c z x).det)⁻¹) (fun _ _ => 1) := by
  have H := metric_family c
  simpa only [metric_at_label] using coefficient 1 H.inv_density
    (fun x => by simp [H.origin]) c

theorem density (i j : Axis) :
    Weak c 0 (fun z x => densInv (solvedMetric c z) x i j) (fun _ _ => kr i j) := by
  simpa only [one_mul, densInv, Matrix.smul_apply, smul_eq_mul] using
    (volume c).mul (inverse c i j)

theorem first_order {f : Label → Function3}
    (h : ∀ z x, ‖f z x‖ ≤ 2 * strength c z x) : Weak c 1 f f :=
  bound (K := 2) (by norm_num) (by simpa only [pow_one] using h)

theorem phi (i : Axis) : Weak c 1 (fun z => partialD z.1.2 i) (fun z => partialD z.1.2 i) :=
  first_order c fun z x => square_phi z _ x i

theorem pi : Weak c 1 (fun z => z.2.2) (fun z => z.2.2) :=
  first_order c fun z x => square_pi z _ x

theorem du (i : Axis) :
    Weak c 1 (fun z => partialD (einsteinSolve c z).u i)
      (fun z => partialD (einsteinSolve c z).u i) :=
  first_order c fun z x => square_u z _ x i

theorem dY (i j : Axis) :
    Weak c 1 (fun z => partialD ((einsteinSolve c z).Y i) j)
      (fun z => partialD ((einsteinSolve c z).Y i) j) :=
  first_order c fun z x => square_Y z _ x i j

theorem dh (i a b : Axis) :
    Weak c 1 (fun z => entryD (solvedMetric c z) i a b)
      (fun z => entryD (solvedMetric c z) i a b) := by
  have hq : Weak c 1 (fun z => partialD (z.1.1.val a b) i)
      (fun z => partialD (z.1.1.val a b) i) :=
    first_order c fun z x => square_q z _ x a b i
  have he (z : Label) (x : Space3) :=
    (metric_partial c z (einsteinSolve c z) x
      ((readPotential_smooth _).1.differentiable (by simp) x) a b i).symm
  exact (((du c i).scale (kr a b)).add (hq.scale c.kappa)).congr he he

theorem momentum (i j : Axis) :
    Weak c 1 (fun z x => solvedMomentum c z x i j)
      (fun z x => solvedMomentum c z x i j) := by
  have ht : Weak c 1 (fun z => z.2.1.val i j) (fun z => z.2.1.val i j) :=
    first_order c fun z x => square_p z _ x i j
  exact ((((ht.div_const c.kappa).add (dY c j i)).add (dY c i j)).sub
    ((Weak.sum Finset.univ fun k _ => dY c k k).scale (2/3 * kr i j)))

theorem connection (a i j : Axis) :
    Weak c 1 (fun z x => gamma3 (solvedMetric c z) x a i j)
      (fun z => flatGamma (solvedMetric c z) a i j) := by
  have hf (b : Axis) := (((dh c i b j).add (dh c j b i)).sub (dh c b i j)).div_const 2
  apply (Weak.sum Finset.univ fun b _ => (inverse c a b).mul (hf b)).congr
  · exact fun z x => (gamma_formula _ _ _ _ _).symm
  · intro z x
    simp [kr, flatGamma]

theorem flux (k : Axis) :
    Weak c 1 (fun z => excessFlux (solvedMetric c z) k) (fun _ _ => 0) := by
  have h := (Weak.sum Finset.univ fun i _ => Weak.sum Finset.univ fun j _ =>
      (density c i j).mul (connection c k i j)).sub
    (Weak.sum Finset.univ fun i _ => Weak.sum Finset.univ fun j _ =>
      (density c i k).mul (connection c j i j))
  have he (z : Label) (x : Space3) := flat_connFlux ((solved_smooth c z).of_le (by decide))
    (fun y => Matrix.ext fun i j => metric_symmetric c z _ y j i) k x
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, ?_⟩
  filter_upwards [h, Metric.ball_mem_nhds (0 : FreeData 5) one_pos] with Z hZ hn z hz x
  have hsub : ‖excessFlux (solvedMetric c z) k x‖ ≤ K * ‖Z‖ * strength c z x ^ 1 := by
    rw [excessFlux, ← he]
    exact (hZ z hz x).2.2
  have := strength_nonneg c z x
  rw [Metric.mem_ball, dist_zero_right] at hn
  rw [norm_zero, sub_zero]
  exact ⟨hsub.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hK.le hn.le) (by positivity)), by positivity, hsub⟩

end Weak
end QG.Geometry
