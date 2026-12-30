import QG.Scalar.Geometry.MassVariation.MassRayConformalPolynomial
import QG.Scalar.Geometry.Radial.Mesh.RadialMomentum

/-! The local scalar constraint limit under spatial translations. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1000000

private theorem longitudinalDerivative (Y : Vector3) (hY : ∀ j, ContDiff ℝ 2 (Y j))
    (i j k : Axis) (x : Space3) :
    partialD (fun z => radialLongitudinal Y z i j) k x =
      partialD (partialD (Y i) j) k x + partialD (partialD (Y j) i) k x -
        2 / 3 * kr i j * ∑ l, partialD (partialD (Y l) l) k x := by
  let D (i j : Axis) := partialD (Y i) j
  have hD (i j : Axis) : Differentiable ℝ (D i j) :=
    (partialD_smooth (m := 1) (hY i) j).differentiable one_ne_zero
  have hs : Differentiable ℝ (∑ l, D l l) := (ContDiff.sum fun l (_ : l ∈ Finset.univ) =>
    partialD_smooth (m := 1) (hY l) l).differentiable one_ne_zero
  change partialD ((D i j + D j i) - (2/3 * kr i j) • ∑ l, D l l) k x = _
  have hsum : partialD (∑ l, D l l) k x = ∑ l, partialD (D l l) k x :=
    partialD_sum Finset.univ (fun l _ => hD l l x) k
  have he : partialD (D i j + D j i) k x = partialD (D i j) k x + partialD (D j i) k x := by
    rw [partialD, fderiv_add (hD i j x) (hD j i x), _root_.add_apply]
    rfl
  rw [partialD, fderiv_sub ((hD i j).add (hD j i) x) (hs.const_smul _ x),
    _root_.sub_apply]
  change partialD (D i j + D j i) k x - partialD ((2/3 * kr i j) • ∑ l, D l l) k x = _
  rw [he, show ((2/3 * kr i j) • ∑ l, D l l : Function3) =
    (fun z => (2/3 * kr i j) * (∑ l, D l l) z) from rfl, partialD_scale]
  change partialD (D i j) k x + partialD (D j i) k x - (2 / 3 * kr i j) *
    partialD (∑ l, D l l) k x = _
  rw [hsum]

/-- Along scalar stationary profiles, the physical momentum equation
and the polynomial lapse equation pass to a vacuum limit using only
pointwise convergence of the spatial jets through order two. -/
theorem conformal_vacuum_constraints_of_jet_limit
    {N : Type*} {F : Filter N} [NeBot F]
    (h : N → Function3) (Y : N → Vector3) (H : Function3) (Z : Vector3)
    (π : N → Function3) (φ : N → Vector3)
    (hh : ∀ n, ContDiff ℝ 2 (h n)) (hH : ContDiff ℝ 2 H)
    (hY : ∀ n i, ContDiff ℝ 2 (Y n i)) (hZ : ∀ i, ContDiff ℝ 2 (Z i))
    (hLim : ∀ l : List Axis, l.length ≤ 2 → ∀ x, Tendsto
      (fun n => spatialDerivative (h n) l x) F (𝓝 (spatialDerivative H l x)))
    (hYLim : ∀ i (l : List Axis), l.length ≤ 2 → ∀ x, Tendsto
      (fun n => spatialDerivative (Y n i) l x) F (𝓝 (spatialDerivative (Z i) l x)))
    (hπ : ∀ x, Tendsto (fun n => π n x) F (𝓝 0))
    (hφ : ∀ i x, Tendsto (fun n => φ n i x) F (𝓝 0))
    (hMomentum : ∀ n (i : Axis) x, (∑ j, partialD
      (fun z => (h n z • radialLongitudinal (Y n) z) i j) j x) = π n x * φ n i x / 2)
    (hLapse : ∀ n x, let A := h n x • radialLongitudinal (Y n) x
      3 * (∑ i, (partialD (h n) i x)^2) - 4 * h n x * grad2 (h n) x =
        16 * (Real.pi * (∑ i, (φ n i x)^2) * (h n x)^2 +
          Real.pi * (π n x)^2 + 32 * Real.pi^2 * dot3 A A)) :
    (∀ i x, (∑ j, partialD (fun z => (H z • radialLongitudinal Z z) i j) j x) = 0) ∧
    (∀ x : Space3, let A := H x • radialLongitudinal Z x
      3 * (∑ i, (partialD H i x)^2) - 4 * H x * grad2 H x = 512 * Real.pi^2 * dot3 A A) := by
  have h₀ (x : Space3) : Tendsto (fun n => h n x) F (𝓝 (H x)) := hLim [] (by simp) x
  have h₁ (i : Axis) (x : Space3) : Tendsto (fun n => partialD (h n) i x) F
      (𝓝 (partialD H i x)) := hLim [i] (by simp) x
  have hd (i j : Axis) (x : Space3) : Tendsto (fun n => partialD (Y n i) j x) F
      (𝓝 (partialD (Z i) j x)) := hYLim i [j] (by simp) x
  have hdd (i j k : Axis) (x : Space3) : Tendsto (fun n => partialD (partialD (Y n i) j) k x) F
      (𝓝 (partialD (partialD (Z i) j) k x)) := hYLim i [k,j] (by simp) x
  have hL (i j : Axis) (x : Space3) : Tendsto (fun n => radialLongitudinal (Y n) x i j) F
      (𝓝 (radialLongitudinal Z x i j)) := by
    simp only [radialLongitudinal, Matrix.of_apply]
    exact ((hd i j x).add (hd j i x)).sub
      (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun k _ => hd k k x))
  have hLD (i j k : Axis) (x : Space3) : Tendsto
      (fun n => partialD (fun z => radialLongitudinal (Y n) z i j) k x) F
      (𝓝 (partialD (fun z => radialLongitudinal Z z i j) k x)) := by
    simp only [longitudinalDerivative _ (hY _) i j k x, longitudinalDerivative Z hZ i j k x]
    exact ((hdd i j k x).add (hdd j i k x)).sub
      (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun l _ => hdd l l k x))
  have hProd {f : Function3} {V : Vector3} (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
      (i j : Axis) (x : Space3) : partialD (fun z => (f z • radialLongitudinal V z) i j) j x =
      f x * partialD (fun z => radialLongitudinal V z i j) j x +
        partialD f j x * radialLongitudinal V x i j := by
    have hR : ContDiff ℝ 1 (fun z => radialLongitudinal V z i j) :=
      ((partialD_smooth (hV i) j).add (partialD_smooth (hV j) i)).sub
        (contDiff_const.mul (ContDiff.sum fun l _ => partialD_smooth (hV l) l))
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [partialD_mul (hf.differentiable (by decide) x) (hR.differentiable one_ne_zero x) j,
      mul_comm (radialLongitudinal V x i j)]
  have hP (i j : Axis) (x : Space3) : Tendsto
      (fun n => partialD (fun z => (h n z • radialLongitudinal (Y n) z) i j) j x) F
      (𝓝 (partialD (fun z => (H z • radialLongitudinal Z z) i j) j x)) := by
    simp only [hProd (hh _) (hY _) i j x, hProd hH hZ i j x]
    exact ((h₀ x).mul (hLD i j j x)).add ((h₁ j x).mul (hL i j x))
  constructor
  · intro i x
    refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ => hP i j x) ?_
    simp_rw [hMomentum]
    simpa only [zero_mul, zero_div] using ((hπ x).mul (hφ i x)).div_const 2
  · intro x
    dsimp only
    have hΔ : Tendsto (fun n => grad2 (h n) x) F (𝓝 (grad2 H x)) :=
      tendsto_finsetSum Finset.univ fun j _ => hLim [j,j] (by simp) x
    have hLeft := ((tendsto_finsetSum Finset.univ fun i _ => (h₁ i x).pow 2).const_mul 3).sub
      (((h₀ x).const_mul 4).mul hΔ)
    have hDot : Tendsto (fun n => dot3 (h n x • radialLongitudinal (Y n) x)
        (h n x • radialLongitudinal (Y n) x)) F
        (𝓝 (dot3 (H x • radialLongitudinal Z x) (H x • radialLongitudinal Z x))) := by
      simp only [dot3, Matrix.smul_apply, smul_eq_mul]
      exact tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
        ((h₀ x).mul (hL i j x)).mul ((h₀ x).mul (hL i j x))
    have hφSum := tendsto_finsetSum Finset.univ fun i _ => (hφ i x).pow 2
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] at hφSum
    have hRight := (((hφSum.const_mul Real.pi).mul ((h₀ x).pow 2)).add
      (((hπ x).pow 2).const_mul Real.pi)).add (hDot.const_mul (32 * Real.pi^2))
    have hRight' := hRight.const_mul (16 : ℝ)
    have hEq := tendsto_nhds_unique hLeft (hRight'.congr fun n => (hLapse n x).symm)
    simp only [mul_zero, zero_mul, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hEq
    linear_combination hEq

end QG.Scalar.Geometry
