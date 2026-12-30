import QG.Scalar.Geometry.ForwardRates.ForwardScalarMomentumTime
import QG.Scalar.Geometry.Radial.Mesh.RadialNativePath

/-! Configuration-gradient increments of the original ADM trajectory. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private scalarConfigurationRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarTime
open private finite_l2_sum product_derivative_l2 l2_sum_two from QG.Scalar.Geometry.ForwardRates.ForwardScalarMomentumTime

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

def forwardTensorConfigurationRate (f : ℝ → Amp) (solve : Solver) (s : ℝ)
    (i j : Axis) : Function3 :=
  fun x => units.kappa⁻¹ * traceFree
    (Hamiltonian.generator units (Energy.data (f s)) (Energy.potentials (solve s (f s)))
      (1 + (solve s (f s)).2.1) (solve s (f s)).2.2 x).metric i j

/-- The spatial derivative of a pointwise configuration rate gives the
signed increment of the spatial gradient on the same slab. -/
theorem radial_slab_l2_gradient_increment_of_rate {I K : Set ℝ} (hI : IsOpen I)
    (hK : Convex ℝ K) (hKI : K ⊆ I) {F D : ℝ → Function3}
    (hSmooth : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ univ))
    (hDer : ∀ s ∈ I, ∀ x, HasDerivAt (fun q => F q x) (D s x) s)
    (i : Axis) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ s ∈ K, MemLp (partialD (D s) i) 2 volume ∧ lpNorm (partialD (D s) i) 2 volume ≤ C)
    {t u : ℝ} (ht : t ∈ K) (hu : u ∈ K) :
    MemLp (partialD (F u) i - partialD (F t) i) 2 volume ∧
      lpNorm (partialD (F u) i - partialD (F t) i) 2 volume ≤ C * |u-t| := by
  refine radial_slab_l2_increment_of_rate hI hK hKI
    (F := fun s => partialD (F s) i) (D := fun s => partialD (D s) i)
    ?_ ?_ hC hBound ht hu
  · have hSmooth' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1)
        (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ univ) := by
      convert hSmooth using 1; norm_num
    simpa only [Nat.cast_one] using contDiffOn_partialD_of_joint hI (n := 1) hSmooth' i
  · intro s hs x
    have he : (fun z => deriv (fun q => F q z) s) = D s :=
      funext fun z => (hDer s hs z).deriv
    have hd := hasDerivAt_partialD_of_joint_contDiff hI hSmooth hs x i
    rwa [he] at hd

/-- The free tensor position gradient has the signed increment bound
supplied by the gradient of the literal trace-free metric rate. -/
theorem radial_forward_slab_tensor_configuration_gradient_increment
    {I K : Set ℝ} (hI : IsOpen I) (hK : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (i j k : Axis) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ s ∈ K, MemLp (partialD (forwardTensorConfigurationRate f solve s i j) k) 2 volume ∧
      lpNorm (partialD (forwardTensorConfigurationRate f solve s i j) k) 2 volume ≤ C)
    {t u : ℝ} (ht : t ∈ K) (hu : u ∈ K) :
    MemLp (partialD (position (f u) (tt i j)) k - partialD (position (f t) (tt i j)) k) 2 volume ∧
      lpNorm (partialD (position (f u) (tt i j)) k - partialD (position (f t) (tt i j)) k)
        2 volume ≤ C * |u-t| := by
  exact radial_slab_l2_gradient_increment_of_rate hI hK hKI
    (F := fun s => position (f s) (tt i j)) (D := fun s => forwardTensorConfigurationRate f solve s i j)
    (by simpa using ((hSlab.1 2).2.2 (tt i j)).1)
    (fun s hs x => (radial_slab_free_metric_scalar_rates hI hSlab hs x).1 i j) k hC hBound ht hu

def forwardScalarConfigurationCoeff (f : ℝ → Amp) (solve : Solver) (s : ℝ) : Function3 :=
  fun x => (1 + (solve s (f s)).2.1 x) / Real.sqrt (spatialMetric units (f s) (solve s (f s)) x).det

private theorem scalar_configuration_rate_eq {f : ℝ → Amp} {solve : Solver} {s : ℝ} :
    scalarConfigurationRate f solve s = forwardScalarConfigurationCoeff f solve s * velocity (f s) sc +
      (fun x => ∑ i, (solve s (f s)).2.2 i x * partialD (position (f s) sc) i x) := by
  funext x
  simp only [scalarConfigurationRate, Hamiltonian.generator, Pi.add_apply, Pi.mul_apply]
  rw [Energy.metric_data]
  simp only [Energy.data, forwardScalarConfigurationCoeff, Pi.one_apply]
  ring

/-- The spatial gradient of the scalar configuration has a signed L²
increment bound under uniform lapse-density and shift coefficient caps. -/
theorem radial_forward_slab_scalar_configuration_gradient_increment
    {I K : Set ℝ} (hI : IsOpen I) (hK : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B)
    (k : Axis)
    (hCoeff : ∀ s ∈ K, ContDiff ℝ 2 (forwardScalarConfigurationCoeff f solve s) ∧
      ∀ x, ‖forwardScalarConfigurationCoeff f solve s x‖ ≤ M ∧
        ‖partialD (forwardScalarConfigurationCoeff f solve s) k x‖ ≤ M)
    (hShift : ∀ s ∈ K, ∀ i, ContDiff ℝ 2 ((solve s (f s)).2.2 i) ∧
      ∀ x, ‖(solve s (f s)).2.2 i x‖ ≤ M ∧
        ‖partialD ((solve s (f s)).2.2 i) k x‖ ≤ M)
    {t u : ℝ} (ht : t ∈ K) (hu : u ∈ K) :
    MemLp (partialD (position (f u) sc) k - partialD (position (f t) sc) k) 2 volume ∧
      lpNorm (partialD (position (f u) sc) k - partialD (position (f t) sc) k) 2 volume ≤
        (2 * (M * (2 * B)) + Fintype.card Axis * (2 * (M * (2 * B)))) * |u-t| := by
  let C := 2 * (M * (2 * B))
  have hC : 0 ≤ C + Fintype.card Axis * C := by dsimp [C]; positivity
  refine radial_slab_l2_gradient_increment_of_rate hI hK hKI
    (F := fun s => position (f s) sc) (D := scalarConfigurationRate f solve)
    (by simpa using ((hSlab.1 2).2.2 sc).1)
    (fun s hs x => (radial_slab_free_metric_scalar_rates hI hSlab hs x).2.1) k hC ?_ ht hu
  intro s hs
  let P := velocity (f s) sc
  let Q (i : Axis) := partialD (position (f s) sc) i
  let V := (solve s (f s)).2.2
  let A := forwardScalarConfigurationCoeff f solve s
  have hf := (hSlab.2 s (hKI hs)).1.1
  have hP := velocity_smooth_order hf sc 1
  have hQ (i : Axis) := partialD_smooth (m := 1) (position_smooth_order hf sc 2) i
  have hEn : 2 * xNorm 6 (f s) ≤ 2 * B := by gcongr; exact hNorm s hs
  have boundP (l : List Axis) (hl : l.length ≤ 6) :
      MemLp (spatialDerivative P l) 2 volume ∧ lpNorm (spatialDerivative P l) 2 volume ≤ 2 * B :=
    let h := radial_velocity_word_l2 (m := 6) l hl hf sc
    ⟨h.1, h.2.trans hEn⟩
  have boundQ (l : List Axis) (hl : 1 ≤ l.length) (hl' : l.length ≤ 7) :
      MemLp (spatialDerivative (position (f s) sc) l) 2 volume ∧
        lpNorm (spatialDerivative (position (f s) sc) l) 2 volume ≤ 2 * B :=
    let h := radial_position_word_l2 (m := 6) l hl hl' hf sc
    ⟨h.1, h.2.trans hEn⟩
  have hNormal := product_derivative_l2 (a := A) (f := P) k (hCoeff s hs).1 hP hM
    (fun x => ((hCoeff s hs).2 x).1) (fun x => ((hCoeff s hs).2 x).2)
    (D := 2 * B) (boundP [] (by simp)) (boundP [k] (by simp))
  have hAdv (i : Axis) := product_derivative_l2 (a := V i) (f := Q i) k (hShift s hs i).1 (hQ i) hM
    (fun x => ((hShift s hs i).2 x).1) (fun x => ((hShift s hs i).2 x).2)
    (D := 2 * B) (boundQ [i] (by simp) (by simp)) (boundQ [k,i] (by simp) (by simp))
  have he : partialD (scalarConfigurationRate f solve s) k =
      partialD (A * P) k + (fun x => ∑ i, partialD (V i * Q i) k x) := by
    rw [scalar_configuration_rate_eq]
    funext x
    have hTerm (i : Axis) : DifferentiableAt ℝ (V i * Q i) x :=
      ((hShift s hs i).1.differentiable (by norm_num) x).mul ((hQ i).differentiable one_ne_zero x)
    have hFirst : DifferentiableAt ℝ (A * P) x :=
      ((hCoeff s hs).1.differentiable (by norm_num) x).mul (hP.differentiable one_ne_zero x)
    change partialD (A * P + (fun y => ∑ i, (V i * Q i) y)) k x = _
    rw [show partialD (A * P + (fun y => ∑ i, (V i * Q i) y)) k x =
        partialD (A * P) k x + partialD (fun y => ∑ i, (V i * Q i) y) k x by
      simp only [partialD, fderiv_add hFirst (DifferentiableAt.fun_sum
        (u := Finset.univ) (fun i _ => hTerm i)), _root_.add_apply]]
    simp only [Pi.add_apply, partialD_sum _ (fun i _ => hTerm i)]
  rw [he]
  exact l2_sum_two hNormal (finite_l2_sum _ hAdv)

end QG.Scalar.Geometry.Dirichlet
