import QG.Geometry.Constraints.Momentum
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The all-space leading energy term for the symmetrized wave reduction.
Lebesgue integrals use the ordinary spatial L² assumptions. -/

noncomputable section

open MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

private theorem integrable_wave_product {u v A : Function3} {M : ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hA : Continuous A) (hM : ∀ x, ‖A x‖ ≤ M) :
    Integrable (fun x => A x * (u x * v x)) := by
  simpa only [Pi.mul_apply] using
    (hu.integrable_mul hv).bdd_mul hA.aestronglyMeasurable (Filter.Eventually.of_forall hM)

private theorem wave_entry_ibp {u v A : Function3} (k : Axis) {M N : ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hA : ContDiff ℝ 1 A)
    (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume)
    (hdu₂ : MemLp (partialD u k) 2 volume) (hdv₂ : MemLp (partialD v k) 2 volume)
    (hM : ∀ x, ‖A x‖ ≤ M) (hN : ∀ x, ‖partialD A k x‖ ≤ N) :
    (∫ x, A x * (u x * partialD v k x)) =
      -(∫ x, A x * (partialD u k x * v x)) - ∫ x, partialD A k x * (u x * v x) := by
  have hAc : Continuous (partialD A k) :=
    ((hA.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have h₁ := integrable_wave_product hdu₂ hv₂ hA.continuous hM
  have h₂ := integrable_wave_product hu₂ hv₂ hAc hN
  have h₃ := integrable_wave_product hu₂ hdv₂ hA.continuous hM
  have h₄ := integrable_wave_product hu₂ hv₂ hA.continuous hM
  let f : Function3 := fun x => A x * u x
  have hdiff := (hA.mul hu).differentiable one_ne_zero
  have hd (x : Space3) :
      fderiv ℝ f x (axis k) * v x =
        A x * (partialD u k x * v x) + partialD A k x * (u x * v x) := by
    change partialD (fun y => A y * u y) k x * v x = _
    rw [QG.Geometry.partialD_mul (hA.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x)]
    ring
  have hs (x : Space3) : f x * fderiv ℝ v x (axis k) = A x * (u x * partialD v k x) := by
    change (A x * u x) * partialD v k x = _
    ring
  have ht (x : Space3) : f x * v x = A x * (u x * v x) := by
    change (A x * u x) * v x = _
    ring
  have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space3)) (v := axis k) (f := f) (g := v)
    ((h₁.add h₂).congr (ae_of_all _ fun x => (hd x).symm))
    (h₃.congr (ae_of_all _ fun x => (hs x).symm))
    (h₄.congr (ae_of_all _ fun x => (ht x).symm))
    (fun x _ => hdiff x) (fun x _ => hv.differentiable one_ne_zero x)
  simp_rw [hd,hs] at hp
  rw [integral_add h₁ h₂] at hp
  linarith only [hp]

/-- Symmetry of a spatial principal matrix transfers its first-order
contribution to a derivative of the coefficient. Each entry and its
indicated derivative are uniformly bounded in space. -/
theorem symmetricWave_principal_identity {ι : Type*} [Fintype ι]
    (A : Space3 → Matrix ι ι ℝ) (u : ι → Function3) (k : Axis) {M N : ℝ}
    (hs : ∀ x, (A x).IsSymm)
    (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j))
    (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hu₂ : ∀ i, MemLp (u i) 2 volume)
    (hdu₂ : ∀ i, MemLp (partialD (u i) k) 2 volume)
    (hM : ∀ i j x, ‖A x i j‖ ≤ M)
    (hN : ∀ i j x, ‖partialD (fun y => A y i j) k x‖ ≤ N) :
    2 * (∫ x, ∑ i, ∑ j, A x i j * (u i x * partialD (u j) k x)) =
      -(∫ x, ∑ i, ∑ j, partialD (fun y => A y i j) k x * (u i x * u j x)) := by
  classical
  let F (i j : ι) (x : Space3) := A x i j * (u i x * partialD (u j) k x)
  let G (i j : ι) (x : Space3) := partialD (fun y => A y i j) k x * (u i x * u j x)
  have hF (i j : ι) : Integrable (F i j) :=
    integrable_wave_product (hu₂ i) (hdu₂ j) (hA i j).continuous (hM i j)
  have hG (i j : ι) : Integrable (G i j) :=
    integrable_wave_product (hu₂ i) (hu₂ j)
      (((hA i j).fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous (hN i j)
  change 2 * (∫ x, ∑ i, ∑ j, F i j x) = -(∫ x, ∑ i, ∑ j, G i j x)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hF i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hG i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hF _ j),integral_finsetSum _ (fun j _ => hG _ j)]
  have hIBP (i j : ι) : (∫ x, F i j x) = -(∫ x, F j i x) - ∫ x, G i j x := by
    have he (x : Space3) : A x i j * (partialD (u i) k x * u j x) = F j i x := by
      dsimp [F]
      rw [(hs x).apply j i, mul_comm (partialD (u i) k x)]
    simpa only [F,G,he] using wave_entry_ibp k (hu i) (hu j) (hA i j)
      (hu₂ i) (hu₂ j) (hdu₂ i) (hdu₂ j) (hM i j) (hN i j)
  have hsum : (∑ i, ∑ j, ∫ x, F i j x) = (∑ i, ∑ j, (-(∫ x, F j i x) - ∫ x, G i j x)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hIBP i j
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j => ∫ x, F j i x)] at hsum
  linarith only [hsum]


private abbrev WaveL2 := Lp ℝ 2 (volume : Measure Space3)

private theorem wave_entry_L2_inner (u v : WaveL2) :
    ⟪u, v⟫_ℝ = ∫ x, u x * v x := by
  simp only [MeasureTheory.L2.inner_def,Real.inner_apply]

/-- Differentiate the full squared L² norm of a strongly differentiable
solution at a date. The equation may hold only almost everywhere in the
spatial variable. The symmetrized principal matrices are indexed by
spatial direction and the other terms are supplied as an L² forcing. -/
theorem symmetricWave_energy_derivative {ι : Type*} [Fintype ι]
    (A : Axis → Space3 → Matrix ι ι ℝ) (u : ι → Function3)
    (U : ℝ → ι → WaveL2) (V F : ι → WaveL2) (t M N : ℝ)
    (hder : ∀ i, HasDerivAt (fun s => U s i) (V i) t)
    (hrepr : ∀ i, ⇑(U t i) =ᵐ[volume] u i)
    (heq : ∀ i, ⇑(V i) =ᵐ[volume] fun x =>
      (F i) x + ∑ k, ∑ j, A k x i j * partialD (u j) k x)
    (hs : ∀ k x, (A k x).IsSymm)
    (hA : ∀ k i j, ContDiff ℝ 1 (fun x => A k x i j))
    (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hdu₂ : ∀ i k, MemLp (partialD (u i) k) 2 volume)
    (hM : ∀ k i j x, ‖A k x i j‖ ≤ M)
    (hN : ∀ k i j x, ‖partialD (fun y => A k y i j) k x‖ ≤ N) :
    HasDerivAt (fun s => ∑ i, ‖U s i‖ ^ 2)
      (2 * (∑ i, ⟪U t i, F i⟫_ℝ) -
        ∑ k, ∫ x, ∑ i, ∑ j, partialD (fun y => A k y i j) k x * (u i x * u j x)) t := by
  classical
  have hu₂ (i : ι) : MemLp (u i) 2 volume := (memLp_congr_ae (hrepr i)).mp (Lp.memLp (U t i))
  let P (k : Axis) (i j : ι) (x : Space3) := A k x i j * (u i x * partialD (u j) k x)
  have hP (k : Axis) (i j : ι) : Integrable (P k i j) := integrable_wave_product
    (hu₂ i) (hdu₂ j k) (hA k i j).continuous (hM k i j)
  have hinner (i : ι) : ⟪U t i, V i⟫_ℝ =
      ⟪U t i, F i⟫_ℝ + ∫ x, ∑ k, ∑ j, P k i j x := by
    have hG : Integrable (fun x => ∑ k, ∑ j, P k i j x) :=
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hP k i j
    simp only [wave_entry_L2_inner]
    have hUF : Integrable (fun x => (U t i) x * (F i) x) :=
      (Lp.memLp (U t i)).integrable_mul (Lp.memLp (F i))
    rw [← integral_add hUF hG]
    apply integral_congr_ae
    filter_upwards [hrepr i,heq i] with x hx hv
    rw [hx,hv]
    simp only [mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by dsimp [P]; ring
  have hmain := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hder i).norm_sq
  refine hmain.congr_deriv ?_
  simp only [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum : (∑ i, ∫ x, ∑ k, ∑ j, P k i j x) =
      ∑ k, ∫ x, ∑ i, ∑ j, P k i j x := by
    simp_rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun j _ => hP _ _ j),
      integral_finsetSum _ (fun j _ => hP _ _ j)]
    exact Finset.sum_comm
  rw [hsum, mul_add, Finset.mul_sum (a := (2 : ℝ)) (s := (Finset.univ : Finset Axis))]
  have hprincipal (k : Axis) : 2 * (∫ x, ∑ i, ∑ j, P k i j x) =
      -(∫ x, ∑ i, ∑ j, partialD (fun y => A k y i j) k x * (u i x * u j x)) :=
    symmetricWave_principal_identity (A k) u k (hs k) (hA k) hu hu₂ (fun i => hdu₂ i k) (hM k) (hN k)
  have hpSum := Finset.sum_congr (s₁ := (Finset.univ : Finset Axis)) rfl (fun k _ => hprincipal k)
  rw [hpSum,Finset.sum_neg_distrib,sub_eq_add_neg]

end QG.Scalar.Fields
