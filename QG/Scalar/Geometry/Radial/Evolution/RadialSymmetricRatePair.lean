import QG.Scalar.Geometry.Radial.Regularity.RadialHighForcedEnergy
import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! The symmetric wave estimate for a fixed spatial rate and its state. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Scalar.Fields

/-- Bound the absolute spatial energy pairing at one date. The principal
matrix uses Lebesgue integration by parts and the remainder uses the
ordinary Hilbert space inequality. -/
theorem radial_symmetric_rate_pair {ι : Type*} [Fintype ι]
    (A : Axis → Space3 → Matrix ι ι ℝ) (u : ι → Function3) (U V R : ι → PhysicalL2)
    {B N : ℝ} (hN : 0 ≤ N)
    (hrepr : ∀ i, ⇑(U i) =ᵐ[volume] u i)
    (heq : ∀ i, ⇑(V i) =ᵐ[volume] fun x =>
      R i x + ∑ k, ∑ j, A k x i j * partialD (u j) k x)
    (hs : ∀ k x, (A k x).IsSymm)
    (hA : ∀ k i j, ContDiff ℝ 1 (fun x => A k x i j))
    (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hdu : ∀ i k, MemLp (partialD (u i) k) 2 volume)
    (hB : ∀ k i j x, ‖A k x i j‖ ≤ B)
    (hD : ∀ k i j x, ‖partialD (fun y => A k y i j) k x‖ ≤ N) :
    |2 * ∑ i, ⟪U i,V i⟫_ℝ| ≤
      (1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2)) * (∑ i, ‖U i‖ ^ 2) +
        ∑ i, ‖R i‖ ^ 2 := by
  let path (s : ℝ) (i : ι) := U i + s • V i
  have hpath (i : ι) : HasDerivAt (fun s => path s i) (V i) 0 := by
    simpa only [path, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (V i)).const_add (U i)
  have hrepr₀ : ∀ i, ⇑(path 0 i) =ᵐ[volume] u i := by
    simpa only [path,zero_smul,add_zero] using hrepr
  have h := symmetricWave_energy_derivative A u path V R 0 B N hpath hrepr₀ heq hs hA hu hdu hB hD
  simp only [path,zero_smul,add_zero] at h
  have he := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hpath i).norm_sq)).unique h
  simp only [path,zero_smul,add_zero,← Finset.mul_sum] at he
  rw [he,abs_le]
  have hUp := symmetricWave_rate_upper A u U R hN hA hD hrepr
  have hNeg (k i j : _) (x : Space3) :
      partialD (fun y => (-A k y) i j) k x = -partialD (fun y => A k y i j) k x := by
    change fderiv ℝ (fun y => -(A k y i j)) x (axis k) = _
    simp [partialD]
  have hLo := symmetricWave_rate_upper (fun k x => -A k x) u U (-R) hN
    (fun k i j => (hA k i j).neg)
    (fun k i j x => by rw [hNeg,norm_neg]; exact hD k i j x) hrepr
  simp only [Pi.neg_apply,inner_neg_right,Finset.sum_neg_distrib,norm_neg] at hLo
  simp_rw [hNeg,neg_mul,Finset.sum_neg_distrib,integral_neg] at hLo
  rw [Finset.sum_neg_distrib] at hLo
  constructor <;> linarith only [hUp,hLo]

end QG.Scalar.Geometry.Dirichlet
