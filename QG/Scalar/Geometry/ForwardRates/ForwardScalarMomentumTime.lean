import QG.Scalar.Geometry.ForwardRates.ForwardScalarTime
import QG.Scalar.Geometry.MassVariation.MassRayMixed

/-! Time increments of the actual scalar momentum density. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private radial_memLp_mul_of_sup from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private contDiffOn_timeDeriv_of_joint from QG.Scalar.Geometry.MassVariation.MassRayMixed

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private theorem finite_l2_sum {ι : Type*} [Fintype ι] (F : ι → Function3) {C : ℝ}
    (h : ∀ i, MemLp (F i) 2 volume ∧ lpNorm (F i) 2 volume ≤ C) :
    MemLp (fun x => ∑ i, F i x) 2 volume ∧
      lpNorm (fun x => ∑ i, F i x) 2 volume ≤ Fintype.card ι * C := by
  rw [show (fun x => ∑ i, F i x) = ∑ i, F i from funext fun x => (Finset.sum_apply x _ _).symm]
  refine ⟨memLp_finsetSum' _ (fun i _ => (h i).1), ?_⟩
  refine (lpNorm_sum_le (s := Finset.univ) (fun i _ => (h i).1) (by norm_num)).trans ?_
  exact (Finset.sum_le_sum fun i _ => (h i).2).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

private theorem l2_sum_two {f g : Function3} {C D : ℝ}
    (hf : MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C)
    (hg : MemLp g 2 volume ∧ lpNorm g 2 volume ≤ D) :
    MemLp (f + g) 2 volume ∧ lpNorm (f + g) 2 volume ≤ C + D :=
  ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 (by norm_num)).trans (add_le_add hf.2 hg.2)⟩

private theorem product_derivative_l2 {a f : Function3} (j : Axis)
    (ha : ContDiff ℝ 2 a) (hf : ContDiff ℝ 1 f) {M D : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x, ‖a x‖ ≤ M) (hDA : ∀ x, ‖partialD a j x‖ ≤ M)
    (hF : MemLp f 2 volume ∧ lpNorm f 2 volume ≤ D)
    (hDF : MemLp (partialD f j) 2 volume ∧ lpNorm (partialD f j) 2 volume ≤ D) :
    MemLp (partialD (a * f) j) 2 volume ∧ lpNorm (partialD (a * f) j) 2 volume ≤ 2 * (M * D) := by
  have hFirst := radial_memLp_mul_of_sup (partialD_smooth (m := 1) ha j).continuous
    hF.1 hM hDA hF.2
  have hSecond := radial_memLp_mul_of_sup ha.continuous hDF.1 hM hA hDF.2
  have he : partialD (a * f) j = partialD a j * f + a * partialD f j := by
    funext x
    exact (partialD_mul (ha.differentiable (by norm_num) x)
      (hf.differentiable one_ne_zero x) j).trans (by
      simp only [Pi.add_apply, Pi.mul_apply]
      ring)
  rw [he, two_mul]
  exact l2_sum_two hFirst hSecond

private def fluxCoeff (f : ℝ → Amp) (solve : Solver) (s : ℝ) (i j : Axis) : Function3 :=
  fun x => (1 + (solve s (f s)).2.1 x) * densInv (spatialMetric units (f s) (solve s (f s))) x i j

private def scalarMomentumRate (f : ℝ → Amp) (solve : Solver) (s : ℝ) : Function3 :=
  fun x => (Hamiltonian.generator units (Energy.data (f s)) (Energy.potentials (solve s (f s)))
    (1 + (solve s (f s)).2.1) (solve s (f s)).2.2 x).pi

/-- Two spatial derivative orders of the free configuration and one of
the free momentum suffice for the actual scalar momentum rate. -/
theorem radial_forward_scalar_momentum_rate_l2 {f : ℝ → Amp} {solve : Solver} {s : ℝ}
    (hf : SmoothEnergy (f s)) {B M : ℝ} (hM : 0 ≤ M) (hNorm : xNorm 6 (f s) ≤ B)
    (hFlux : ∀ i j, ContDiff ℝ 2 (fluxCoeff f solve s i j) ∧
      ∀ x, ‖fluxCoeff f solve s i j x‖ ≤ M ∧ ‖partialD (fluxCoeff f solve s i j) i x‖ ≤ M)
    (hShift : ∀ i, ContDiff ℝ 2 ((solve s (f s)).2.2 i) ∧
      ∀ x, ‖(solve s (f s)).2.2 i x‖ ≤ M ∧
        ‖partialD ((solve s (f s)).2.2 i) i x‖ ≤ M) :
    MemLp (scalarMomentumRate f solve s) 2 volume ∧
      lpNorm (scalarMomentumRate f solve s) 2 volume ≤
        Fintype.card Axis * (Fintype.card Axis * (2 * (M * (2 * B))) + 2 * (M * (2 * B))) := by
  let V := (solve s (f s)).2.2
  let P := velocity (f s) sc
  let Q (j : Axis) := partialD (position (f s) sc) j
  let A := fluxCoeff f solve s
  let D := 2 * (M * (2 * B))
  have hP := velocity_smooth_order hf sc 1
  have hQ (j : Axis) := partialD_smooth (m := 1) (position_smooth_order hf sc 2) j
  have boundP (a : List Axis) (ha : a.length ≤ 6) :=
    radial_velocity_word_l2 (m := 6) a ha hf sc
  have boundQ (a : List Axis) (ha : 1 ≤ a.length) (ha' : a.length ≤ 7) :=
    radial_position_word_l2 (m := 6) a ha ha' hf sc
  have hEn : 2 * xNorm 6 (f s) ≤ 2 * B := by gcongr
  have hMom : MemLp P 2 volume ∧ lpNorm P 2 volume ≤ 2 * B :=
    ⟨(boundP [] (by decide)).1, (boundP [] (by decide)).2.trans hEn⟩
  have hMomD (i : Axis) : MemLp (partialD P i) 2 volume ∧ lpNorm (partialD P i) 2 volume ≤ 2 * B :=
    ⟨(boundP [i] (by simp)).1, (boundP [i] (by simp)).2.trans hEn⟩
  have hPos (j : Axis) : MemLp (Q j) 2 volume ∧ lpNorm (Q j) 2 volume ≤ 2 * B :=
    ⟨(boundQ [j] (by simp) (by simp)).1, (boundQ [j] (by simp) (by simp)).2.trans hEn⟩
  have hPosD (i j : Axis) : MemLp (partialD (Q j) i) 2 volume ∧ lpNorm (partialD (Q j) i) 2 volume ≤ 2 * B :=
    ⟨(boundQ [i,j] (by simp) (by simp)).1, (boundQ [i,j] (by simp) (by simp)).2.trans hEn⟩
  have hAdv (i : Axis) :=
    product_derivative_l2 i (hShift i).1 hP hM (fun x => ((hShift i).2 x).1)
      (fun x => ((hShift i).2 x).2) hMom (hMomD i)
  have hGrad (i j : Axis) :=
    product_derivative_l2 i (hFlux i j).1 (hQ j) hM (fun x => ((hFlux i j).2 x).1)
      (fun x => ((hFlux i j).2 x).2) (hPos j) (hPosD i j)
  let F (i : Axis) : Function3 :=
    (fun x => ∑ j, partialD (A i j * Q j) i x) + partialD (V i * P) i
  have hSum (i : Axis) : MemLp (F i) 2 volume ∧ lpNorm (F i) 2 volume ≤ Fintype.card Axis * D + D :=
    l2_sum_two (finite_l2_sum _ (hGrad i)) (hAdv i)
  have hRate : scalarMomentumRate f solve s = fun x => ∑ i, F i x := by
    funext x
    change (∑ i, partialD (Hamiltonian.scalarFlow _ _ _ _ i) i x) = _
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have he : Hamiltonian.scalarFlow ((Energy.data (f s)).metric units (Energy.potentials (solve s (f s))))
        (Energy.data (f s)) (1 + (solve s (f s)).2.1) V i =
        (fun y => ∑ j, (A i j * Q j) y) + V i * P := by
      funext y
      rw [Hamiltonian.scalarFlow, Energy.metric_data]
      simp only [A, fluxCoeff, Energy.data, Q, P, Pi.add_apply, Pi.mul_apply, Pi.one_apply, Finset.mul_sum, mul_assoc]
    rw [he]
    have hTerm (j : Axis) : DifferentiableAt ℝ (A i j * Q j) x :=
      ((hFlux i j).1.differentiable (by norm_num) x).mul ((hQ j).differentiable one_ne_zero x)
    have hLast : DifferentiableAt ℝ (V i * P) x :=
      ((hShift i).1.differentiable (by norm_num) x).mul (hP.differentiable one_ne_zero x)
    rw [show partialD ((fun y => ∑ j, (A i j * Q j) y) + V i * P) i x =
        partialD (fun y => ∑ j, (A i j * Q j) y) i x + partialD (V i * P) i x by
      simp only [partialD, fderiv_add (DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ => hTerm j))
        hLast, _root_.add_apply]]
    change _ = F i x
    simp only [F, Pi.add_apply, partialD_sum _ (fun j _ => hTerm j)]
  rw [hRate]
  exact finite_l2_sum F hSum

/-- A pointwise rate with a uniform spatial L² bound gives signed
physical L² increments on the original time segment. -/
theorem radial_slab_l2_increment_of_rate {I K : Set ℝ} (hI : IsOpen I)
    (hK : Convex ℝ K) (hKI : K ⊆ I) {F D : ℝ → Function3}
    (hSmooth : ContDiffOn ℝ 1 (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ univ))
    (hDer : ∀ s ∈ I, ∀ x, HasDerivAt (fun q => F q x) (D s x) s)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ s ∈ K, MemLp (D s) 2 volume ∧ lpNorm (D s) 2 volume ≤ C)
    {t u : ℝ} (ht : t ∈ K) (hu : u ∈ K) :
    MemLp (F u - F t) 2 volume ∧ lpNorm (F u - F t) 2 volume ≤ C * |u-t| := by
  have hCont : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (K ×ˢ univ) := by
    have hSmooth' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1)
        (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ univ) := by
      simpa only [zero_add] using hSmooth
    apply ((contDiffOn_timeDeriv_of_joint hI (n := 0) hSmooth').continuousOn.mono
      (Set.prod_mono hKI (fun _ hs => hs))).congr
    exact fun p hp => (hDer p.1 (hKI hp.1) p.2).deriv.symm
  by_cases h : u = t
  · subst u
    simpa only [sub_self, abs_zero, mul_zero, lpNorm_zero] using
      (show MemLp (0 : Function3) 2 volume ∧ (0 : ℝ) ≤ 0 from ⟨MemLp.zero, le_rfl⟩)
  have hh : u-t ≠ 0 := sub_ne_zero.mpr h
  have hSeg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : t + (u-t)*s ∈ K := by
    convert hK ht hu (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s) using 1
    simp only [smul_eq_mul]
    ring
  obtain ⟨hMem, hNorm⟩ := timeQuotient_memLp_bound hC hh hSeg
    (fun s hs => hDer s (hKI hs)) hCont hBound
  have hEq : F u - F t = (u-t) • timeQuotient F (u-t) t := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, timeQuotient,
      show t + (u-t) = u by ring]
    field_simp
  rw [hEq]
  refine ⟨hMem.const_smul _, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left hNorm (abs_nonneg _)

/-- The momentum density increment of the same canonical slab is Lipschitz
in spatial L² under the uniform flux and shift coefficient bounds. -/
theorem radial_forward_slab_scalar_momentum_increment
    {I K : Set ℝ} (hI : IsOpen I) (hK : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B)
    (hFlux : ∀ s ∈ K, ∀ i j, ContDiff ℝ 2 (fluxCoeff f solve s i j) ∧
      ∀ x, ‖fluxCoeff f solve s i j x‖ ≤ M ∧ ‖partialD (fluxCoeff f solve s i j) i x‖ ≤ M)
    (hShift : ∀ s ∈ K, ∀ i, ContDiff ℝ 2 ((solve s (f s)).2.2 i) ∧
      ∀ x, ‖(solve s (f s)).2.2 i x‖ ≤ M ∧
        ‖partialD ((solve s (f s)).2.2 i) i x‖ ≤ M)
    {t u : ℝ} (ht : t ∈ K) (hu : u ∈ K) :
    MemLp (velocity (f u) sc - velocity (f t) sc) 2 volume ∧
      lpNorm (velocity (f u) sc - velocity (f t) sc) 2 volume ≤
        (Fintype.card Axis * (Fintype.card Axis * (2 * (M * (2 * B))) + 2 * (M * (2 * B)))) * |u-t| := by
  let C : ℝ := Fintype.card Axis * (Fintype.card Axis * (2 * (M * (2 * B))) + 2 * (M * (2 * B)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hSmooth : ContDiffOn ℝ 1 (fun p : ℝ × Space3 => velocity (f p.1) sc p.2) (I ×ˢ univ) := by
    simpa only [Nat.cast_one] using ((hSlab.1 1).2.2 sc).2
  exact radial_slab_l2_increment_of_rate hI hK hKI (F := fun s => velocity (f s) sc)
    (D := scalarMomentumRate f solve) hSmooth
    (fun s hs x => ((hSlab.2 s hs).2.2.2 x).1.2.2) hC (fun s hs =>
      radial_forward_scalar_momentum_rate_l2 (hSlab.2 s (hKI hs)).1.1 hM
        (hNorm s hs) (hFlux s hs) (hShift s hs)) ht hu

end QG.Scalar.Geometry.Dirichlet
