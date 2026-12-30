import QG.Scalar.Geometry.Radial.Evolution.RadialForwardLowerChart
import QG.Scalar.Geometry.MassVariation.MassRayTimeDifference
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
import QG.Scalar.Geometry.Radial.Evolution.RadialFreeEnergyJets
import QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
import QG.Scalar.Geometry.MassVariation.MassRayMixed

/-! Time increments of the actual scalar configuration on a canonical ADM
slab, using only the order-six chart budget and a spatial determinant floor. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private radial_memLp_mul_of_sup from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private contDiffOn_timeDeriv_of_joint from QG.Scalar.Geometry.MassVariation.MassRayMixed

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The zeroth stationary jet of one order-six chart bounds all its
literal auxiliary values and their first spatial derivatives. The bound
is independent of the centre, solution and physical point. -/
theorem radial_forward_chart_auxiliary_caps (B : ℕ → ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ {y f : Amp} {a : Aux} {d : ℝ} {solve : Amp → Aux},
      Canonical.BH.onBranch y a 6 d B solve → SmoothEnergy f → xNorm 6 (f-y) < d →
      ∀ q x, ‖auxiliarySlot (solve f) q x‖ ≤ M ∧
        ∀ i, ‖partialD (auxiliarySlot (solve f) q) i x‖ ≤ M := by
  let R := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * max (B 0) 0
  let D (i : Axis) := dirichletValue 3 ∘L dirichletDeriv 5 i
  let M := (‖dirichletValue 4‖ + ∑ i, ‖D i‖) * R
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M, hM, fun {y f a d solve} chart hf hNear q x => ?_⟩
  obtain ⟨u, hu, hVal⟩ := radial_chart_auxiliary_representative (s := 4) (by decide)
    chart hf hNear q
  have hValue : (⇑(dirichletValue 4 u) : Function3) = auxiliarySlot (solve f) q := funext hVal
  rw [← hValue]
  refine ⟨((dirichletValue 4 u).norm_coe_le_norm x).trans ?_, fun i => ?_⟩
  · exact ((dirichletValue 4).le_opNorm u).trans
      (mul_le_mul (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (D i).opNorm_nonneg))
        hu (norm_nonneg u) (by positivity))
  · rw [dirichletValue_partialD 3]
    change ‖D i u x‖ ≤ M
    apply ((D i u).norm_coe_le_norm x).trans
    apply ((D i).le_opNorm u).trans
    have hi : ‖D i‖ ≤ ∑ k, ‖D k‖ :=
      Finset.single_le_sum (fun k _ => (D k).opNorm_nonneg) (Finset.mem_univ i)
    exact mul_le_mul (hi.trans (le_add_of_nonneg_left (dirichletValue 4).opNorm_nonneg))
      hu (norm_nonneg u) (by positivity)

private def scalarConfigurationRate (f : ℝ → Amp) (solve : Solver) (s : ℝ) : Function3 :=
  fun x => (Hamiltonian.generator units (Energy.data (f s)) (Energy.potentials (solve s (f s)))
    (1 + (solve s (f s)).2.1) (solve s (f s)).2.2 x).phi

private theorem scalarConfigurationRate_l2 {f : ℝ → Amp} {solve : Solver} {s : ℝ}
    (hf : SmoothEnergy (f s)) (hStationary : Energy.Stationary units (f s) 0 (solve s (f s)))
    {B M e : ℝ} (hM : 0 ≤ M) (he : 0 < e) (hNorm : xNorm 6 (f s) ≤ B)
    (hN : ∀ x, ‖1 + (solve s (f s)).2.1 x‖ ≤ M)
    (hV : ∀ i x, ‖(solve s (f s)).2.2 i x‖ ≤ M)
    (hFloor : ∀ x, e ≤ (spatialMetric units (f s) (solve s (f s)) x).det) :
    MemLp (scalarConfigurationRate f solve s) 2 volume ∧
      lpNorm (scalarConfigurationRate f solve s) 2 volume ≤
        (M / Real.sqrt e) * (2 * B) + (Fintype.card Axis : ℝ) * (M * (2 * B)) := by
  let a := solve s (f s)
  let H := spatialMetric units (f s) a
  let N := fun x => 1 + a.2.1 x
  let V := a.2.2
  have hReg := Energy.regularPoint_of_stationary hStationary hf
  have hNp : Continuous N := continuous_const.add
    ((hStationary.regular _ (auxiliarySlot_mem a (true, none))).1 0).continuous
  have hVp (i : Axis) : Continuous (V i) :=
    ((hStationary.regular _ (auxiliarySlot_mem a (true, some i))).1 0).continuous
  have hdet : Continuous (fun x => (H x).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => (hReg.metric i j).continuous
  let coeff := fun x => N x / Real.sqrt (H x).det
  have hCoeff : Continuous coeff := hNp.div (Real.continuous_sqrt.comp hdet)
    (fun x => (Real.sqrt_pos_of_pos (he.trans_le (hFloor x))).ne')
  have hCoeffBound (x : Space3) : ‖coeff x‖ ≤ M / Real.sqrt e := by
    rw [norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos_of_pos he)
      (Real.sqrt_le_sqrt (hFloor x))).trans
      (div_le_div_of_nonneg_right (hN x) (Real.sqrt_nonneg e))
  let p := velocity (f s) sc
  let D (i : Axis) := partialD (position (f s) sc) i
  let G (i : Axis) := fun x => V i x * D i x
  have hp : MemLp p 2 volume ∧ lpNorm p 2 volume ≤ 2 * B := by
    have h := radial_velocity_word_l2 (m := 6) [] (by simp) hf sc
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hNorm (by norm_num))⟩
  have hD (i : Axis) : MemLp (D i) 2 volume ∧ lpNorm (D i) 2 volume ≤ 2 * B := by
    have h := radial_position_word_l2 (m := 6) [i] (by simp) (by simp) hf sc
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hNorm (by norm_num))⟩
  have hG (i : Axis) : MemLp (G i) 2 volume ∧ lpNorm (G i) 2 volume ≤ M * (2 * B) :=
    radial_memLp_mul_of_sup (hVp i) (hD i).1 hM (hV i) (hD i).2
  have hc := radial_memLp_mul_of_sup hCoeff hp.1 (div_nonneg hM (Real.sqrt_nonneg e)) hCoeffBound hp.2
  have heq : scalarConfigurationRate f solve s = (fun x => coeff x * p x) + ∑ i, G i := by
    funext x
    simp only [scalarConfigurationRate, Hamiltonian.generator, Pi.add_apply, Finset.sum_apply]
    rw [Energy.metric_data]
    simp only [Energy.data, coeff, H, N, V, a, p, G, D, Pi.one_apply]
    ring
  have hsum : MemLp (∑ i, G i) 2 volume := by
    rw [show (∑ i, G i) = (fun x => ∑ i, G i x) from
      funext fun x => Finset.sum_apply x _ _]
    exact memLp_finsetSum Finset.univ fun i _ => (hG i).1
  rw [heq]
  refine ⟨hc.1.add hsum, (lpNorm_add_le hc.1 (by norm_num)).trans ?_⟩
  apply add_le_add hc.2
  refine (lpNorm_sum_le (s := Finset.univ) (fun i _ => (hG i).1) (by norm_num)).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => (hG i).2

/-- The ADM scalar row controls the physical configuration increment in
Lebesgue L² even when the configuration itself is only homogeneous at
frequency zero. The estimate holds in either direction on the slab. -/
theorem radial_forward_slab_scalar_configuration_increment
    {I K : Set ℝ} (hI : IsOpen I) (hK : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {B M e : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (he : 0 < e)
    (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B)
    (hN : ∀ s ∈ K, ∀ x, ‖1 + (solve s (f s)).2.1 x‖ ≤ M)
    (hV : ∀ s ∈ K, ∀ i x, ‖(solve s (f s)).2.2 i x‖ ≤ M)
    (hFloor : ∀ s ∈ K, ∀ x, e ≤ (spatialMetric units (f s) (solve s (f s)) x).det)
    {t u : ℝ} (ht : t ∈ K) (hu : u ∈ K) :
    MemLp (position (f u) sc - position (f t) sc) 2 volume ∧
      lpNorm (position (f u) sc - position (f t) sc) 2 volume ≤
        ((M / Real.sqrt e) * (2 * B) + (Fintype.card Axis : ℝ) * (M * (2 * B))) * |u-t| := by
  let F (s : ℝ) := position (f s) sc
  let D := scalarConfigurationRate f solve
  let C := (M / Real.sqrt e) * (2 * B) + (Fintype.card Axis : ℝ) * (M * (2 * B))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hDer (s : ℝ) (hs : s ∈ I) (x : Space3) : HasDerivAt (fun t => F t x) (D s x) s :=
    ((hSlab.2 s hs).2.2.2 x).1.2.1
  have hSmooth : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fun p : ℝ × Space3 => F p.1 p.2)
      (I ×ˢ (univ : Set Space3)) := by
    simpa only [zero_add, Nat.cast_one] using ((hSlab.1 1).2.2 sc).1
  have hCont : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (K ×ˢ (univ : Set Space3)) := by
    apply ((contDiffOn_timeDeriv_of_joint hI (n := 0) hSmooth).continuousOn.mono
      (Set.prod_mono hKI (fun _ hs => hs))).congr
    exact fun p hp => (hDer p.1 (hKI hp.1) p.2).deriv.symm
  have hRate (s : ℝ) (hs : s ∈ K) : MemLp (D s) 2 volume ∧ lpNorm (D s) 2 volume ≤ C :=
    scalarConfigurationRate_l2 (hSlab.2 s (hKI hs)).1.1 (hSlab.2 s (hKI hs)).2.1
      hM he (hNorm s hs) (hN s hs) (hV s hs) (hFloor s hs)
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
    (fun s hs => hDer s (hKI hs)) hCont hRate
  have hEq : F u - F t = (u-t) • timeQuotient F (u-t) t := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, timeQuotient,
      show t + (u-t) = u by ring]
    field_simp
  change MemLp (F u - F t) 2 volume ∧ lpNorm (F u - F t) 2 volume ≤ C * |u-t|
  rw [hEq]
  refine ⟨hMem.const_smul _, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left hNorm (abs_nonneg _)

end QG.Scalar.Geometry.Dirichlet
