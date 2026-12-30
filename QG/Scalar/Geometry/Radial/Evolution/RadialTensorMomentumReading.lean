import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
import QG.Scalar.Geometry.Dirichlet.WeakDerivatives
import QG.Scalar.Geometry.Dirichlet.AuxInput
import QG.Canonical.BlackHoles.RegularFlow

/-! Compact transverse-traceless readings of the tensor momentum on an
actual open ADM slab. The longitudinal stationary lift drops out exactly. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Geometry.Hamiltonian QG.Canonical QG.Canonical.BH.RegularFlow

open private spatialInclusion from QG.Scalar.Geometry.Dirichlet.HamiltonianJet
open private tt_pair_pointwise from QG.Geometry.Hamiltonian.FlatKinetic

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private theorem compact_tt_longitudinal_zero (q : TT)
    (hq : ∀ i j, HasCompactSupport ⇑(q.val i j)) {Y : Vector3}
    (hY : ∀ i, ContDiff ℝ 2 (Y i)) :
    (∫ x, ∑ i, ∑ j, q.val i j x * longitudinal Y i j x) = 0 := by
  have hLeft (i j : Axis) : Integrable (fun x => partialD (Y j) i x * q.val i j x) :=
    ((partialD_smooth (m := 0) ((hY j).of_le (by norm_num)) i).continuous.mul
      (q.val i j).continuous).integrable_of_hasCompactSupport (hq i j).mul_left
  have hRight (i j : Axis) : Integrable (fun x => partialD (q.val i j) i x * Y j x) :=
    ((partialD_smooth (m := 0) ((q.val i j).smooth 1) i).continuous.mul
      (hY j).continuous).integrable_of_hasCompactSupport ((hq i j).fderiv_apply ℝ (axis i)).mul_right
  have he (j : Axis) : (∫ x, ∑ i, partialD (Y j) i x * q.val i j x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hLeft i j)]
    have h (i : Axis) : (∫ x, partialD (Y j) i x * q.val i j x) =
        -(∫ x, partialD (q.val i j) i x * Y j x) := by
      simpa only [mul_comm (partialD (Y j) i _)] using
        classical_test_ibp ((hY j).of_le (by norm_num)) ((q.val i j).smooth 2) (hq i j) i
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_neg_distrib,
      ← integral_finsetSum _ (fun i _ => hRight i j)]
    have hz (x : Space3) : (∑ i, partialD (q.val i j) i x * Y j x) = 0 := by
      rw [← Finset.sum_mul, (tt_spec q).2.2, zero_mul]
    simp [hz]
  simp_rw [tt_pair_pointwise, integral_const_mul, gradientPair, integral_finsetSum _
    (fun j _ => integrable_finsetSum _ (fun i _ => hLeft i j)), he, Finset.sum_const_zero, mul_zero]

private theorem spatial_partial_joint_at {I : Set ℝ} (hI : IsOpen I) {Y : ℝ → Function3}
    (hY : ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × Space3 => Y p.1 p.2) (I ×ˢ Set.univ))
    (k : Axis) {t : ℝ} (ht : t ∈ I) (x : Space3) :
    ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × Space3 => partialD (Y p.1) k p.2) (t,x) := by
  let F (p : ℝ × Space3) := Y p.1 p.2
  have hOpen : IsOpen (I ×ˢ (Set.univ : Set Space3)) := hI.prod isOpen_univ
  have he (p : ℝ × Space3) (hp : p ∈ I ×ˢ (Set.univ : Set Space3)) :
      partialD (Y p.1) k p.2 = (fderiv ℝ F p) (spatialInclusion (axis k)) := by
    have hYp := hY.contDiffAt (hOpen.mem_nhds hp)
    have hin : HasFDerivAt (fun x : Space3 => (p.1,x)) spatialInclusion p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact congrFun (congrArg (fun L : Space3 →L[ℝ] ℝ => ⇑L)
      ((hYp.differentiableAt (by norm_num)).hasFDerivAt.comp p.2 hin).fderiv) (axis k)
  have hh := hOpen.mem_nhds (show (t,x) ∈ I ×ˢ (Set.univ : Set Space3) from ⟨ht, trivial⟩)
  have hC : ContDiffAt ℝ (1 : ℕ) (fun p => fderiv ℝ F p (spatialInclusion (axis k))) (t,x) :=
    ((hY.contDiffAt hh).fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiffAt_const
  exact hC.congr_of_eventuallyEq (Filter.Eventually.mono hh fun p hp => he p hp)

/-- The canonical free tensor momentum in the literal `slab` reads the
actual Hamiltonian generator against every compact physical TT test. -/
theorem radial_slab_tensor_momentum_test {I : Set ℝ} {y f : ℝ → Amp} {d : ℝ}
    {solve : Solver} (hI : IsOpen I) (h : slab I y d f solve)
    {t : ℝ} (ht : t ∈ I) (q : TT) (hq : ∀ i j, HasCompactSupport ⇑(q.val i j)) :
    let a := solve t (f t)
    let X := generator units (Energy.data (f t)) (Energy.potentials a) (1 + a.2.1) a.2.2
    HasDerivAt (fun s => ∫ x, ∑ i, ∑ j, q.val i j x * velocity (f s) (tt i j) x)
      (∫ x, ∑ i, ∑ j, q.val i j x * (units.kappa * (X x).momentum i j)) t := by
  dsimp only
  let a (s : ℝ) := solve s (f s)
  let M (s : ℝ) := (Energy.data (f s)).momentum units (Energy.potentials (a s))
  let X (x : Space3) := generator units (Energy.data (f t)) (Energy.potentials (a t))
    (1 + (a t).2.1) (a t).2.2 x
  let F (p : ℝ × Space3) := ∑ i, ∑ j, q.val i j p.2 * (units.kappa * M (t+p.1) p.2 i j)
  let K := ⋃ ij : Axis × Axis, tsupport ⇑(q.val ij.1 ij.2)
  have hK : IsCompact K := isCompact_iUnion fun ij => hq ij.1 ij.2
  have hY (j : Axis) : ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × Space3 => (a p.1).1.2 j p.2)
      (I ×ˢ Set.univ) := by
    obtain ⟨i, hi⟩ := coordinateSlot_surjective (false, some j)
    simpa only [← auxiliarySlot_coordinateSlot, hi, auxiliarySlot, a] using (h.1 2).2.1 i.val
  have hMom (s : ℝ) (hs : s ∈ I) (x : Space3) (i j : Axis) :
      ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × Space3 => M p.1 p.2 i j) (s,x) := by
    have hh := (hI.prod (isOpen_univ : IsOpen (Set.univ : Set Space3))).mem_nhds
      (show (s,x) ∈ I ×ˢ (Set.univ : Set Space3) from ⟨hs,trivial⟩)
    have hp := ((h.1 1).2.2 (tt i j)).2.contDiffAt hh
    simp only [M, Fields.momentum, Energy.data, Energy.potentials, Matrix.of_apply]
    exact (((hp.div_const units.kappa).add (spatial_partial_joint_at hI (Y := fun t => (a t).1.2 j) (hY j) i hs x)).add
      (spatial_partial_joint_at hI (Y := fun t => (a t).1.2 i) (hY i) j hs x)).sub (contDiffAt_const.mul
        (ContDiffAt.sum fun k _ => spatial_partial_joint_at hI (Y := fun t => (a t).1.2 k) (hY k) k hs x))
  have hTime : ∀ᶠ r : ℝ in 𝓝 0, t+r ∈ I :=
    (continuous_const.add continuous_id).continuousAt.eventually (hI.mem_nhds (by simpa using ht))
  have hF : ∀ᶠ r : ℝ in 𝓝 0, ∀ x, ContDiffAt ℝ (1 : ℕ) F (r,x) := by
    filter_upwards [hTime] with r hr x
    have hShift : ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × Space3 => (t+p.1,p.2)) (r,x) :=
      (contDiff_const.add contDiff_fst).contDiffAt.prodMk contDiff_snd.contDiffAt
    have hComp (i j : Axis) : ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × Space3 => M (t+p.1) p.2 i j) (r,x) := by
      change ContDiffAt ℝ (1 : ℕ) ((fun p : ℝ × Space3 => M p.1 p.2 i j) ∘
        (fun p : ℝ × Space3 => (t + p.1, p.2))) (r,x)
      exact (hMom (t+r) hr x i j).comp (r,x) hShift
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (((q.val i j).smooth 1).comp contDiff_snd).contDiffAt.mul (contDiffAt_const.mul (hComp i j))
  have hOutside (r : ℝ) (x : Space3) (hx : x ∉ K) : F (r,x) = 0 := by
    have hq0 (i j : Axis) : q.val i j x = 0 := Function.notMem_support.mp
      fun hmem => hx (mem_iUnion.mpr ⟨(i,j), subset_closure hmem⟩)
    simp [F, hq0]
  have hD (x : Space3) : HasDerivAt (fun r => F (r,x))
      (∑ i, ∑ j, q.val i j x * (units.kappa * (X x).momentum i j)) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
    have hm : HasDerivAt (fun s => M s x i j) ((X x).momentum i j) t :=
      (((h.2 t ht).2.2.2 x).1.1 i j).2
    have hm' : HasDerivAt (fun s => M s x i j) ((X x).momentum i j) (t + 0) := by simpa using hm
    exact ((hm'.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add t)).const_mul
      units.kappa).const_mul (q.val i j x) |>.congr_deriv (by ring)
  have hInt := integral_joint_derivative hK hF hOutside hD
  have hAfter : HasDerivAt (fun s => ∫ x, ∑ i, ∑ j, q.val i j x * (units.kappa * M s x i j))
      (∫ x, ∑ i, ∑ j, q.val i j x * (units.kappa * (X x).momentum i j)) t := by
    have hInt' : HasDerivAt (fun r => ∫ x, F (r,x))
        (∫ x, ∑ i, ∑ j, q.val i j x * (units.kappa * (X x).momentum i j)) (t - t) := by
      simpa using hInt
    apply (hInt'.comp_sub_const t t).congr_of_eventuallyEq
    exact .of_forall fun s => by
      dsimp only [F]
      rw [show t + (s - t) = s by ring]
  apply hAfter.congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds ht] with s hs
  let Y := (a s).1.2
  have hYs (j : Axis) := (((h.2 s hs).2.1).regular _ (auxiliarySlot_mem (a s) (false, some j))).1 2
  have hSplit (x : Space3) : (∑ i, ∑ j, q.val i j x * (units.kappa * M s x i j)) =
      (∑ i, ∑ j, q.val i j x * velocity (f s) (tt i j) x) +
        units.kappa * ∑ i, ∑ j, q.val i j x * longitudinal Y i j x := by
    simp only [M, Fields.momentum, Energy.data, Energy.potentials, Matrix.of_apply,
      longitudinal, divergence, Y, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp [(kappa_pos units).ne']
    ring
  have hIntFree : Integrable (fun x => ∑ i, ∑ j, q.val i j x * velocity (f s) (tt i j) x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((q.val i j).continuous.mul (velocity_smooth_order (h.2 s hs).1.1 (tt i j) 0).continuous)
        |>.integrable_of_hasCompactSupport (hq i j).mul_right
  have hIntLong : Integrable (fun x => ∑ i, ∑ j, q.val i j x * longitudinal Y i j x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((q.val i j).continuous.mul (longitudinal_diff hYs i j).continuous)
        |>.integrable_of_hasCompactSupport (hq i j).mul_right
  have hYs' (j : Axis) : ContDiff ℝ 2 (Y j) := by exact_mod_cast hYs j
  simp_rw [hSplit]
  rw [integral_add hIntFree (hIntLong.const_mul _), integral_const_mul,
    compact_tt_longitudinal_zero q hq hYs', mul_zero, add_zero]

end QG.Scalar.Geometry.Dirichlet
