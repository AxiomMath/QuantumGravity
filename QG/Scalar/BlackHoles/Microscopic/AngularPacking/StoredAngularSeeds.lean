import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerCutoff
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFrame
import Mathlib.Analysis.Analytic.Uniqueness

/-! Generic regular ordered triples are available inside every nonempty
open stored cut, in the actual Cartesian six- and seven-particle shells. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BindingRanges
open scoped Classical ContDiff Matrix Topology

namespace QG.Scalar.Microscopic.StoredAngularSeeds

open PhysicalPolygonFrame (columns)
open StoredPolygonCoordinates StoredAngularFrame
open private axis_norm axis_coords from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

variable {n : ℕ}

private theorem dense_nonzero_of_analytic {f : Shell n → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hne : ∃ y, f y ≠ 0) :
    Dense {y | f y ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro V hV hVne
  by_contra! hbad
  obtain ⟨y, hy⟩ := hVne
  have hz : f =ᶠ[𝓝 y] 0 := by
    filter_upwards [hV.mem_nhds hy] with k hk
    by_contra h
    have he : k ∈ V ∩ {y | f y ≠ 0} := ⟨hk, h⟩
    rw [hbad] at he
    exact he
  obtain ⟨k, hk⟩ := hne
  exact hk (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ y) hz (mem_univ k))

private theorem coordinate_analytic (i : Fin n) (j : Fin 3) (y : Shell n) :
    AnalyticAt ℝ (fun k : Shell n => centred k i j) y := by
  have h (i : Fin n) : AnalyticAt ℝ (fun k : Shell n => k i j) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
      (ContinuousLinearMap.proj i : Shell n →L[ℝ] Space3)).analyticAt y
  have he : (fun k : Shell n => centred k i j) =
      fun k => k i j - (n : ℝ)⁻¹ * ∑ l, k l j := by
    funext k
    change k i j - (n : ℝ)⁻¹ * (∑ l, k l) j = _
    rw [show (∑ l, k l) j = ∑ l, k l j from map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) _ _]
  rw [he]
  have hs : AnalyticAt ℝ (fun k : Shell n => ∑ l, k l j) y := by
    exact Finset.analyticAt_fun_sum Finset.univ (fun l _ => h l)
  exact (h i).sub (analyticAt_const.mul hs)

private theorem norm_sq_analytic (i : Fin n) (y : Shell n) :
    AnalyticAt ℝ (fun k : Shell n => ‖centred k i‖^2) y := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.analyticAt_fun_sum Finset.univ (fun j _ => (coordinate_analytic i j y).pow 2)

private theorem centred_of_sum_zero {k : Shell n} (h : ∑ i, k i = 0) : centred k = k := by
  funext i
  simp only [centred, h, smul_zero, sub_zero]

private theorem length_nonzero_somewhere (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ k : Shell n, ‖centred k i‖^2 - ‖centred k j‖^2 ≠ 0 := by
  have hcard : ({i,j} : Finset (Fin n)).card < Fintype.card (Fin n) := by simp [hij]; omega
  obtain ⟨l, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i,j} : Finset (Fin n))) (t := Finset.univ) (by simpa using hcard)
  have hli : l ≠ i := fun he => hl.2 (by simp [he])
  have hlj : l ≠ j := fun he => hl.2 (by simp [he])
  let k : Shell n := Pi.single i (axis 0) - Pi.single l (axis 0)
  have he : ∑ r, k r = 0 := by simp [k, Finset.sum_sub_distrib]
  refine ⟨k, ?_⟩
  rw [centred_of_sum_zero he]
  simp [k, hli, hlj, hij, axis_norm]

private def head (hn : 4 ≤ n) (i : Fin 3) : Fin n := Fin.castLE (by omega) i

private theorem head_inj (hn : 4 ≤ n) : Function.Injective (head hn) :=
  Fin.castLE_injective (by omega)

private def triple (hn : 4 ≤ n) (k : Shell n) : ℝ :=
  (columns (fun i => centred k (head hn i))).det

private theorem triple_analytic (hn : 4 ≤ n) : AnalyticOnNhd ℝ (triple hn) univ := by
  intro y _
  let h (i j : Fin 3) := coordinate_analytic (head hn i) j y
  change AnalyticAt ℝ (fun k : Shell n => (columns (fun i => centred k (head hn i))).det) y
  simp only [Matrix.det_fin_three, columns]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub
    (((h 0 0).mul (h 2 1)).mul (h 1 2))).sub
    (((h 1 0).mul (h 0 1)).mul (h 2 2))).add
    (((h 1 0).mul (h 2 1)).mul (h 0 2))).add
    (((h 2 0).mul (h 0 1)).mul (h 1 2)) |>.sub
    (((h 2 0).mul (h 1 1)).mul (h 0 2))

private theorem triple_nonzero_somewhere (hn : 4 ≤ n) : ∃ k : Shell n, triple hn k ≠ 0 := by
  let l : Fin n := ⟨3, by omega⟩
  have hli (i : Fin 3) : l ≠ head hn i := by
    intro h
    have he := congrArg Fin.val h
    change 3 = i.val at he
    omega
  let v : Shell n := ∑ i : Fin 3, Pi.single (head hn i) (axis i)
  let k := v - Pi.single l (∑ i : Fin 3, axis i)
  have hs : ∑ r, k r = 0 := by
    simp only [k, Pi.sub_apply, Finset.sum_sub_distrib, v, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp
  have hv (i : Fin 3) : k (head hn i) = axis i := by
    simp only [k, Pi.sub_apply, v, Finset.sum_apply, Pi.single_eq_of_ne (hli i).symm, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      exact Pi.single_eq_of_ne ((head_inj hn).ne hij.symm) _
    · simp
  refine ⟨k, ?_⟩
  rw [triple, centred_of_sum_zero hs]
  simp_rw [hv]
  have hm : columns axis = 1 := by
    ext i j
    simp [columns, axis_coords, Matrix.one_apply, eq_comm]
  rw [hm, Matrix.det_one]
  exact one_ne_zero

private theorem dense_finite_inter {α ι : Type*} [TopologicalSpace α] (A : ι → Set α)
    (hA : ∀ i, IsOpen (A i)) (hd : ∀ i, Dense (A i)) (S : Finset ι) :
    Dense (⋂ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.set_biInter_insert]
    exact (hd i).inter_of_isOpen_left ih (hA i)

/-- Every nonempty open Cartesian cut contains a tuple with distinct
centred lengths and three linearly independent centred legs. -/
theorem exists_generic (hn : 4 ≤ n) {V : Set (Shell n)} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ k ∈ V, (∀ i j, i ≠ j → ‖centred k i‖^2 ≠ ‖centred k j‖^2) ∧
      (columns (fun i => centred k (head hn i))).det ≠ 0 := by
  let A (p : Fin n × Fin n) := {k : Shell n | p.1 ≠ p.2 →
    ‖centred k p.1‖^2 - ‖centred k p.2‖^2 ≠ 0}
  have ha (p : Fin n × Fin n) : AnalyticOnNhd ℝ
      (fun k : Shell n => ‖centred k p.1‖^2-‖centred k p.2‖^2) univ :=
    fun k _ => (norm_sq_analytic p.1 k).sub (norm_sq_analytic p.2 k)
  have ho (p : Fin n × Fin n) : IsOpen (A p) := by
    by_cases hp : p.1 = p.2
    · simp [A, hp]
    · have hc : Continuous (fun k : Shell n => ‖centred k p.1‖^2 - ‖centred k p.2‖^2) :=
        continuous_iff_continuousAt.mpr fun k => (ha p k (mem_univ k)).continuousAt
      simpa [A, hp] using isOpen_ne_fun hc continuous_const
  have hd (p : Fin n × Fin n) : Dense (A p) := by
    by_cases hp : p.1 = p.2
    · simp [A, hp]
    · simpa [A, hp] using
        dense_nonzero_of_analytic (ha p) (length_nonzero_somewhere hn hp)
  have hD := dense_finite_inter A ho hd Finset.univ
  have hT := dense_nonzero_of_analytic (triple_analytic hn) (triple_nonzero_somewhere hn)
  have hc : Continuous (triple hn) := continuous_iff_continuousAt.mpr fun k =>
    (triple_analytic hn k (mem_univ k)).continuousAt
  have hO := isOpen_ne_fun hc (continuous_const (y := (0 : ℝ)))
  obtain ⟨k, hkV, hk⟩ := dense_iff_inter_open.mp (hD.inter_of_isOpen_right hT hO) V hV hne
  refine ⟨k, hkV, fun i j hij he => ?_, hk.2⟩
  have h := mem_iInter.mp hk.1 (i,j)
  exact (mem_iInter.mp h (Finset.mem_univ (i,j))) hij (sub_eq_zero.mpr he)

/-- A nonempty open cut contains a shape for which three smooth radial
selectors recover a linearly independent ordered triple. -/
theorem exists_oriented (hn : 4 ≤ n) {V : Set (Shell n)} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ k ∈ V, ∃ W : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (W i)) ∧
      orientation W (shape k) ≠ 0 := by
  obtain ⟨k, hk, hlength, hdet⟩ := exists_generic hn hV hne
  let q : ℝ := ∑ i, ‖centred k i‖
  have hq : q ≠ 0 := by
    intro h
    have hz (i : Fin n) : ‖centred k i‖ = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ => norm_nonneg (centred k j)) (Finset.mem_univ i)).trans_eq h)
      (norm_nonneg _)
    exact hlength (head hn 0) (head hn 1) ((head_inj hn).ne (by decide))
      (by rw [hz, hz])
  let a (j : Fin n) := ‖shape k j‖^2
  have ha {i j : Fin n} (hij : i ≠ j) : a i ≠ a j := by
    intro h
    have hform (i : Fin n) : a i = ‖q⁻¹‖^2 * ‖centred k i‖^2 := by
      change ‖q⁻¹ • centred k i‖^2 = _
      rw [norm_smul, mul_pow]
    rw [hform, hform] at h
    exact hlength i j hij (mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (inv_ne_zero hq))) h)
  let W (i : Fin 3) (r : ℝ) := ∏ j ∈ Finset.univ.erase (head hn i),
    (r - a j) / (a (head hn i) - a j)
  have hW (i : Fin 3) : ContDiff ℝ ∞ (W i) := by
    exact contDiff_prod fun j _ => (contDiff_id.sub contDiff_const).div_const _
  have hWi (i : Fin 3) : W i (a (head hn i)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    exact div_self (sub_ne_zero.mpr (ha (Finset.ne_of_mem_erase hj).symm))
  have hWj (i : Fin 3) {j : Fin n} (hj : j ≠ head hn i) : W i (a j) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (by simp)
  have hselect : StoredAngularFrame.selected W (shape k) = fun i => shape k (head hn i) := by
    funext i
    unfold StoredAngularFrame.selected
    rw [Finset.sum_eq_single (head hn i)]
    · exact by rw [show ‖shape k (head hn i)‖^2 = a (head hn i) from rfl, hWi, one_smul]
    · intro j _ hj
      exact by rw [show ‖shape k j‖^2 = a j from rfl, hWj i hj, zero_smul]
    · simp
  refine ⟨k, hk, W, hW, ?_⟩
  rw [orientation, hselect]
  have hscale : columns (fun i => shape k (head hn i)) =
      q⁻¹ • columns (fun i => centred k (head hn i)) := rfl
  rw [hscale, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hq)) hdet

end QG.Scalar.Microscopic.StoredAngularSeeds
