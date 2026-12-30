import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The disjoint dyadic shells give a complete real orthonormal white basis.
The momentum origin has zero Lebesgue measure. -/

noncomputable section

open Set Submodule Filter MeasureTheory Function
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private whiteVal whiteVal_zero from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph
open private whiteCut whiteCut_val whiteCut_supported whiteCut_pair whiteSupport_linear
  whiteSupport_closed whiteDyadic_even whiteDyadic_disjoint from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts

private abbrev whiteDyadicSubspace (j : ℤ) : Submodule ℝ realFrameSpace :=
  whiteSupport_linear (whiteDyadicBand j)

private instance (j : ℤ) : InnerProductSpace ℝ (whiteDyadicSubspace j) :=
  (whiteDyadicSubspace j).innerProductSpace

private instance (j : ℤ) : CompleteSpace (whiteDyadicSubspace j) :=
  (whiteSupport_closed _ (measurableSet_whiteDyadicBand j) (whiteDyadic_even j)).completeSpace_coe

private theorem disjoint_white_inner {s t : Set Space3} (hst : Disjoint s t)
    {u v : realFrameSpace} (hu : WhiteSupported s u) (hv : WhiteSupported t v) : ⟪u, v⟫_ℝ = 0 := by
  rw [realFrame_inner_rep]
  have hz : pairAmp (frameRep u) (frameRep v) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hu, hv] with p hp hq
    by_cases hm : p ∈ s
    · have hzero := hq (fun h => Set.disjoint_left.mp hst hm h)
      simp only [frameRep, hzero, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
    · simp only [frameRep, hp hm, PiLp.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
  simp [hz]

private theorem dyadic_cut_separates (u : realFrameSpace)
    (h : ∀ j, whiteCut (whiteDyadicBand j) (measurableSet_whiteDyadicBand j) (whiteDyadic_even j) u = 0) :
    u = 0 := by
  apply Subtype.ext
  apply Lp.ext
  have hz (j : ℤ) : (whiteDyadicBand j).indicator (whiteVal u) =ᵐ[volume] 0 := by
    have hcut := whiteCut_val (whiteDyadicBand j) (measurableSet_whiteDyadicBand j) (whiteDyadic_even j) u
    rw [h j] at hcut
    exact hcut.symm.trans whiteVal_zero
  have hall := ae_all_iff.mpr hz
  have hp : ∀ᵐ p : Space3 ∂volume, p ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hall, hp, whiteVal_zero] with p hcut hn hzero
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hn) (show (1 : ℝ) < 2 by norm_num)
  have he := hcut j
  rw [Set.indicator_of_mem (show p ∈ whiteDyadicBand j from hj)] at he
  exact he.trans hzero.symm

private theorem countable_white_orthonormal {ι : Type*} {e : ι → realFrameSpace}
    (he : Orthonormal ℝ e) : Countable ι := by
  have h : Pairwise (fun i j => Disjoint (Metric.ball (e i) (1 / 2)) (Metric.ball (e j) (1 / 2))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hsq : ‖e i - e j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, he.2 hij, he.1, he.1]
      norm_num
    rw [dist_eq_norm]
    by_contra! hsmall
    nlinarith [norm_nonneg (e i - e j), mul_nonneg (norm_nonneg (e i - e j)) (sub_nonneg.mpr hsmall.le)]
  exact h.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))

set_option maxHeartbeats 1000000 in
/-- A countable orthonormal white basis whose every mode is supported in
one signed dyadic physical momentum band. -/
theorem exists_dyadicWhiteBasis :
    ∃ (b : WhiteBasis) (band : ℕ → ℤ), ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i) := by
  classical
  choose S B _ using fun j : ℤ => exists_hilbertBasis ℝ (whiteDyadicSubspace j)
  let ι := Σ j : ℤ, S j
  let e (i : ι) : realFrameSpace := (B i.1 i.2).val
  have hs (i : ι) : WhiteSupported (whiteDyadicBand i.1) (e i) := (B i.1 i.2).property
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst j
      have h := (orthonormal_iff_ite.mp (B i).orthonormal) x y
      change ⟪((B i x).val : realFrameSpace), (B i y).val⟫_ℝ =
        (if (⟨i, x⟩ : ι) = ⟨i, y⟩ then 1 else 0)
      rw [← Submodule.coe_inner (whiteDyadicSubspace i)]
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h
    · rw [ite_eq_right (fun h => hij (congrArg Sigma.fst h))]
      exact disjoint_white_inner (whiteDyadic_disjoint hij) (hs ⟨i, x⟩) (hs ⟨j, y⟩)
  have htotal : (span ℝ (range e))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    apply dyadic_cut_separates u
    intro j
    let cut := whiteCut (whiteDyadicBand j) (measurableSet_whiteDyadicBand j) (whiteDyadic_even j)
    let q : whiteDyadicSubspace j :=
      ⟨cut u, whiteCut_supported _ (measurableSet_whiteDyadicBand j) (whiteDyadic_even j) u⟩
    have hq : q = 0 := by
      apply (B j).repr.injective
      apply lp.ext
      funext x
      have hzero : ((B j).repr 0 : lp (fun _ : S j => ℝ) 2) = 0 := (B j).repr.map_zero
      have hInner : ⟪e ⟨j, x⟩, u⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (subset_span (mem_range_self (⟨j, x⟩ : ι))) hu
      calc
        (B j).repr q x = ⟪B j x, q⟫_ℝ := (B j).repr_apply_apply q x
        _ = ⟪e ⟨j, x⟩, cut u⟫_ℝ := Submodule.coe_inner (whiteDyadicSubspace j) _ _
        _ = 0 := (whiteCut_pair (measurableSet_whiteDyadicBand j) (whiteDyadic_even j)
          (hs ⟨j, x⟩) u).trans hInner
        _ = (B j).repr 0 x := (congrFun (congrArg (fun y : lp (fun _ : S j => ℝ) 2 =>
          (y : S j → ℝ)) hzero) x).symm
    exact congrArg Subtype.val hq
  let : Countable ι := countable_white_orthonormal he
  have hInf : Infinite ι := by
    by_contra h
    let : Finite ι := not_infinite_iff_finite.mp h
    have hfin : (range e).Finite := finite_range e
    let : FiniteDimensional ℝ (span ℝ (range e)) := FiniteDimensional.span_of_finite _ hfin
    let H : HilbertBasis ι ℝ realFrameSpace := HilbertBasis.mkOfOrthogonalEqBot he htotal
    have hH : (H : ι → realFrameSpace) = e := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
    have hcl := H.dense_span
    rw [hH] at hcl
    have htop (x : realFrameSpace) : x ∈ span ℝ (range e) := by
      have hx : x ∈ (span ℝ (range e)).topologicalClosure := hcl.symm ▸ Submodule.mem_top
      exact (span ℝ (range e)).closed_of_finiteDimensional.closure_subset hx
    have : Finite (range e) := hfin
    let : Finite ℕ := LinearIndependent.finite_of_le_span_finite
      whiteBasis whiteBasis.orthonormal.linearIndependent (range e)
      (fun {x} _ => htop x)
    exact not_finite ℕ
  let : Infinite ι := hInf
  let T : ℕ ≃ ι := nonempty_equiv_of_countable.some
  have hr : range (e ∘ T) = range e := by rw [range_comp, T.range_eq_univ, image_univ]
  have hTb : Orthonormal ℝ (e ∘ T) := he.comp T T.injective
  let b := HilbertBasis.mkOfOrthogonalEqBot hTb (hr ▸ htotal)
  refine ⟨b, fun i => (T i).1, fun i => ?_⟩
  have hb : (b : ℕ → realFrameSpace) = e ∘ T := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  rw [show b i = e (T i) from congrFun hb i]
  exact hs (T i)

end QG.Scalar.Laboratory
