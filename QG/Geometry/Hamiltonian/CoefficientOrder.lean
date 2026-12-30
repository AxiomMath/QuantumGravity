import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! Dependence of a composite Taylor coefficient on lower-order input coefficients. -/

noncomputable section
open scoped ContDiff

namespace QG.Geometry

private theorem partSize_lt_of_length_ne_one {j : ℕ} (c : OrderedFinpartition j)
    (hc : c.length ≠ 1) (i : Fin c.length) : c.partSize i < j := by
  classical
  have hlength : 2 ≤ c.length := by
    have hi := i.isLt
    omega
  let : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr hlength
  obtain ⟨k, hk⟩ := exists_ne i
  have hle : c.partSize k ≤ ∑ a ∈ Finset.univ.erase i, c.partSize a :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
  have hsplit := Finset.add_sum_erase Finset.univ c.partSize (Finset.mem_univ i)
  have hsum : (∑ a, c.partSize a) = j := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have hpos := c.partSize_pos k
  omega

theorem iteratedDeriv_comp_lower {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E → F} {u v : ℝ → E} {j : ℕ} (ha : AnalyticAt ℝ A 0)
    (hd : HasFDerivAt A (0 : E →L[ℝ] F) 0) (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (he : ∀ i < j, iteratedDeriv i u 0 = iteratedDeriv i v 0) :
    iteratedDeriv j (A ∘ u) 0 = iteratedDeriv j (A ∘ v) 0 := by
  have hAu : ContDiffAt ℝ j A (u 0) := by rw [hu0]; exact ha.contDiffAt
  have hAv : ContDiffAt ℝ j A (v 0) := by rw [hv0]; exact ha.contDiffAt
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hAu hu.contDiffAt le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hAv hv.contDiffAt le_rfl, hu0, hv0]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.length = 1
  · have hz : iteratedFDeriv ℝ c.length A 0 = 0 := by
      rw [hc]
      ext m
      simp [hd.fderiv]
    simp [hz]
  · apply congrArg (iteratedFDeriv ℝ c.length A 0)
    funext i
    exact he _ (partSize_lt_of_length_ne_one c hc i)

end QG.Geometry
