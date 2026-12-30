import QG.Scalar.Fields.Returns.Sharp.SharpReturnPhysicalPairing

/-! Unbounded graph tests from interval-wise overlaps at the actual packet
scales. Constants and output test projections may depend on the interval,
physical scale and strength. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H K : Hilbert}

/-- The strict graph-order margin absorbs a positive loss in both comparisons.
The same choice leaves the input-energy cutoff negligible at order one. -/
theorem sharpReturn_exists_graphSlack {p j : ℝ}
    (hp : 0 ≤ p) (h : p < 5*j/3) :
    ∃ ε > (0 : ℝ), 0 ≤ j-ε ∧ 0 ≤ 1-ε ∧
      p+ε < 5*(j-ε)/3 ∧ 1 < 5*(1-ε)/3 := by
  let ε := min (1/5) ((5*j-3*p)/16)
  have he : 0 < ε := lt_min (by norm_num) (by linarith)
  have h₁ : ε ≤ 1/5 := min_le_left _ _
  have hⱼ : ε ≤ (5*j-3*p)/16 := min_le_right _ _
  exact ⟨ε, he, by linarith, by linarith, by linarith, by linarith⟩

/-- A compact interval test with inverse output price (a^{-5r/3}) and
incident price (a^{p'}) violates any fixed graph ratio if (p'<5r/3).
The overlap and both graph bounds apply eventually in the same filter. -/
theorem sharpReturn_graphTest_on_interval {ι : Type*} {l : Filter ι} [NeBot l]
    (A : Spectrum H) (B : Spectrum K) (hB : B.nonnegative) {a : ι → ℝ}
    (ha : Tendsto a l atTop) {p p' r j N C D δ : ℝ}
    (hslack : p' < 5*r/3) (hN : 0 ≤ N) (hD : 0 ≤ D) (hδ : 0 < δ)
    {s : Set ℝ} (U : ℝ → Between H K) (v : ι → H.E) (f : ι → ℝ → K.E)
    (hIn : ∀ᶠ i in l, A.graphBound p (v i) (C * (a i)^p'))
    (hOut : ∀ᶠ i in l, ∀ t ∈ s, B.graphBound (-j) (f i t) (D * (a i)^(-(5*r/3))))
    (hPair : ∀ᶠ i in l, ∃ t ∈ s, δ ≤ ‖⟪f i t, U t (v i)⟫_ℂ‖) :
    ∃ t ∈ s, ∃ v u, Graph (A.power p) v u ∧ ¬ B.graphBound j (U t v) (N * ‖u‖) := by
  let k := 5*r/3-p'
  have hk : 0 < k := sub_pos.mpr hslack
  have hlarge := ((tendsto_rpow_atTop hk).comp ha).eventually_gt_atTop (D*N*C/δ)
  obtain ⟨i, hin, hout, ⟨t, ht, hpair⟩, hlarge_i, hpos⟩ :=
    (hIn.and (hOut.and (hPair.and (hlarge.and (ha.eventually (eventually_gt_atTop (0 : ℝ))))))).exists
  obtain ⟨u, hu, hun⟩ := hin
  obtain ⟨g, hg, hgn⟩ := hout t ht
  refine ⟨t, ht, v i, u, hu, ?_⟩
  rintro ⟨w, hw, hwn⟩
  have he := symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint B (-j))) hg
    ((powerInverseGraph hB j _ _).mp hw)
  have hupper : δ ≤ (D*(a i)^(-(5*r/3)))*(N*(C*(a i)^p')) := calc
    δ ≤ ‖⟪g,w⟫_ℂ‖ := by rwa [he]
    _ ≤ ‖g‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ _ := mul_le_mul hgn (hwn.trans (mul_le_mul_of_nonneg_left hun hN))
      (norm_nonneg _) (mul_nonneg hD (Real.rpow_nonneg hpos.le _))
  have hcoef : (a i)^p' * (a i)^(-(5*r/3)) * (a i)^k = 1 := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos,
      show p' + -(5*r/3) + k = 0 by dsimp [k]; ring, Real.rpow_zero]
  have hcontr := mul_le_mul_of_nonneg_right hupper (Real.rpow_nonneg hpos.le k)
  rw [show (D*(a i)^(-(5*r/3)))*(N*(C*(a i)^p'))*(a i)^k =
      D*N*C*((a i)^p' * (a i)^(-(5*r/3)) * (a i)^k) by ring, hcoef, mul_one] at hcontr
  exact (not_lt_of_ge hcontr) (((div_lt_iff₀ hδ).mp hlarge_i).trans_eq (mul_comm _ _))

/-- Tests available in every closed nondegenerate interval of an open set
give dense violations on the subtype. The row and test families can be
selected separately in each interval. -/
theorem sharpReturn_dense_graphTests_of_intervals
    (A : Spectrum H) (B : Spectrum K) {s : Set ℝ} (hs : IsOpen s)
    (U : ℝ → Between H K) (p j N : ℝ)
    (hInterval : ∀ l r : ℝ, l < r → Icc l r ⊆ s →
      ∃ t ∈ Icc l r, ∃ v u, Graph (A.power p) v u ∧ ¬ B.graphBound j (U t v) (N * ‖u‖)) :
    Dense {t : s | ∃ v u, Graph (A.power p) v u ∧ ¬ B.graphBound j (U t v) (N * ‖u‖)} := by
  apply dense_iff_inter_open.mpr
  intro V hV hVne
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.mp hV
  obtain ⟨t₀, ht₀⟩ := hVne
  have hmem : (t₀ : ℝ) ∈ s ∩ O := ⟨t₀.property, by rwa [← hpre] at ht₀⟩
  obtain ⟨l, r, _, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds ((hs.inter hO).mem_nhds hmem)
  have hi := mem_interior_iff_mem_nhds.mpr hI
  rw [interior_Icc] at hi
  obtain ⟨t, ht, v, u, hu, hbad⟩ := hInterval l r (hi.1.trans hi.2) (hsub.trans inter_subset_left)
  exact ⟨⟨t, (hsub ht).1⟩, by rw [← hpre]; exact (hsub ht).2, ⟨v, u, hu, hbad⟩⟩

end QG.Scalar.Fields
