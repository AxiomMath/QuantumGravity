import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains

/-! Fixed-annulus legs of either spin miss every table row when the total
occupation is large. This test uses the row's own count cap and allows
additional scalar quanta produced by the second-kick shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH

private theorem returnMarker_upper {a h : ℝ} (ha : 1 ≤ a) (copy : Bool)
    (hm : Body.marker a copy h ≠ 0) : h ≤ (31/20 : ℝ)*a^(-1/2 : ℝ) := by
  have ha₀ : 0 < a := by linarith
  have harg : |20*a^(3/4 : ℝ) * (h-a^(-1/2 : ℝ) -
      if copy then a^(-3/4 : ℝ)/2 else 0)| < 1 := by
    by_contra! hh
    apply hm
    rw [Body.marker, baseBump, ite_eq_right (not_lt_of_ge hh)]
  have hp : 0 < 20*a^(3/4 : ℝ) := by positivity
  have hε : (20*a^(3/4 : ℝ))⁻¹ ≤ a^(-1/2 : ℝ)/20 := by
    rw [mul_inv, ← Real.rpow_neg ha₀.le, show -(3/4 : ℝ) = -3/4 by ring, div_eq_mul_inv,
      mul_comm (20:ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ha (by norm_num)) (by positivity)
  have hshift : (if copy then a^(-3/4 : ℝ)/2 else 0) ≤ a^(-1/2 : ℝ)/2 := by
    split
    · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))
        (by norm_num)
    · positivity
  have hb : h-a^(-1/2 : ℝ) - (if copy then a^(-3/4 : ℝ)/2 else 0) <
      (20*a^(3/4 : ℝ))⁻¹ := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    rw [inv_mul_cancel₀ hp.ne', mul_comm]
    exact (abs_lt.mp harg).2
  linarith

private theorem returnSmallFrequencies {δ e : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ a ≥ A, a^(-1/4 : ℝ) < δ ∧
      (31/30 : ℝ)*a^(-3/5 : ℝ) < δ ∧ (31/20 : ℝ)*a^(-1/2 : ℝ) < δ ∧ e < a/25 := by
  have h₁ := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4 : ℝ))).eventually_lt_const hδ
  have h₂ := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (3/5 : ℝ))).const_mul (31/30 : ℝ))
  have h₃ := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).const_mul (31/20 : ℝ))
  rw [mul_zero] at h₂ h₃
  have h₄ : ∀ᶠ a : ℝ in atTop, e < a/25 :=
    (eventually_gt_atTop (25*e)).mono fun a ha => by linarith
  have he : ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧ a^(-1/4 : ℝ) < δ ∧
      (31/30 : ℝ)*a^(-3/5 : ℝ) < δ ∧ (31/20 : ℝ)*a^(-1/2 : ℝ) < δ ∧ e < a/25 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), h₁, h₂.eventually_lt_const hδ,
      h₃.eventually_lt_const hδ, h₄] with a ha h1 h2 h3 h4
    exact ⟨ha, by simpa only [neg_div] using h1, by simpa only [neg_div] using h2,
      by simpa only [neg_div] using h3, h4⟩
  obtain ⟨A,hA⟩ := eventually_atTop.mp he
  exact ⟨A,(hA A le_rfl).1,fun a ha => (hA a ha).2⟩

/-- Once the total occupation is sufficiently large, an annular leg of
either spin is excluded by both copies and both hard/soft families of
the table section. -/
theorem sharpReturn_annularTable_section_zero {c : Constants} {x : Realized c}
    {b : Radius} (p : Body.Calibration b) {δ e : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ {n : ℕ}, N ≤ (n:ℝ)+3 → ∀ {a : ℝ}, 1 ≤ a →
      ∀ (copy hard : Bool) (U : Set ℝ) (g : Space3 → Sector n)
        (k : Shell (n+3)) (σ : Spins (n+3)),
        (∃ j, δ ≤ frequency c (k j) ∧ frequency c (k j) ≤ e) →
        Body.sectionWave p x a copy hard U g k σ = 0 := by
  obtain ⟨A,hA,hsmall⟩ := returnSmallFrequencies (e := e) hδ
  refine ⟨A^5,fun {n} hn {a} ha copy hard U g k σ ⟨j,hj₀,hj₁⟩ => ?_⟩
  unfold Body.sectionWave
  apply Finset.sum_eq_zero
  intro τ _
  dsimp only
  let y := fun i : Fin 3 => τ (Fin.natAdd n i)
  let z := fun i : Fin n => τ (Fin.castAdd 3 i)
  let q := c.length • ∑ i, k (y i)
  by_cases h : (∀ i, σ (y i) = sc) ∧ Body.row p c a copy hard q (k ∘ z) (σ ∘ z) ∧
      Body.price p c a hard (k ∘ z) ∈ U
  · rw [ite_eq_left h]
    have hcount : (n:ℝ)+3 ≤ a^5 := h.2.1.2.1
    have haA : A ≤ a := (pow_le_pow_iff_left₀ (by linarith) (by linarith)
      (by decide : (5:ℕ) ≠ 0)).mp (hn.trans hcount)
    obtain ⟨hfill,hsecondary,hmarker,hhard⟩ := hsmall a haA
    have hz (i : Fin n) (hi : z i = j) : False := by
      have hc := h.2.1.2.2.2.2.1 i
      simp only [Function.comp_apply,hi] at hc
      rcases hc with hlo | hmid | ⟨_,hh | hsec⟩
      · exact hj₀.not_gt
          ((hlo.2.trans (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))).trans_lt hfill)
      · exact hj₀.not_gt (hmid.2.trans_lt hfill)
      · exact (hj₁.trans_lt hhard).not_ge hh.1.le
      · have he := (abs_le.mp hsec.2).2
        linarith
    have hzero (i : Fin (n+3)) (hi : τ i = j) :
        (∏ l : Fin 3, Body.marker a copy (frequency c (k (y l)))) = 0 := by
      refine Fin.addCases (fun l he => (hz l he).elim) (fun l he => ?_) i hi
      have hm : Body.marker a copy (frequency c (k (y l))) = 0 := by
        by_contra hnz
        have hout := returnMarker_upper ha copy hnz
        have he' : y l = j := he
        rw [he'] at hout
        exact hj₀.not_gt (hout.trans_lt hmarker)
      exact Finset.prod_eq_zero (Finset.mem_univ l) hm
    rw [hzero (τ.symm j) (τ.apply_symm_apply j),Complex.ofReal_zero,zero_mul]
  · rw [ite_eq_right h]

/-- Both assigned table projections annihilate every sufficiently
large-occupation packet supported on a fixed positive annulus, regardless
of the spin in that annulus. -/
theorem sharpReturn_annularTable_annihilation {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p) {δ e : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ {v : x.H.E},
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
        N ≤ (n:ℝ) ∧ ∃ j, δ ≤ frequency c (k j) ∧ frequency c (k j) ≤ e) →
      ∀ copy : Bool, M.P copy v = 0 := by
  obtain ⟨N,hN⟩ := sharpReturn_annularTable_section_zero (x := x) p (e := e) hδ
  refine ⟨N, fun {v} hv copy => ?_⟩
  let J := innerSL ℂ v
  let G := {u : x.H.E | ∃ m ≥ M.first, ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ k, k ≠ n+3 → x.F.wave k u =ᵐ[volume] 0) ∧
    x.F.wave (n+3) u =ᵐ[volume] Body.sectionWave p x ((m:ℝ)^4) copy hard univ g}
  have hG : G ⊆ J.ker := by
    rintro u ⟨m,hm,n,g,hard,hz,hw⟩
    change ⟪v,u⟫_ℂ = 0
    let S : QG.Boson.Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
    rw [sector_only_pairing S hz]
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [hv (n+3),hw] with k hk hu
    apply Finset.sum_eq_zero
    intro σ _
    change conj (x.F.wave (n+3) v k σ) * x.F.wave (n+3) u k σ = 0
    by_cases he : x.F.wave (n+3) v k σ = 0
    · simp [he]
    · obtain ⟨hn, hj⟩ := hk σ he
      have ha : 1 ≤ (m:ℝ)^4 :=
        one_le_pow₀ (by exact_mod_cast (Nat.le_of_lt (M.large.trans_le hm)))
      have hn' : N ≤ (n:ℝ)+3 := by simpa only [Nat.cast_add,Nat.cast_ofNat] using hn
      rw [congrFun hu σ,hN hn' ha copy hard univ g k σ hj,mul_zero]
  have hspan : Body.spanAt p x M.first copy univ ⊆ J.ker :=
    closure_minimal (Submodule.span_le.mpr hG) J.isClosed_ker
  apply projection_annihilates_of_inner (M.rows copy).1
  apply hspan
  rw [← (M.rows copy).2]
  exact ⟨v,rfl⟩

end QG.Scalar.Fields
