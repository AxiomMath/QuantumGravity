import QG.Canonical.Faces

/-! Subtraction in the half-norm completion used by the marked patch. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal
open QG.ScalarModel.Null (Profile completed smoothList halfSq)

namespace QG.Scalar.Laboratory

private theorem sum_lintegral_weight_sq_sub_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : ι → ℝ} {u v : ι → α → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i)) :
    (∑' i, ∫⁻ a, ENNReal.ofReal (w i * (u i a - v i a)^2) ∂μ) ≤
      2 * (∑' i, ∫⁻ a, ENNReal.ofReal (w i * (u i a)^2) ∂μ) +
      2 * (∑' i, ∫⁻ a, ENNReal.ofReal (w i * (v i a)^2) ∂μ) := by
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  have hU : Measurable (fun a => ENNReal.ofReal (w i * (u i a)^2)) :=
    (measurable_const.mul ((hu i).pow_const 2)).ennreal_ofReal
  have hV : Measurable (fun a => ENNReal.ofReal (w i * (v i a)^2)) :=
    (measurable_const.mul ((hv i).pow_const 2)).ennreal_ofReal
  rw [← lintegral_const_mul _ hU, ← lintegral_const_mul _ hV]
  rw [← lintegral_add_left
    (show Measurable (fun a => 2 * ENNReal.ofReal (w i * (u i a)^2)) from measurable_const.mul hU)
    (fun a => 2 * ENNReal.ofReal (w i * (v i a)^2))]
  apply lintegral_mono
  intro a
  have he : (u i a - v i a)^2 ≤ 2 * (u i a)^2 + 2 * (v i a)^2 := by
    nlinarith [sq_nonneg (u i a + v i a)]
  have hA : 0 ≤ w i * (u i a)^2 := mul_nonneg (hw i) (sq_nonneg _)
  have hB : 0 ≤ w i * (v i a)^2 := mul_nonneg (hw i) (sq_nonneg _)
  have h₂ : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  dsimp
  rw [← h₂, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hA) (mul_nonneg (by norm_num) hB)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [mul_add, mul_left_comm (w i) 2] using mul_le_mul_of_nonneg_left he (hw i))

/-- The factor-two estimate follows directly from the canonical difference quotient. -/
theorem halfSq_sub_le {F G : Profile} (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j)) :
    halfSq (F-G) ≤ 2 * halfSq F + 2 * halfSq G := by
  let q (U : Profile) := fun j (a : ℝ × ℝ) => (U j a.1-U j a.2)/(a.1-a.2)
  have hq (U : Profile) (hU : ∀ j, Measurable (U j)) (j) : Measurable (q U j) :=
    (((hU j).comp measurable_fst).sub ((hU j).comp measurable_snd)).div
      (measurable_fst.sub measurable_snd)
  have hs := sum_lintegral_weight_sq_sub_le (volume : Measure (ℝ × ℝ))
    (w := fun _ => 1) (u := q F) (v := q G) (fun _ => zero_le_one) (hq F hF) (hq G hG)
  have he (j) (a : ℝ × ℝ) : q (F-G) j a = q F j a - q G j a := by
    unfold q
    simp only [Pi.sub_apply]
    rw [← sub_div]
    congr 1
    ring
  unfold halfSq
  change ENNReal.ofReal (1/(2*Real.pi)) * (∑' j, ∫⁻ a, ENNReal.ofReal ((q (F-G) j a)^2)) ≤ _
  simp only [he]
  simp only [one_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs bot_le).trans_eq ?_
  rw [mul_add]
  ac_rfl

private theorem smoothList_sub {F G : Profile} {S : Set ℝ}
    (hF : smoothList F S) (hG : smoothList G S) : smoothList (F-G) S := by
  obtain ⟨⟨K, hK, hKS, hKF⟩, hFs, hFfin⟩ := hF
  obtain ⟨⟨L, hL, hLS, hLG⟩, hGs, hGfin⟩ := hG
  refine ⟨⟨K ∪ L, hK.union hL, Set.union_subset hKS hLS, ?_⟩, ?_, ?_⟩
  · intro j
    exact (tsupport_sub (F j) (G j)).trans (Set.union_subset_union (hKF j) (hLG j))
  · exact fun j n => (hFs j n).sub (hGs j n)
  · intro n m
    have hd (j) :
        iteratedDeriv n ((F-G) j) = iteratedDeriv n (F j) - iteratedDeriv n (G j) := by
      funext t
      exact iteratedDeriv_sub (hFs j n).contDiffAt (hGs j n).contDiffAt
    have hs := sum_lintegral_weight_sq_sub_le (volume : Measure ℝ)
      (w := fun j => ((j.degree:ℝ)+1)^m)
      (u := fun j => iteratedDeriv n (F j)) (v := fun j => iteratedDeriv n (G j))
      (fun _ => by positivity)
      (fun j => ((hFs j n).continuous_iteratedDeriv n le_rfl).measurable)
      (fun j => ((hGs j n).continuous_iteratedDeriv n le_rfl).measurable)
    have he (j) (t : ℝ) : iteratedDeriv n (F j - G j) t =
        iteratedDeriv n (F j) t - iteratedDeriv n (G j) t := congrFun (hd j) t
    simp only [Pi.sub_apply, he]
    exact hs.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (hFfin n m), ENNReal.mul_lt_top (by norm_num) (hGfin n m)⟩)

theorem completed_sub_profiles {B : ℝ} {F G : Profile}
    (hF : completed B F) (hG : completed B G) : completed B (F-G) := by
  have hFm j := (hF.1 j).1
  have hGm j := (hG.1 j).1
  refine ⟨fun j => ⟨(hFm j).sub (hGm j), ?_⟩,
    (halfSq_sub_le hFm hGm).trans_lt ?_, ?_⟩
  · intro t ht
    simp only [Pi.sub_apply, (hF.1 j).2 _ ht, (hG.1 j).2 _ ht, sub_zero]
  · exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hF.2.1, ENNReal.mul_lt_top (by norm_num) hG.2.1⟩
  · intro ε hε
    obtain ⟨U, hU, hFU⟩ := hF.2.2 (ε/4) (by positivity)
    obtain ⟨V, hV, hGV⟩ := hG.2.2 (ε/4) (by positivity)
    refine ⟨U-V, smoothList_sub hU hV, ?_⟩
    have hmU j := (hU.2.1 j 0).continuous.measurable
    have hmV j := (hV.2.1 j 0).continuous.measurable
    rw [show F-G-(U-V) = F-U-(G-V) by abel]
    refine (halfSq_sub_le (fun j => (hFm j).sub (hmU j))
      (fun j => (hGm j).sub (hmV j))).trans_lt ?_
    have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have htwo' : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hε4 : 0 ≤ ε/4 := by positivity
    calc
      _ < 2 * ENNReal.ofReal (ε/4) + 2 * ENNReal.ofReal (ε/4) :=
        ENNReal.add_lt_add
          (ENNReal.mul_lt_mul_right htwo' htwo hFU)
          (ENNReal.mul_lt_mul_right htwo' htwo hGV)
      _ = ENNReal.ofReal ε := by
        rw [← show ENNReal.ofReal (2:ℝ) = 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hε4) (mul_nonneg (by norm_num) hε4)]
        congr 1
        ring

end QG.Scalar.Laboratory
