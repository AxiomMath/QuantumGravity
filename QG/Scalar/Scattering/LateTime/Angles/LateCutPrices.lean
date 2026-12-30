import QG.Scalar.Scattering.LateTime.Angles.LateExtendedChart
import QG.Scalar.Scattering.LateTime.Angles.LateCutControl

/-! Choosing a single polynomial regularization width. Its power pays
for the laboratory row error before the derivative price is fixed. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem late_cut_budget {C I L D δ : ℝ} {b f : ℕ}
    (hC : 1 ≤ C) (hI : 0 ≤ I) (hL : 0 ≤ L) (hδ : 0 < δ) (hle : I*L ≤ C) :
    ENNReal.ofReal (I*D^2/δ^f) * ENNReal.ofReal (L*(δ^(b+f+2)/2)/δ^b) ≤
      ENNReal.ofReal ((C*D*δ)^2) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = I*L/2*(D*δ)^2 := by rw [pow_add,pow_add]; field_simp
    _ ≤ C^2*(D*δ)^2 := mul_le_mul_of_nonneg_right
      ((half_le_self (mul_nonneg hI hL)).trans (hle.trans (le_self_pow₀ hC (by decide))))
      (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem late_cut_prices (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {m l a b : ℕ} {κ H L : ℝ} {S : Set (KernelRS (2+m) (2+l))}
    (hκ : κ ∈ Ioc (0 : ℝ) 1) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (h : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) (δ^2/2), ∀ K ∈ S,
      LateCutControl K κ δ ρ (H/ρ^a) (L*ρ/δ^b)) :
    LateBandPrices c ϑ n S := by
  obtain ⟨f,I,hI,herr⟩ := late_row_error c ϑ m l n hκ
  obtain ⟨d,J,hJ,hchart⟩ := late_extended_chart m l
  let Z := b+f+2
  let N := d+Z*a
  let G := J+H*2^a
  let V := (occupationRestMeasure m).real univ
  let U := latePullCost (2+m) (2+l)
  let C := 1+I*L+(1+V*U)*G^8
  have hV : 0 ≤ V := measureReal_nonneg
  have hU : 0 ≤ U := late_pull_cost_nonneg _ _
  have hc : 0 ≤ (1+V*U)*G^8 := by positivity
  have hC : 1 ≤ C := (le_add_of_nonneg_right (mul_nonneg hI hL)).trans
    (le_add_of_nonneg_right hc)
  have hC' : I*L ≤ C := (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hc)
  let e := min 1 c.hbar
  have he : e ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one c.quantum,min_le_left _ _⟩
  refine late_lab_prices (a:=N*8) hκ he (zero_le_one.trans hC) ?_
  intro δ hδ K hk
  let ρ := δ^Z/2
  let B := G/δ^N
  have hρ : ρ ∈ Ioc (0 : ℝ) (δ^2/2) := ⟨half_pos (pow_pos hδ.1 _),
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one hδ.1.le hδ.2
      (by unfold Z; omega : 2 ≤ Z)) (by norm_num)⟩
  obtain ⟨hK,P,R,hP,ht,hj,B₀,hB₀,F,hF,hint,hbound⟩ := h δ hδ ρ hρ K hk
  have hJB : J/δ^d ≤ B := late_lab_enlarge hδ (zero_le_one.trans hJ)
    (le_add_of_nonneg_right (by positivity)) (by unfold N; omega)
  have hHB : H/ρ^a ≤ B := by
    unfold ρ
    rw [div_pow,div_div_eq_mul_div,← pow_mul]
    exact late_lab_enlarge hδ (by positivity) (le_add_of_nonneg_left (zero_le_one.trans hJ))
      (by unfold N; omega)
  have hch := hchart hδ hρ.2 he.2 hJB ht (hj.mono hHB)
  have hprice : (1+V*U)*B^8 ≤ C/δ^(N*8) := by
    unfold B
    rw [div_pow,← pow_mul,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hδ.1.le _)
  refine ⟨P,hP.forward,?_,hP.measurable,?_⟩
  · intro q hq
    obtain ⟨W,hw,p,hp,hv,g,hg,hg',htrack⟩ := hch q hq
    refine ⟨W,hw,p,hp,hv,g,hg,hg'.trans hprice,?_⟩
    filter_upwards [htrack] with u hu
    refine ⟨hu.1,?_⟩
    intro z hz hreg
    obtain ⟨htot,hm,hr⟩ := hu.2 z hz hreg
    exact ⟨htot,hm.mono hprice,hr⟩
  intro E μ D U _ hE hμ hf hD hU w t a i j
  have he₁ := hE.le.trans he.2
  have he₂ := hE.le.trans (min_le_right _ _)
  have hb := herr hδ hμ hf he₁ he₂ hD hB₀ hU hK.forward hP.forward hK.measurable hP.measurable hF
    (fun p q heq hp he => hbound p q heq hp (he.trans he₁)) w t a i j
  exact hb.trans ((mul_le_mul_of_nonneg_left hint zero_le).trans (late_cut_budget hC hI hL hδ.1 hC'))

end QG.Scalar.Scattering
