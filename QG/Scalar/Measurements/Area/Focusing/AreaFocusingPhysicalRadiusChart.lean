import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCommonRadius
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedRadius

/-! The physical radius chart on the original signed rays through the affine vertex. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 650000 in
/-- The physical area radius through the original affine vertex has unit launch
slope. It admits a jointly smooth inverse on the same open signed amplitude
interval, for all unit angles and all radius values in a buffered interval
containing the original `[0,B]`. -/
theorem physicalRadius_common_chart {g : ℝ → Metric4} {E : ℝ → Four →L[ℝ] Four}
    {U W : ℝ → Rays} (tip : Four)
    {A : Set ℝ} (hA : IsOpen A) (ha₀ : (0 : ℝ) ∈ A)
    {N : Set Space3} (hN : IsOpen N) (hSphere : sphere (0 : Space3) 1 ⊆ N)
    {l u B : ℝ} (hl : l < 0) (hB : 0 < B) (hu : B < u)
    (hU : ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2)
      ((A ×ˢ N) ×ˢ Ioo l u))
    (hMetric : ∀ i j, ContDiffOn ℝ 3
      (fun p : (ℝ × Space3) × ℝ => g p.1.1 (U p.1.1 p.1.2 p.2) i j) ((A ×ˢ N) ×ˢ Ioo l u))
    (hRay : ∀ a ∈ A, ∀ n ∈ N, ∀ t ∈ Ioo l u, HasDerivAt (U a n) (W a n t) t)
    (hLaunch : ∀ a ∈ A, ∀ n ∈ N, U a n 0 = tip ∧ W a n 0 = E a (-1,n))
    (hGram : ∀ a ∈ A, ∀ v w, metricPair (g a tip) (E a v) (E a w) = minkowski v w)
    (hVac : g 0 = fun _ => assemble 1 1 0)
    (hVacW : ∀ n ∈ N, ∀ t ∈ Ioo l u, W 0 n t = (-1,n)) :
    ∃ a₀ > (0 : ℝ), ∃ d > (0 : ℝ), ∃ M : Set Space3, IsOpen M ∧
      sphere (0 : Space3) 1 ⊆ M ∧ M ⊆ {n | 0 < ‖n‖} ∧
      ∃ R τ : ((ℝ × Space3) × ℝ) → ℝ,
        let P := Ioo (-a₀) a₀ ×ˢ M
        let I := Ioo (-d) (B+d)
        let J := Ioo (-(d/2)) (B+d/2)
        P ×ˢ Icc (-d) (B+d) ⊆ (A ×ˢ N) ×ˢ Ioo l u ∧
        ContDiffOn ℝ 3 R (P ×ˢ I) ∧ ContDiffOn ℝ 3 τ (P ×ˢ J) ∧
        (∀ p ∈ P ×ˢ J, τ p ∈ I ∧ R (p.1,τ p) = p.2 ∧
          (∀ t ∈ I, R (p.1,t) = p.2 → τ p = t) ∧
          HasDerivAt (fun s => τ (p.1,s)) (deriv (fun s => R (p.1,s)) (τ p))⁻¹ p.2) ∧
        (∀ a ∈ Ioo (-a₀) a₀, ∀ n ∈ sphere (0 : Space3) 1,
          let ρ := fun t => Real.sqrt (radiusSq (g a) (U a) t n)
          ρ 0 = 0 ∧ HasDerivWithinAt ρ 1 (Icc 0 B) 0 ∧ τ ((a,n),0) = 0 ∧
          HasDerivAt (fun r => τ ((a,n),r)) 1 0 ∧
          (∀ t ∈ I, 0 ≤ t → R ((a,n),t) = ρ t) ∧
          ∀ r ∈ J, 0 ≤ r → 0 ≤ τ ((a,n),r) ∧ ρ (τ ((a,n),r)) = r) ∧
        ∀ n ∈ sphere (0 : Space3) 1,
          (∀ t ∈ I, R ((0,n),t) = t) ∧ ∀ r ∈ J, τ ((0,n),r) = r := by
  obtain ⟨O,hO,hOIn,hOZero,R,hRS,hR0,hPhys,hSign,hFlat,hFlatD⟩ :=
    signedRadius_of_physical_rays tip hA ha₀ hN hSphere hl (hB.trans hu) hU hMetric
      hRay hLaunch hGram hVac hVacW
  let d := min (-l/2) ((u-B)/2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hDates : Icc (-d) (B+d) ⊆ Ioo l u := by
    have hUpper₁ : d ≤ -l/2 := min_le_left _ _
    have hUpper₂ : d ≤ (u-B)/2 := min_le_right _ _
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hCore : (({0} : Set ℝ) ×ˢ sphere (0 : Space3) 1) ×ˢ Icc (-d) (B+d) ⊆ O :=
    fun _ hp => hOZero ⟨hp.1,hDates hp.2⟩
  obtain ⟨a₀,ha,M,hM,hMS,hMN,τ,hBox,hτ,hEq,hVacτ⟩ :=
    vacuumRadius_common_inverse hO hRS hB hd hCore
      (fun n hn t ht => ⟨hFlat n hn t (hDates ht),hFlatD n hn t (hDates ht)⟩)
  let I := Ioo (-d) (B+d)
  let J := Ioo (-(d/2)) (B+d/2)
  let P := Ioo (-a₀) a₀ ×ˢ M
  have hBoxI : P ×ˢ I ⊆ O := fun _ hp => hBox ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hd,add_pos hB hd⟩
  have hd2 : 0 < d/2 := by positivity
  have h0J : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hd2,add_pos hB hd2⟩
  refine ⟨a₀,ha,d,hd,M,hM,hMS,hMN,R,τ,hBox.trans hOIn,hRS.mono hBoxI,hτ,hEq,?_,?_⟩
  · intro a ha n hn
    have hp : (a,n) ∈ P := ⟨ha,hMS hn⟩
    have hpO : ((a,n),0) ∈ O := hBoxI ⟨hp,h0I⟩
    have ha' : a ∈ A := (hOIn hpO).1.1
    have hNrm := mem_sphere_zero_iff_norm.mp hn
    let ρ (t : ℝ) := Real.sqrt (radiusSq (g a) (U a) t n)
    have hMatch (t : ℝ) (ht : t ∈ I) (hpos : 0 ≤ t) : R ((a,n),t) = ρ t :=
      hPhys ((a,n),t) (hBoxI ⟨hp,ht⟩) hNrm hpos
    obtain ⟨_,h0,hDer0⟩ := hR0 a ha' n hn
    have hτ0 := (hEq ((a,n),0) ⟨hp,h0J⟩).2.2.1 0 h0I h0
    have hτDer := (hEq ((a,n),0) ⟨hp,h0J⟩).2.2.2
    change HasDerivAt (fun s => τ ((a,n),s))
      (deriv (fun s => R ((a,n),s)) (τ ((a,n),0)))⁻¹ 0 at hτDer
    rw [hτ0,hDer0.deriv,inv_one] at hτDer
    refine ⟨(hMatch 0 h0I le_rfl).symm.trans h0,?_,hτ0,hτDer,hMatch,?_⟩
    · apply hDer0.hasDerivWithinAt.congr
      · intro s hs
        have hs' : s ∈ I := ⟨(neg_lt_zero.mpr hd).trans_le hs.1,hs.2.trans_lt (by linarith)⟩
        exact (hMatch s hs' hs.1).symm
      · exact (hMatch 0 h0I le_rfl).symm
    · intro r hr hr₀
      obtain ⟨ht,he,_,_⟩ := hEq ((a,n),r) ⟨hp,hr⟩
      have htO : ((a,n),τ ((a,n),r)) ∈ O := hBoxI ⟨hp,ht⟩
      obtain ⟨c,hc,hec⟩ := hSign ((a,n),τ ((a,n),r)) htO
      have hProd : 0 ≤ τ ((a,n),r) * c := by
        rw [← hec,he]
        exact hr₀
      have ht₀ := nonneg_of_mul_nonneg_left hProd hc
      exact ⟨ht₀,(hMatch _ ht ht₀).symm.trans he⟩
  · intro n hn
    exact ⟨fun t ht => hFlat n hn t (hDates (Ioo_subset_Icc_self ht)),hVacτ n hn⟩

end QG.Scalar.Laboratory
