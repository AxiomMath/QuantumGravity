import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorFixedBall

/-! Exterior estimates with a spatial zoom no larger than the end radius. -/

noncomputable section
open Metric Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open Gauge QG.Canonical.Lab
open private carrierExteriorField_contDiffOn from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted
open private carrierExterior_line_segment from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorFixedBall

private theorem carrierExterior_endRateWeight_zoom_le (x y : Space3) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1+‖x‖) (hy : ‖y‖ ≤ 1/2) :
    endRateWeight (x+r • y) ≤ 2 * endRateWeight x := by
  have h := norm_sub_le (x+r • y) (r • y)
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hr] at h
  have ht : (1+‖x‖)/2 ≤ 1+‖x+r • y‖ := by
    nlinarith only [h,mul_le_mul_of_nonneg_left hy hr,hr']
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hxy : 0 < 1 + ‖x+r • y‖ := by positivity
  unfold endRateWeight
  simpa only [div_eq_mul_inv,one_mul] using
    (div_le_div_iff₀ hxy hx).mpr (show 1 * (1+‖x‖) ≤ 2*(1+‖x+r • y‖) by linarith)

set_option maxHeartbeats 2200000 in
/-- The signed ball estimate after rescaling by `r ≤ 1 + ‖x‖`.
Subtracting the fixed entrance value improves the rescaled input to
`C*r*(1+‖x‖)⁻²` for all nonzero words, including the energy of the
centred zeroth component. A single flat chart is used at every order. -/
theorem exists_carrierExterior_rescaled_positive_words (c : Constants) :
    ∃ ε > 0, ∀ m : ℕ, ∀ B ≥ 0, ∃ J ≥ 0,
      ∀ {F : Development} {I : Set ℝ}, IsOpen I →
      (∀ i j, ContDiffOn ℝ ((m+3 : ℕ) : ℕ∞ω) (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ ((m+3 : ℕ) : ℕ∞ω) F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {t τ r C : ℝ} {x : Space3}, 1 ≤ r → r ≤ 1+‖x‖ → 0 ≤ C →
      |t-τ| ≤ r/40 → Icc (min τ t) (max τ t) ⊆ I →
      (∀ s ∈ Icc (min τ t) (max τ t), ∀ y ∈ closedBall (0 : Space3) (1/2),
        ∀ j (L : List Index), L ≠ [] → L.length ≤ (m+3)/2 →
          r ^ L.length * ‖exteriorD4Word L (carrierField F j) (s,x+r • y)‖ ≤ B) →
      (∀ y j (L : List Index), L ≠ [] → L.length ≤ m+2 →
        ‖exteriorD4Word L (carrierField F j) (τ,y)‖ ≤ C * endRateWeight y ^ (L.length+1)) →
      ∀ j (L : List Index), L ≠ [] → L.length ≤ m →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤
          J * C * endRateWeight x ^ 2 / r^(L.length-1) := by
  obtain ⟨ε,hε,hRead⟩ := exists_carrierExterior_signed_word_of_entrance_uniform c
    (r₀ := 1/2) (r := 1/4) (T₀ := 1/40) (by norm_num) (by norm_num)
  refine ⟨ε,hε,?_⟩
  intro m B hB
  obtain ⟨K,hK,hSigned⟩ := hRead (m+1) B hB
  refine ⟨K * (2 * 2^(m+3)),by positivity,?_⟩
  intro F I hI hg hφ hSym hGauge hEq hSmall t τ r C x hr₁ hrx hC hTime hSeg hLower hInitial j L hL hLen
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  let Z := carrierExteriorZoom F r x
  let I' := (fun s : ℝ => r*s) ⁻¹' I
  have hI' : IsOpen I' := hI.preimage (continuous_const.mul continuous_id)
  obtain ⟨hgZ,hφZ,hSymZ,hGaugeZ,hEqZ,hSmallZ⟩ :=
    carrierExteriorZoom_slab (c := c) (F := F) (ε := ε) hr.ne' x hg hφ hSym hGauge hEq hSmall
  let σ : ℝ := if τ ≤ t then 1 else -1
  let T := |t-τ| / r
  have hT : 0 ≤ T := div_nonneg (abs_nonneg _) hr.le
  have hT₀ : T ≤ 1/40 := (div_le_iff₀ hr).mpr (by linarith)
  have hσ : σ = 1 ∨ σ = -1 := by by_cases h : τ ≤ t <;> simp [σ,h]
  have hEnd : σ*T+τ/r = t/r := by
    have he : σ*|t-τ|+τ = t := by
      by_cases h : τ ≤ t
      · simp [σ,h,abs_of_nonneg (sub_nonneg.mpr h)]
      · simp [σ,h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    calc
      _ = (σ*|t-τ|+τ)/r := by dsimp [T]; ring
      _ = _ := by rw [he]
  have hTime' : Icc (min (τ/r) (σ*T+τ/r)) (max (τ/r) (σ*T+τ/r)) ⊆
      (fun s : ℝ => r*s) ⁻¹' Icc (min τ t) (max τ t) := by
    rw [hEnd]
    exact carrierExteriorZoom_signed_interval hr (fun _ h => h)
  let D := 2^(m+3) * C * r * endRateWeight x ^ 2
  have hD : 0 ≤ D := by dsimp [D,endRateWeight]; positivity
  have hInv : 0 ≤ endRateWeight x := by unfold endRateWeight; positivity
  have hInitial' (y : Space3) (hy : y ∈ ball (0 : Space3) (1/2)) (k : ReducedComponent)
      (W : List Index) (hW : W ≠ []) (hWLen : W.length ≤ m+2) :
      ‖exteriorD4Word W (carrierField Z k) (τ/r,y)‖ ≤ D := by
    have hY : endRateWeight (x+r • y) ≤ 2 * endRateWeight x :=
      carrierExterior_endRateWeight_zoom_le x y hr.le hrx
        (by simpa using ball_subset_closedBall hy)
    have hrτ : r*(τ/r) = τ := by field_simp
    have hMul : r * endRateWeight x ≤ 1 := by
      dsimp only [endRateWeight]
      rwa [← div_eq_mul_inv,div_le_one (by positivity : 0 < 1+‖x‖)]
    rw [exteriorD4Word_carrierExteriorZoom F hr.ne',hrτ,norm_mul,Real.norm_of_nonneg (pow_nonneg hr.le _)]
    refine (mul_le_mul_of_nonneg_left (hInitial (x+r • y) k W hW hWLen) (by positivity)).trans ?_
    have hWgt := pow_le_pow_left₀ (show 0 ≤ endRateWeight (x+r • y) by unfold endRateWeight; positivity)
      hY (W.length+1)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWgt hC) (by positivity)).trans ?_
    cases W with
    | nil => exact (hW rfl).elim
    | cons a W =>
      simp only [List.length_cons] at hWLen ⊢
      calc
        _ = 2^(W.length+1+1) * C * r * endRateWeight x ^ 2 *
            (r * endRateWeight x)^W.length := by
          rw [mul_pow, mul_pow]
          simp only [pow_succ]
          ring
        _ ≤ 2^(W.length+1+1) * C * r * endRateWeight x ^ 2 :=
          mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hMul)
        _ ≤ D := by
          dsimp only [D]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ hC) hr.le) (sq_nonneg _)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  let b (i : CarrierExteriorWord (m+1)) : ℝ :=
    if i.1.1.val = 0 then carrierField Z i.2 (τ/r,0) else 0
  have hValue (y : Space3) (hy : y ∈ ball (0 : Space3) (1/2)) (i : CarrierExteriorWord (m+1)) :
      ‖carrierExteriorCentredWordField Z (m+1) b i (τ/r,y)‖ ≤ 2*D := by
    by_cases hi : i.1.1.val = 0
    · have hW : List.ofFn i.1.2 = [] := List.length_eq_zero_iff.mp (by simp [hi])
      change ‖exteriorD4Word (List.ofFn i.1.2) (carrierField Z i.2) (τ/r,y) - b i‖ ≤ _
      rw [hW]
      simp only [b,hi,ite_true,exteriorD4Word]
      have hDiff (v : Space3) : DifferentiableAt ℝ (carrierField Z i.2) (τ/r,v) := by
        apply ((carrierExteriorField_contDiffOn hgZ hφZ i.2).contDiffAt
          ((hI'.prod isOpen_univ).mem_nhds ?_)).differentiableAt (by positivity)
        refine ⟨?_,mem_univ _⟩
        change r*(τ/r) ∈ I
        rw [show r*(τ/r) = τ by field_simp]
        exact hSeg ⟨min_le_left ..,le_max_left ..⟩
      have hh := carrierExterior_line_segment hD (by norm_num : 0 < (1/2 : ℝ)) hDiff
        (fun z hz k => hInitial' z hz i.2 [k.succ] (by simp) (by simp)) y hy
      exact hh.trans (by linarith)
    · have hW : (List.ofFn i.1.2) ≠ [] := fun he => hi (by
        simpa only [List.length_ofFn,List.length_nil] using congrArg List.length he)
      have hWLen : (List.ofFn i.1.2).length ≤ m+2 := by simp only [List.length_ofFn]; omega
      simpa only [carrierExteriorCentredWordField,carrierExteriorWordField,b,hi,ite_false,sub_zero] using
        (hInitial' y hy i.2 _ hW hWLen).trans (by linarith)
  let i : CarrierExteriorWord (m+1) := (⟨⟨L.length,by omega⟩,L.get⟩,j)
  have hi : i.1.1.val < m+1 := by dsimp [i]; omega
  have hJet := hSigned hI' b hgZ hφZ hSymZ hGaugeZ hEqZ hSmallZ hT hT₀
    (show 0 ≤ 2*D by positivity) hσ (fun s hs => hSeg (hTime' hs))
    (fun s hs y hy k W hW hWLen => by
      rw [exteriorD4Word_carrierExteriorZoom F hr.ne',norm_mul,Real.norm_of_nonneg (pow_nonneg hr.le _)]
      exact hLower (r*s) (hTime' hs) y hy k W hW (by omega))
    hValue (fun y hy k W hW hWLen => (hInitial' y hy k W hW (by omega)).trans (by linarith))
    T ⟨hT,le_rfl⟩ i hi
  have hLen' : L.length ≠ 0 := fun he => hL (List.length_eq_zero_iff.mp he)
  simp only [hEnd,carrierExteriorCentredWordField,carrierExteriorWordField,b,i,hLen',ite_false,
    sub_zero,List.ofFn_get,exteriorD4Word_carrierExteriorZoom F hr.ne',smul_zero,add_zero] at hJet
  rw [show r*(t/r) = t by field_simp, norm_mul, Real.norm_of_nonneg (pow_nonneg hr.le _)] at hJet
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  have hPow : r^L.length = r*r^(L.length-1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hPow] at hJet
  dsimp only [D] at hJet
  have hh : r * (‖exteriorD4Word L (carrierField F j) (t,x)‖ * r^(L.length-1)) ≤
      r * (K * (2 * 2^(m+3)) * C * endRateWeight x^2) := by
    convert hJet using 1 <;> ring
  exact le_of_mul_le_mul_left hh hr

end QG.Scalar.Geometry.AuxiliaryPrice
