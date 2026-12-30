import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorFixedBall

/-! The fixed-ball inverse-square bound supplies the lower cap for the rescaled energy. -/

noncomputable section
open Metric Set QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge QG.Canonical.Lab

set_option maxHeartbeats 800000 in
/-- Sharp decay of the first and second physical coordinate jets on both
sides of the entrance. The initial weights apply through length four.
The only spacetime coefficient price beyond the fixed near-flat chart
is a uniform *unweighted* bound on the first two coordinate orders. -/
theorem exists_carrierExterior_sharp_jets (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ i j, ContDiffOn ℝ 5 (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ 5 F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {B C τ : ℝ}, 0 ≤ B → 0 ≤ C → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 2 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B) →
      (∀ x j (L : List Index), L.length ≤ 4 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1)) →
      ∃ A ≥ 0, ∀ t ∈ Icc a b, ∀ x j (L : List Index), L.length ≤ 2 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ A * endRateWeight x ^ (L.length+1) := by
  obtain ⟨ε₁,hε₁,hFixed⟩ := exists_carrierExterior_inverseSquare_jets c a b
  obtain ⟨ε₂,hε₂,hRead⟩ := exists_carrierExterior_signed_word_of_entrance c 3
    (r₀ := 1/2) (r := 1/4) (T₀ := 1/40) (by norm_num) (by norm_num)
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro F I hI hClosed hg hφ hSym hGauge hEq hSmall B C τ hB hC hτ hRaw hInitial
  have hWeight (x : Space3) : 0 ≤ endRateWeight x := by unfold endRateWeight; positivity
  have hWeight₁ (x : Space3) : endRateWeight x ≤ 1 := by
    unfold endRateWeight
    exact inv_le_one_of_one_le₀ (by simp)
  obtain ⟨A,hA,hWeak⟩ := hFixed hI hClosed hg hφ hSym hGauge hEq
    (fun p hp => (hSmall p hp).trans_le (min_le_left ..)) hB hC hτ hRaw
    (fun x j L hL hLen => by
      have hLen₀ : L.length ≠ 0 := fun h => hL (List.length_eq_zero_iff.mp h)
      have h : 2 ≤ L.length+1 := by omega
      exact (hInitial x j L hLen).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (hWeight x) (hWeight₁ x) h) hC))
  obtain ⟨J,hJ,hSigned⟩ := hRead (4*A) (by positivity)
  let R₀ := 1 + 40 * |b-a|
  let M := max ((J : ℝ) * (4^5*C)) (max (A*R₀) (ε₂ * R₀))
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hM : 0 ≤ M := (by positivity : 0 ≤ J * (4^5*C)).trans (le_max_left ..)
  refine ⟨M,hM,?_⟩
  intro t ht x j L hL
  let r := 1 + ‖x‖
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : 1 ≤ r := by dsimp [r]; linarith [norm_nonneg x]
  by_cases hFar : R₀ ≤ r
  · let Z := carrierExteriorZoom F r x
    let I' := (fun s : ℝ => r*s) ⁻¹' I
    have hI' : IsOpen I' := hI.preimage (continuous_const.mul continuous_id)
    obtain ⟨hgZ,hφZ,hSymZ,hGaugeZ,hEqZ,hSmallZ⟩ :=
      carrierExteriorZoom_slab (c := c) (F := F) (ε := ε₂) (n := 5) hr.ne' x hg hφ hSym hGauge hEq
        (fun p hp => (hSmall p hp).trans_le (min_le_right ..))
    let σ : ℝ := if τ ≤ t then 1 else -1
    let T := |t-τ| / r
    have hT : 0 ≤ T := div_nonneg (abs_nonneg _) hr.le
    have hσ : σ = 1 ∨ σ = -1 := by by_cases h : τ ≤ t <;> simp [σ,h]
    have hEnd : σ*T+τ/r = t/r := by
      have he : σ*|t-τ| + τ = t := by
        by_cases h : τ ≤ t
        · simp [σ,h,abs_of_nonneg (sub_nonneg.mpr h)]
        · simp [σ,h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      calc
        _ = (σ*|t-τ| + τ)/r := by dsimp [T]; ring
        _ = _ := by rw [he]
    have hT₀ : T ≤ 1/40 := by
      apply (div_le_iff₀ hr).mpr
      have hba : 0 ≤ b-a := sub_nonneg.mpr (hτ.1.trans hτ.2)
      have hDiff : |t-τ| ≤ |b-a| := by
        rw [abs_of_nonneg hba]
        exact abs_le.mpr ⟨by linarith [ht.1,hτ.2],by linarith [ht.2,hτ.1]⟩
      dsimp [R₀] at hFar
      linarith
    have hSeg : Icc (min τ t) (max τ t) ⊆ Icc a b := Icc_subset_Icc (le_min hτ.1 ht.1) (max_le hτ.2 ht.2)
    have hSeg' : Icc (min (τ/r) (σ*T+τ/r)) (max (τ/r) (σ*T+τ/r)) ⊆
        (fun s : ℝ => r*s) ⁻¹' (Icc a b) := by
      rw [hEnd]
      exact carrierExteriorZoom_signed_interval hr hSeg
    have hRadius (y : Space3) (hy : y ∈ closedBall (0 : Space3) (1/2)) :
        r / 2 ≤ 1 + ‖x + r • y‖ := carrierExterior_radius_le_zoom x y (by simpa using hy)
    have hH (s : ℝ) (hs : s ∈ Icc (min (τ/r) (σ*T+τ/r)) (max (τ/r) (σ*T+τ/r)))
        (y : Space3) (hy : y ∈ closedBall (0 : Space3) (1/2))
        (k : ReducedComponent) (W : List Index) (hW : W ≠ []) (hLen : W.length ≤ 2) :
        ‖exteriorD4Word W (carrierField Z k) (s,y)‖ ≤ 4*A := by
      rw [exteriorD4Word_carrierExteriorZoom F hr.ne',norm_mul,Real.norm_of_nonneg (pow_nonneg hr.le _)]
      have hr' : 0 < 1 + ‖x + r • y‖ := by positivity
      have hW' : endRateWeight (x+r • y) ≤ 2/r := by
        unfold endRateWeight
        simpa only [div_eq_mul_inv,one_mul] using
          (div_le_div_iff₀ hr' hr).mpr (by linarith [hRadius y hy] : 1*r ≤ 2*(1+‖x+r • y‖))
      calc
        _ ≤ r ^ W.length * (A * endRateWeight (x+r • y)^2) :=
          mul_le_mul_of_nonneg_left (hWeak (r*s) (hSeg' hs) (x+r • y) k W hW hLen) (by positivity)
        _ ≤ r^2 * (A * (2/r)^2) := mul_le_mul (pow_le_pow_right₀ hr₁ hLen)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hWeight _) hW' _) hA) (by positivity) (by positivity)
        _ = _ := by field_simp; ring
    let D := 4^5*C/r
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hE (y : Space3) (hy : y ∈ ball (0 : Space3) (1/2)) (k : ReducedComponent)
        (W : List Index) (hLen : W.length ≤ 4) :
        ‖exteriorD4Word W (carrierField Z k) (τ/r,y)‖ ≤ D := by
      have hh := exteriorD4Word_zoom_of_physical F τ x y k W hr
        (show r/4 ≤ 1 + ‖x+r • y‖ by linarith [hRadius y (ball_subset_closedBall hy)]) (C := C)
      have hRate := mul_le_mul_of_nonneg_left (hInitial (x+r • y) k W hLen)
        (by positivity : 0 ≤ (1+‖x+r • y‖) ^ (W.length+1))
      unfold endRateWeight at hRate
      rw [← mul_assoc, mul_comm _ C, mul_assoc C, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, mul_one] at hRate
      exact (hh hRate).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : 1 ≤ (4 : ℝ)) (by omega)) hC) hr.le)
    let i : CarrierExteriorWord 3 := (⟨⟨L.length,by omega⟩,L.get⟩,j)
    have hi : i.1.1.val < 3 := by dsimp [i]; omega
    have h := hSigned hI' 0 hgZ hφZ hSymZ hGaugeZ hEqZ hSmallZ hT hT₀ hD hσ
      (fun s hs => hClosed (hSeg' hs)) hH
      (fun y hy k => by
        simp only [carrierExteriorCentredWordField, Pi.zero_apply, sub_zero, carrierExteriorWordField]
        exact hE y hy k.2 _ (by simp only [List.length_ofFn]; omega))
      (fun y hy k W _ hW => hE y hy k W hW) T ⟨hT,le_rfl⟩ i hi
    simp only [hEnd,carrierExteriorCentredWordField,Pi.zero_apply,sub_zero,carrierExteriorWordField,i,List.ofFn_get] at h
    have hp := exteriorD4Word_physical_of_zoom F t x j L hr (J*(4^5*C)) (by dsimp [D] at h; convert h using 1; ring)
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have hr' : r ≤ R₀ := (lt_of_not_ge hFar).le
    have hR : r * endRateWeight x = 1 := by dsimp [r,endRateWeight]; exact mul_inv_cancel₀ hr.ne'
    cases L with
    | nil =>
      have hx := norm_le_pi_norm (fun j => carrierField F j (t,x)) j
      have hSmall' : ‖carrierField F j (t,x)‖ ≤ ε₂ := hx.trans
        ((hSmall (t,x) (hClosed ht)).le.trans (min_le_right ..))
      simp only [exteriorD4Word,List.length_nil,zero_add,pow_one]
      calc
        _ ≤ ε₂ := hSmall'
        _ = (ε₂ * r) * endRateWeight x := by rw [mul_assoc,hR,mul_one]
        _ ≤ M * endRateWeight x := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hr' hε₂.le).trans ((le_max_right ..).trans (le_max_right ..))) (hWeight x)
    | cons k L =>
      have h' : L.length ≤ 1 := by simp only [List.length_cons] at hL; omega
      have hBound := hWeak t ht x j (k::L) (by simp) hL
      have hM' : A*R₀ ≤ M := (le_max_left ..).trans (le_max_right ..)
      cases L with
      | nil =>
        exact hBound.trans (mul_le_mul_of_nonneg_right
          ((le_mul_of_one_le_right hA (hr₁.trans hr')).trans hM') (by positivity))
      | cons i L =>
        have hL' : L = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h'; omega)
        subst L
        refine hBound.trans ?_
        simp only [List.length_cons,List.length_nil,zero_add]
        calc
          _ = A * (r * endRateWeight x) * endRateWeight x ^ 2 := by rw [hR,mul_one]
          _ = (A*r) * endRateWeight x ^ 3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hr' hA).trans hM')
            (pow_nonneg (hWeight x) 3)

end QG.Scalar.Geometry.AuxiliaryPrice
