import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorRescaledDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCauchyWords

/-! Bootstrapping the end weights from the actual signed ball estimates. -/

noncomputable section
open Metric Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open Gauge QG.Canonical.Lab
open private carrierExteriorField_contDiffOn from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted
open private carrierExterior_endRateWeight_zoom_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorRescaledDecay

private theorem carrierEndRateWeight_mul_radius_eq_one (x : Space3) :
    endRateWeight x * (1+‖x‖) = 1 := by
  unfold endRateWeight
  exact inv_mul_cancel₀ (by positivity)

private theorem carrierEndRateWeight_nonneg (x : Space3) : 0 ≤ endRateWeight x := by
  unfold endRateWeight
  positivity

private theorem carrierEndRateWeight_le_one (x : Space3) : endRateWeight x ≤ 1 := by
  unfold endRateWeight
  exact inv_le_one_of_one_le₀ (by simp)

private theorem carrierWait_dist_le {a b τ t : ℝ} (hτ : τ ∈ Icc a b) (ht : t ∈ Icc a b) :
    |t-τ| ≤ |b-a| := by
  rw [abs_of_nonneg (sub_nonneg.mpr (hτ.1.trans hτ.2))]
  exact abs_le.mpr ⟨by linarith [ht.1,hτ.2],by linarith [ht.2,hτ.1]⟩

private theorem carrierWait_subinterval {a b τ t : ℝ} (hτ : τ ∈ Icc a b) (ht : t ∈ Icc a b) :
    Icc (min τ t) (max τ t) ⊆ Icc a b :=
  Icc_subset_Icc (le_min hτ.1 ht.1) (max_le hτ.2 ht.2)

set_option maxHeartbeats 1000000 in
/-- Use the square root of the end radius for the third words. The
inverse-square physical lower price controls the rescaled third row
on this smaller ball and yields inverse-cube decay of that row. -/
theorem exists_carrierExterior_inverseCube_third (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ i j, ContDiffOn ℝ 6 (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ 6 F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {B C τ : ℝ}, 0 ≤ B → 0 ≤ C → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 3 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B * endRateWeight x ^ 2) →
      (∀ x j (L : List Index), L ≠ [] → L.length ≤ 5 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1)) →
      ∃ A ≥ 0, ∀ t ∈ Icc a b, ∀ x j (L : List Index), L.length = 3 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ A * endRateWeight x ^ 3 := by
  obtain ⟨ε,hε,hZoom⟩ := exists_carrierExterior_rescaled_positive_words c
  refine ⟨ε,hε,?_⟩
  intro F I hI hClosed hg hφ hSym hGauge hEq hSmall B C τ hB hC hτ hWeak hIni
  obtain ⟨J,hJ,hEstimate⟩ := hZoom 3 (4*B) (by positivity)
  let R₀ := (1+40*|b-a|)^2
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  refine ⟨max (J*C) (B*R₀), (by positivity : 0 ≤ J*C).trans (le_max_left ..),?_⟩
  intro t ht x j L hL
  let R := 1+‖x‖
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x]
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hRw : endRateWeight x * R = 1 := carrierEndRateWeight_mul_radius_eq_one x
  have hL₀ : L ≠ [] := by intro he; simp [he] at hL
  by_cases hFar : R₀ ≤ R
  · let r := Real.sqrt R
    have hr : 1 ≤ r := Real.one_le_sqrt.mpr hR
    have hr2 : r^2 = R := Real.sq_sqrt hRpos.le
    have hrR : r ≤ R := (le_self_pow₀ hr (by decide : 2 ≠ 0)).trans_eq hr2
    have hTimer : |t-τ| ≤ r/40 := by
      have h := Real.sqrt_le_sqrt hFar
      rw [show Real.sqrt R₀ = 1+40*|b-a| by dsimp [R₀]; rw [Real.sqrt_sq (by positivity)]] at h
      linarith [carrierWait_dist_le hτ ht]
    have hPrice (s : ℝ) (hs : s ∈ Icc (min τ t) (max τ t))
        (y : Space3) (hy : y ∈ closedBall (0 : Space3) (1/2))
        (k : ReducedComponent) (W : List Index) (hW : W ≠ []) (hLen : W.length ≤ 3) :
        r^W.length * ‖exteriorD4Word W (carrierField F k) (s,x+r • y)‖ ≤ 4*B := by
      have hY := carrierExterior_endRateWeight_zoom_le x y (zero_le_one.trans hr) hrR (by simpa using hy)
      have hPow : r^W.length ≤ R^2 := by
        calc
          _ ≤ r^4 := pow_le_pow_right₀ hr (by omega)
          _ = _ := by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,hr2]
      calc
        _ ≤ R^2 * (B * (2*endRateWeight x)^2) :=
          mul_le_mul hPow ((hWeak s (carrierWait_subinterval hτ ht hs) (x+r • y) k W hW hLen).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (carrierEndRateWeight_nonneg _) hY _) hB)) (norm_nonneg _) (by positivity)
        _ = _ := by
          calc
            _ = 4*B*(endRateWeight x*R)^2 := by ring
            _ = _ := by rw [hRw,one_pow,mul_one]
    have he := hEstimate hI hg hφ hSym hGauge hEq hSmall hr hrR hC hTimer
      ((carrierWait_subinterval hτ ht).trans hClosed) hPrice hIni j L hL₀ hL.le
    rw [hL,show (3 : ℕ)-1 = 2 by decide,hr2] at he
    have hrInv : R⁻¹ = endRateWeight x := rfl
    rw [div_eq_mul_inv,hrInv,mul_assoc (J*C),← pow_succ] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (carrierEndRateWeight_nonneg x) _))
  · have hPrice := hWeak t ht x j L hL₀ hL.le
    refine hPrice.trans ?_
    calc
      _ = (B*R) * endRateWeight x^3 := by
        calc
          _ = B*endRateWeight x^2 * (endRateWeight x*R) := by rw [hRw,mul_one]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_of_not_ge hFar) hB).trans (le_max_right ..)) (pow_nonneg (carrierEndRateWeight_nonneg x) _)

private theorem carrierExterior_compact_word_bound {F : Development} {O : Set Four}
    (hO : IsOpen O) {a b R : ℝ} (hK : Icc a b ×ˢ closedBall (0 : Space3) R ⊆ O)
    (m : ℕ) (hf : ∀ j, ContDiffOn ℝ m (carrierField F j) O) :
    ∃ D ≥ 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall (0 : Space3) R, ∀ j (L : List Index),
      L.length ≤ m → ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ D := by
  let K := Icc a b ×ˢ closedBall (0 : Space3) R
  have hCompact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hBounds (i : CarrierExteriorWord m) :
      ∃ C : ℝ, ∀ p ∈ K, ‖carrierExteriorWordField F m i p‖ ≤ C := by
    let L := List.ofFn i.1.2
    have hLen : L.length ≤ m := by simp only [L,List.length_ofFn]; omega
    have hCont : ContinuousOn (carrierExteriorWordField F m i) O := by
      change ContinuousOn (exteriorD4Word L (carrierField F i.2)) O
      exact (exteriorD4Word_contDiffOn hO L 0 ((hf i.2).of_le (by exact_mod_cast (show
        0+L.length ≤ m by omega)))).continuousOn
    obtain ⟨C,hC⟩ := (hCompact.image_of_continuousOn ((hCont.mono hK).norm)).bddAbove
    exact ⟨C,fun p hp => hC (mem_image_of_mem _ hp)⟩
  choose C hC using hBounds
  refine ⟨∑ i, max 0 (C i),Finset.sum_nonneg fun _ _ => le_max_left ..,?_⟩
  intro t ht x hx j L hL
  let i : CarrierExteriorWord m := (⟨⟨L.length,by omega⟩,L.get⟩,j)
  have h := hC i (t,x) ⟨ht,hx⟩
  simp only [carrierExteriorWordField,i,List.ofFn_get] at h
  exact h.trans ((le_max_right ..).trans (Finset.single_le_sum (f := fun i => max 0 (C i))
    (fun _ _ => le_max_left ..) (Finset.mem_univ i)))

set_option maxHeartbeats 1400000 in
/-- Once the low commuted fields have the required end weights, rescaling
by the full end radius propagates the sharp weights of all positive
words through the specified order. -/
theorem exists_carrierExterior_sharp_positive_words_of_lower (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ m : ℕ, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ i j, ContDiffOn ℝ ((m+3 : ℕ) : ℕ∞ω) (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ ((m+3 : ℕ) : ℕ∞ω) F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {B C τ : ℝ}, 0 ≤ B → 0 ≤ C → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ (m+3)/2 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B * endRateWeight x ^ L.length) →
      (∀ x j (L : List Index), L ≠ [] → L.length ≤ m+2 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1)) →
      ∃ A ≥ 0, ∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ m →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ A * endRateWeight x ^ (L.length+1) := by
  obtain ⟨ε,hε,hZoom⟩ := exists_carrierExterior_rescaled_positive_words c
  refine ⟨ε,hε,?_⟩
  intro m F I hI hClosed hg hφ hSym hGauge hEq hSmall B C τ hB hC hτ hLower hIni
  obtain ⟨J,hJ,hEstimate⟩ := hZoom m (B * 2^((m+3)/2)) (by positivity)
  let R₀ := 1+40*|b-a|
  have hR₀ : 1 ≤ R₀ := by dsimp [R₀]; linarith [abs_nonneg (b-a)]
  obtain ⟨D,hD,hCompact⟩ := carrierExterior_compact_word_bound (F := F)
    (hI.prod isOpen_univ) (fun p hp => ⟨hClosed hp.1,mem_univ _⟩) (R := R₀) m
    (fun k => (carrierExteriorField_contDiffOn hg hφ k).of_le (by exact_mod_cast (show
      m ≤ m+3 by omega)))
  refine ⟨max (J*C) (D*R₀^(m+1)),(by positivity : 0 ≤ J*C).trans (le_max_left ..),?_⟩
  intro t ht x j L hL hLen
  let R := 1+‖x‖
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x]
  have hRw : endRateWeight x * R = 1 := carrierEndRateWeight_mul_radius_eq_one x
  by_cases hFar : R₀ ≤ R
  · have hTimer : |t-τ| ≤ R/40 := by dsimp [R₀] at hFar; linarith [carrierWait_dist_le hτ ht]
    have hPrice (s : ℝ) (hs : s ∈ Icc (min τ t) (max τ t))
        (y : Space3) (hy : y ∈ closedBall (0 : Space3) (1/2))
        (k : ReducedComponent) (W : List Index) (hW : W ≠ []) (hWLen : W.length ≤ (m+3)/2) :
        R^W.length * ‖exteriorD4Word W (carrierField F k) (s,x+R • y)‖ ≤ B*2^((m+3)/2) := by
      have hY := carrierExterior_endRateWeight_zoom_le x y (zero_le_one.trans hR) (le_rfl) (by simpa using hy)
      calc
        _ ≤ R^W.length * (B*(2*endRateWeight x)^W.length) :=
          mul_le_mul_of_nonneg_left ((hLower s (carrierWait_subinterval hτ ht hs) _ k W hW hWLen).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (carrierEndRateWeight_nonneg _) hY _) hB))
            (by positivity)
        _ = B * ((2*endRateWeight x)*R)^W.length := by rw [mul_pow ((2:ℝ)*endRateWeight x) R]; ring
        _ = B * (2*(endRateWeight x*R))^W.length := by rw [mul_assoc 2 (endRateWeight x) R]
        _ ≤ _ := by
          rw [hRw,mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hWLen) hB
    have he := hEstimate hI hg hφ hSym hGauge hEq hSmall hR le_rfl hC hTimer
      ((carrierWait_subinterval hτ ht).trans hClosed) hPrice hIni j L hL hLen
    have hExp : 2 + (L.length-1) = L.length+1 := by have := List.length_pos_iff.mpr hL; omega
    rw [div_eq_mul_inv,← inv_pow,show R⁻¹ = endRateWeight x from rfl,mul_assoc,← pow_add,hExp] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (carrierEndRateWeight_nonneg x) _))
  · have hRx : R ≤ R₀ := le_of_not_ge hFar
    have hx : x ∈ closedBall (0 : Space3) R₀ := by
      rw [mem_closedBall_zero_iff]
      dsimp [R] at hRx
      linarith
    calc
      _ ≤ D := hCompact t ht x hx j L hLen
      _ = (D * R^(L.length+1)) * endRateWeight x ^ (L.length+1) := by
        rw [mul_assoc,← mul_pow,mul_comm R,hRw,one_pow,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (zero_le_one.trans hR) hRx _).trans
            (pow_le_pow_right₀ hR₀ (by omega))) hD).trans (le_max_right ..)) (pow_nonneg (carrierEndRateWeight_nonneg x) _)

set_option maxHeartbeats 1800000 in
/-- A smooth harmonic slab propagates the exact Newton entrance weights
through every spacetime order. The only unweighted bound needed on the
interior of the wait is on coordinate words through length three. -/
theorem exists_carrierExterior_all_sharp_jets_of_cauchy (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ (n : ℕ) i j, ContDiffOn ℝ (n : ℕ∞ω) (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      (∀ n : ℕ, ContDiffOn ℝ (n : ℕ∞ω) F.2 (I ×ˢ (univ : Set Space3))) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {B τ : ℝ}, 0 ≤ B → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 3 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B) →
      (∀ n : ℕ, ∃ C ≥ 0, ∀ x j (L : List Index), L.length ≤ n → L.count 0 ≤ 1 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1)) →
      ∀ n : ℕ, ∃ A ≥ 0, ∀ t ∈ Icc a b, ∀ x j (L : List Index), L.length ≤ n →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ A * endRateWeight x ^ (L.length+1) := by
  obtain ⟨ε₀,hε₀,hCauchy⟩ := exists_carrierExterior_sharp_entrance_of_cauchy_uniform c
  obtain ⟨ε₁,hε₁,hBase⟩ := exists_carrierExterior_sharp_jets c a b
  obtain ⟨ε₂,hε₂,hWeak⟩ := exists_carrierExterior_inverseSquare_jets_at_order c a b 3
  obtain ⟨ε₃,hε₃,hCube⟩ := exists_carrierExterior_inverseCube_third c a b
  obtain ⟨ε₄,hε₄,hHigh⟩ := exists_carrierExterior_sharp_positive_words_of_lower c a b
  let ε := min ε₀ (min ε₁ (min ε₂ (min ε₃ ε₄)))
  refine ⟨ε,lt_min hε₀ (lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄))),?_⟩
  intro F I hI hClosed hg hφ hSym hGauge hEq hSmall B τ hB hτ hRaw hIni
  have hSmall₀ (p : Four) (hp : p.1 ∈ I) : ‖fun j => carrierField F j p‖ < ε₀ :=
    (hSmall p hp).trans_le (min_le_left ..)
  have hSmall₁ (p : Four) (hp : p.1 ∈ I) : ‖fun j => carrierField F j p‖ < ε₁ :=
    (hSmall p hp).trans_le ((min_le_right ..).trans (min_le_left ..))
  have hSmall₂ (p : Four) (hp : p.1 ∈ I) : ‖fun j => carrierField F j p‖ < ε₂ :=
    (hSmall p hp).trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hSmall₃ (p : Four) (hp : p.1 ∈ I) : ‖fun j => carrierField F j p‖ < ε₃ :=
    (hSmall p hp).trans_le ((min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..))))
  have hSmall₄ (p : Four) (hp : p.1 ∈ I) : ‖fun j => carrierField F j p‖ < ε₄ :=
    (hSmall p hp).trans_le ((min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..))))
  have hEntry (n : ℕ) : ∃ C ≥ 0, ∀ x j (L : List Index), L.length ≤ n →
      ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1) := by
    obtain ⟨B₀,hB₀,h0⟩ := hIni n
    obtain ⟨C,hC,hWords⟩ := hCauchy n B₀ hB₀
    exact ⟨C,hC,hWords hI (hClosed hτ) (hg n) (hφ n) hSym hGauge hEq hSmall₀ h0⟩
  obtain ⟨C₄,hC₄,hEntry₄⟩ := hEntry 4
  obtain ⟨A₂,hA₂,hSharp₂⟩ := hBase hI hClosed (hg 5) (hφ 5) hSym hGauge hEq hSmall₁
    hB hC₄ hτ (fun t ht x j L hL hLen => hRaw t ht x j L hL (by omega)) hEntry₄
  obtain ⟨C₅,hC₅,hEntry₅⟩ := hEntry 5
  have hWeakEntry (x : Space3) (j : ReducedComponent) (L : List Index) (hL : L ≠ [])
      (hLen : L.length ≤ 5) :
      ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C₅ * endRateWeight x ^ 2 := by
    have hp := List.length_pos_iff.mpr hL
    exact (hEntry₅ x j L hLen).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (carrierEndRateWeight_nonneg x) (carrierEndRateWeight_le_one x) (by omega)) hC₅)
  obtain ⟨W,hW,hSquare⟩ := hWeak hI hClosed (hg 6) (hφ 6) hSym hGauge hEq hSmall₂
    hB hC₅ hτ hRaw hWeakEntry
  obtain ⟨U,hU,hThird⟩ := hCube hI hClosed (hg 6) (hφ 6) hSym hGauge hEq hSmall₃
    hW hC₅ hτ hSquare (fun x j L _ hLen => hEntry₅ x j L hLen)
  have hLower₃ (t : ℝ) (ht : t ∈ Icc a b) (x : Space3) (j : ReducedComponent)
      (L : List Index) (hLen : L.length ≤ 3) :
      ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ max A₂ U * endRateWeight x ^ L.length := by
    by_cases h₃ : L.length = 3
    · rw [h₃]
      exact (hThird t ht x j L h₃).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (carrierEndRateWeight_nonneg x) _))
    · exact (hSharp₂ t ht x j L (by omega)).trans (mul_le_mul
        (le_max_left ..) (pow_le_pow_of_le_one (carrierEndRateWeight_nonneg x)
          (carrierEndRateWeight_le_one x) (Nat.le_succ _)) (pow_nonneg (carrierEndRateWeight_nonneg x) _) (hA₂.trans (le_max_left ..)))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · exact ⟨A₂,hA₂,fun t ht x j L hLen => hSharp₂ t ht x j L (hLen.trans hn)⟩
    have hLowerExists : ∃ D ≥ 0, ∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] →
        L.length ≤ (n+3)/2 → ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤
          D * endRateWeight x ^ L.length := by
      by_cases hn₃ : n = 3
      · exact ⟨max A₂ U,hA₂.trans (le_max_left ..),
          fun t ht x j L _ hLen => hLower₃ t ht x j L (by omega)⟩
      · obtain ⟨D,hD,hPrev⟩ := ih ((n+3)/2) (by omega)
        exact ⟨D,hD,fun t ht x j L _ hLen => (hPrev t ht x j L hLen).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (carrierEndRateWeight_nonneg x)
            (carrierEndRateWeight_le_one x) (Nat.le_succ _)) hD)⟩
    obtain ⟨D,hD,hLower⟩ := hLowerExists
    obtain ⟨C,hC,hInitial⟩ := hEntry (n+2)
    obtain ⟨A,hA,hPositive⟩ := hHigh n hI hClosed (hg (n+3)) (hφ (n+3)) hSym hGauge hEq
      hSmall₄ hD hC hτ hLower (fun x j L _ hLen => hInitial x j L hLen)
    refine ⟨max A₂ A,hA₂.trans (le_max_left ..),?_⟩
    intro t ht x j L hLen
    by_cases hL : L = []
    · exact (hSharp₂ t ht x j L (by simp [hL])).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (carrierEndRateWeight_nonneg x) _))
    · exact (hPositive t ht x j L hL hLen).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (carrierEndRateWeight_nonneg x) _))

end QG.Scalar.Geometry.AuxiliaryPrice
