import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEntranceOrder
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorZoomSlab

/-! The reduced equation determines the sharp time jets of the same harmonic entrance. -/

noncomputable section
open Set Matrix QG.ScalarModel
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge ADM QG.Canonical.Lab
open private reducedMetric_carrierField from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation
open private carrierExteriorField_contDiffOn from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

/-- In a near-flat harmonic chart, finitely many ordered derivatives of
the slice configuration and its first time derivative determine all
spacetime words at the same total order. Every term costs the same
common price (w) in rescaled exterior coordinates. -/
theorem exists_carrierExterior_cauchyWord_bound_uniform (c : Constants) :
    ∃ ε > 0, ∀ m : ℕ, ∀ B ≥ 0, ∃ C ≥ 0, ∀ {Z : Development} {O : Set Four} {p : Four} {w : ℝ},
      IsOpen O → p ∈ O → 0 ≤ w → w ≤ 1 →
      (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (fun q => Z.1 q i j) O) →
      ContDiffOn ℝ (m : ℕ∞ω) Z.2 O →
      (∀ q ∈ O, (Z.1 q).IsSymm) →
      (∀ q ∈ O, waveGauge Z.1 q) →
      (∀ q ∈ O, ReducedEinsteinScalar c Z.1 Z.2 q) →
      (∀ q ∈ O, ‖fun j => carrierField Z j q‖ < ε) →
      (∀ j (L : List Index), L.length ≤ m → L.count 0 ≤ 1 →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ B * w) →
      ∀ j (L : List Index), L.length ≤ m →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ C * w := by
  let J := (Index × Index) ⊕ (ReducedComponent × ReducedRate × ReducedRate)
  let f (i : J) (z : ReducedComponent → ℝ) : ℝ := i.elim
    (fun a => reducedInverse z a.1 a.2) (fun a => exteriorWaveCoefficient c z a.1 a.2.1 a.2.2)
  have hf (i : J) : AnalyticAt ℝ (f i) 0 := by
    cases i with
    | inl a => exact analyticAt_reducedInverse a.1 a.2
    | inr a => exact analyticAt_exteriorWaveCoefficient c a.1 a.2.1 a.2.2
  obtain ⟨ε₁,hε₁,hCoeff⟩ := exists_carrierExterior_analytic_word_bounds_uniform f hf
  obtain ⟨ε₂,hε₂,hNear⟩ := exists_carrierNearFlat_adm
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro m
  have hBase (m : ℕ) (hm : m ≤ 1) := by
    have h (L : List Index) (hL : L.length ≤ m) : L.count (0 : Index) ≤ 1 :=
      List.count_le_length.trans (hL.trans hm)
    exact h
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 1
    · intro B hB
      refine ⟨B,hB,?_⟩
      intro Z O p w hO hp hw hw₁ hg hφ hSym hGauge hEq hSmall hPrice j L hL
      exact hPrice j L hL (hBase m hm L hL)
    let n := m - 2
    have hm' : m = n + 2 := by dsimp [n]; omega
    have hPrev := ih (n+1) (by omega)
    intro B hB
    obtain ⟨C₀,hC₀,hOrder⟩ := hPrev B hB
    obtain ⟨A,hA,hComposition⟩ := hCoeff n C₀ hC₀
    let D := (((Fintype.card ReducedRate : ℝ)^2 * (4 : ℝ)^n) +
      ((Fintype.card Index : ℝ)^2 * (2 : ℝ)^n)) * (A * (1+C₀)^2 * C₀)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    obtain ⟨K,hK,hSolve⟩ := exists_carrierExterior_timeWord_bound n
      (A := max 4 A) (D := max B D) (by positivity) (by positivity)
    refine ⟨max C₀ K,hC₀.trans (le_max_left ..),?_⟩
    intro Z O p w hO hp hw hw₁ hg hφ hSym hGauge hEq hSmall hEntrance j L hL
    have hLower (j : ReducedComponent) (M : List Index) (hM : M.length ≤ n + 1) :
        ‖exteriorD4Word M (carrierField Z j) p‖ ≤ C₀ * w :=
      hOrder hO hp hw hw₁
        (fun i k => (hg i k).of_le (by exact_mod_cast (show n + 1 ≤ m by omega)))
        (hφ.of_le (by exact_mod_cast (show n + 1 ≤ m by omega))) hSym hGauge hEq
        hSmall
        (fun i W hW hCount => hEntrance i W (by omega) hCount) j M hM
    by_cases hL₀ : L.length ≤ n + 1
    · exact (hLower j L hL₀).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hw)
    have hLen : L.length = n + 2 := by omega
    let z (q : Four) (i : ReducedComponent) := carrierField Z i q
    have hFlat : flat4.IsSymm := by unfold flat4; exact ADM.assemble_symm _ _ _ Matrix.isSymm_one
    have hChart (q : Four) (hq : q ∈ O) :=
      hNear (z q) ((hSmall q hq).trans_le (min_le_right _ _))
        (fun i k => congrArg₂ (· - ·) ((hSym q hq).apply i k).symm (hFlat.apply i k).symm)
    have hDet (q : Four) (hq : q ∈ O) : (Z.1 q).det ≠ 0 := by
      have ht := (hChart q hq).2.2.2.2.1
      rw [reducedMetric_carrierField] at ht
      exact ht.ne
    have hTime (q : Four) (hq : q ∈ O) :
        (Z.1 q)⁻¹ 0 0 = -1 / blockLapse (Z.1 q) ^ 2 ∧ 0 < blockLapse (Z.1 q) ∧
          blockLapse (Z.1 q) < 2 := by
      have H := hChart q hq
      rw [reducedMetric_carrierField] at H
      have hN : 0 < blockLapse (Z.1 q) := by linarith [H.2.1]
      exact ⟨by nth_rw 1 [H.2.2.2.1]; exact inverse_assemble_time_time _ _ _ H.1 hN,hN,H.2.2.1⟩
    have h₀ (q : Four) (hq : q ∈ O) : (Z.1 q)⁻¹ 0 0 ≠ 0 := by
      rw [(hTime q hq).1]
      exact div_ne_zero (by norm_num) (pow_ne_zero _ (hTime q hq).2.1.ne')
    have hInv₀ : ‖((Z.1 p)⁻¹ 0 0)⁻¹‖ ≤ max 4 A := by
      obtain ⟨he,hN,hN₂⟩ := hTime p hp
      have hPrice : ‖((-1 : ℝ) / blockLapse (Z.1 p) ^ 2)⁻¹‖ = blockLapse (Z.1 p) ^ 2 := by
        rw [inv_div,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg _)]
        norm_num
      rw [he,hPrice]
      exact (pow_le_pow_left₀ hN.le hN₂.le 2).trans ((show (2 : ℝ)^2 ≤ 4 by norm_num).trans (le_max_left ..))
    have hg' (i k : Index) : ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (fun q => Z.1 q i k) O := hm' ▸ hg i k
    have hφ' : ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) Z.2 O := hm' ▸ hφ
    have hReg (i : ReducedComponent) := carrierExteriorField_contDiffOn hg' hφ' i
    obtain ⟨hRegular,hPrice⟩ := hComposition hO (fun i => (hReg i).of_le
      (by exact_mod_cast (show n ≤ n+2 by omega))) (fun q hq =>
        (hSmall q hq).trans_le (min_le_left _ _))
    have hLow (i : ReducedComponent) (M : List Index) (_ : M ≠ []) (hM : M.length ≤ (n+2)/2) :
        ‖exteriorD4Word M (carrierField Z i) p‖ ≤ C₀ :=
      (hLower i M (by omega)).trans (by simpa using mul_le_mul_of_nonneg_left hw₁ hC₀)
    obtain ⟨hLowF,hHighF⟩ := hPrice p hp (C₀*w) (by positivity) hLow
      (fun i M _ hM => hLower i M (by omega))
    have hInv (a b : Index) : f (.inl (a,b)) ∘ z = fun q => (Z.1 q)⁻¹ a b := by
      funext q
      change (reducedMetric (z q))⁻¹ a b = _
      rw [reducedMetric_carrierField]
    have hA' (a b : Index) : ‖(Z.1 p)⁻¹ a b‖ ≤ max 4 A := by
      have h := hLowF (.inl (a,b)) [] (by simp) (by simp)
      rw [hInv] at h
      exact h.trans (le_max_right ..)
    have hWave (i : ReducedComponent) (M : List Index) (hM : M.length = n) :
        ‖box Z.1 (exteriorD4Word M (carrierField Z i)) p‖ ≤ max B D * w := by
      have h := carrierExterior_box_word_le hO hg' hφ' hDet h₀ hGauge hEq hp
        (fun j a b => f (.inr (j,a,b)) ∘ z)
        (fun _ _ _ _ => rfl) (fun j a b => hRegular (.inr (j,a,b)))
        hA hC₀ (show 0 ≤ C₀*w by positivity) hLow (fun k W _ hW => hLower k W hW)
        (fun j a b M hL hN => hLowF (.inr (j,a,b)) M hL hN)
        (fun j a b M hL hN => hHighF (.inr (j,a,b)) M hL hN)
        (fun a b M hL hN => by rw [← hInv]; exact hLowF (.inl (a,b)) M hL hN)
        (fun a b M hL hN => by rw [← hInv]; exact hHighF (.inl (a,b)) M hL hN) i M hM.le
      refine h.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hw))
      dsimp [D]
      ring
    exact (hSolve hO hp hw (hGauge p hp) (h₀ p hp) hInv₀ hA' hReg
      (fun i M hm hCount => (hEntrance i M (by omega) hCount).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hw)) hWave j L hLen).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hw)

theorem exists_carrierExterior_cauchyWord_bound (c : Constants) (m : ℕ) :
    ∃ ε > 0, ∀ B ≥ 0, ∃ C ≥ 0, ∀ {Z : Development} {O : Set Four} {p : Four} {w : ℝ},
      IsOpen O → p ∈ O → 0 ≤ w → w ≤ 1 →
      (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (fun q => Z.1 q i j) O) →
      ContDiffOn ℝ (m : ℕ∞ω) Z.2 O →
      (∀ q ∈ O, (Z.1 q).IsSymm) →
      (∀ q ∈ O, waveGauge Z.1 q) →
      (∀ q ∈ O, ReducedEinsteinScalar c Z.1 Z.2 q) →
      (∀ q ∈ O, ‖fun j => carrierField Z j q‖ < ε) →
      (∀ j (L : List Index), L.length ≤ m → L.count 0 ≤ 1 →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ B * w) →
      ∀ j (L : List Index), L.length ≤ m →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ C * w := by
  obtain ⟨ε,hε,h⟩ := exists_carrierExterior_cauchyWord_bound_uniform c
  exact ⟨ε,hε,h m⟩

/-- Sharp Newton bounds for the configuration and once-time-differentiated
words on the slice give the full spacetime entrance bounds. The radius
used at each point is the actual affine exterior scaling (1+|x|). -/
theorem exists_carrierExterior_sharp_entrance_of_cauchy_uniform (c : Constants) :
    ∃ ε > 0, ∀ m : ℕ, ∀ B ≥ 0, ∃ C ≥ 0, ∀ {F : Development} {I : Set ℝ} {τ : ℝ},
      IsOpen I → τ ∈ I →
      (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ (m : ℕ∞ω) F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      (∀ x j (L : List Index), L.length ≤ m → L.count 0 ≤ 1 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ B * endRateWeight x ^ (L.length+1)) →
      ∀ x j (L : List Index), L.length ≤ m →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1) := by
  obtain ⟨ε,hε,hBound⟩ := exists_carrierExterior_cauchyWord_bound_uniform c
  refine ⟨ε,hε,?_⟩
  intro m B hB
  obtain ⟨C,hC,hEst⟩ := hBound m B hB
  refine ⟨C,hC,?_⟩
  intro F I τ hI hτ hg hφ hSym hGauge hEq hSmall hInitial x j L hL
  let r := 1 + ‖x‖
  have hr : 0 < r := by dsimp [r]; positivity
  let I' := (fun t : ℝ => r * t) ⁻¹' I
  have hI' : IsOpen I' := hI.preimage (continuous_const.mul continuous_id)
  have hτ' : τ / r ∈ I' := by
    change r * (τ / r) ∈ I
    convert hτ using 1
    field_simp
  obtain ⟨hg',hφ',hSym',hGauge',hEq',hSmall'⟩ :=
    carrierExteriorZoom_slab (n := m) hr.ne' x hg hφ hSym hGauge hEq hSmall
  have hScaling (k : ℕ) (D : ℝ) : r^k * (D * endRateWeight x ^ (k+1)) = D / r := by
    change r^k * (D * (r⁻¹) ^ (k+1)) = D / r
    calc
      _ = r^k * (r⁻¹)^k * (D * r⁻¹) := by rw [pow_succ]; ring
      _ = _ := by rw [← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul,div_eq_mul_inv]
  have hScaled (i : ReducedComponent) (M : List Index) :
      ‖exteriorD4Word M (carrierField (carrierExteriorZoom F r x) i) (τ/r,0)‖ =
        r ^ M.length * ‖exteriorD4Word M (carrierField F i) (τ,x)‖ := by
    rw [exteriorD4Word_carrierExteriorZoom F hr.ne',smul_zero,add_zero,
      show r * (τ / r) = τ by field_simp,norm_mul,Real.norm_of_nonneg (pow_nonneg hr.le _)]
  have hCauchy (i : ReducedComponent) (M : List Index) (hM : M.length ≤ m) (hn : M.count 0 ≤ 1) :
      ‖exteriorD4Word M (carrierField (carrierExteriorZoom F r x) i) (τ/r,0)‖ ≤ B * r⁻¹ := by
    rw [hScaled, ← div_eq_mul_inv, ← hScaling M.length B]
    exact mul_le_mul_of_nonneg_left (hInitial x i M hM hn) (pow_nonneg hr.le _)
  have h := hEst (hI'.prod isOpen_univ) ⟨hτ',mem_univ (0 : Space3)⟩
    (inv_nonneg.mpr hr.le) (inv_le_one_of_one_le₀ (by simp [r])) hg' hφ' hSym' hGauge' hEq' hSmall'
    hCauchy j L hL
  rw [hScaled, ← div_eq_mul_inv, ← hScaling L.length C] at h
  exact (mul_le_mul_iff_right₀ (pow_pos hr _)).mp h

theorem exists_carrierExterior_sharp_entrance_of_cauchy (c : Constants) (m : ℕ) :
    ∃ ε > 0, ∀ B ≥ 0, ∃ C ≥ 0, ∀ {F : Development} {I : Set ℝ} {τ : ℝ},
      IsOpen I → τ ∈ I →
      (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ (m : ℕ∞ω) F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      (∀ x j (L : List Index), L.length ≤ m → L.count 0 ≤ 1 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ B * endRateWeight x ^ (L.length+1)) →
      ∀ x j (L : List Index), L.length ≤ m →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ (L.length+1) := by
  obtain ⟨ε,hε,h⟩ := exists_carrierExterior_sharp_entrance_of_cauchy_uniform c
  exact ⟨ε,hε,h m⟩

end QG.Scalar.Geometry.AuxiliaryPrice
