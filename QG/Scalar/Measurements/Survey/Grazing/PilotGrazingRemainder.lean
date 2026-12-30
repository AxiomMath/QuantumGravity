import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolBound

/-! Fourier control of a Taylor-subtracted symbol with separate near and far bounds. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem grazingRemainder_near {F : Space3 × Space3 → ℂ} (hF : ContDiff ℝ ∞ F)
    (r : ℕ) {ρ A : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A)
    (hZero : ∀ n ≤ r, iteratedFDeriv ℝ n F 0 = 0)
    (hTop : ∀ p : Space3 × Space3, ‖p.2‖ ≤ ρ → ‖iteratedFDeriv ℝ (r+1) F p‖ ≤ A) :
    ∀ n ≤ r+1, ∀ p : Space3 × Space3, ‖p.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ n F p‖ ≤ A * ‖p‖^(r+1-n) := by
  let cylinder := (univ : Set Space3) ×ˢ closedBall (0 : Space3) ρ
  have hConv : Convex ℝ cylinder := convex_univ.prod (convex_closedBall _ _)
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro p hp
    simpa only [Nat.sub_self,pow_zero,mul_one] using hTop p hp
  | of_succ n hn ih =>
    intro p hp
    have hSeg : segment ℝ (0 : Space3 × Space3) p ⊆ cylinder :=
      hConv.segment_subset ⟨mem_univ _,mem_closedBall_self hρ⟩
        ⟨mem_univ _,mem_closedBall_zero_iff.mpr hp⟩
    have hBound (v : Space3 × Space3) (hv : v ∈ segment ℝ (0 : Space3 × Space3) p) :
        ‖fderiv ℝ (iteratedFDeriv ℝ n F) v‖ ≤ A * ‖p‖^(r+1-(n+1)) := by
      rw [norm_fderiv_iteratedFDeriv]
      have hNorm : ‖v‖ ≤ ‖p‖ := by
        simpa only [sub_zero] using norm_sub_le_of_mem_segment hv
      exact (ih v (mem_closedBall_zero_iff.mp (hSeg hv).2)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm _) hA)
    have hMean := (convex_segment (0 : Space3 × Space3) p).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => hF.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n) v)
      hBound (left_mem_segment ℝ (0 : Space3 × Space3) p) (right_mem_segment ℝ (0 : Space3 × Space3) p)
    rw [hZero n (by omega),sub_zero,sub_zero,mul_assoc,← pow_succ,
      show r+1-(n+1)+1 = r+1-n by omega] at hMean
    exact hMean

private theorem grazingRemainder_slice {F : Space3 × Space3 → ℂ} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (X z : Space3) :
    ‖iteratedFDeriv ℝ n (fun ζ => F (X,ζ)) z‖ ≤ ‖iteratedFDeriv ℝ n F (X,z)‖ := by
  let L := ContinuousLinearMap.inr ℝ Space3 Space3
  have hEq : (fun ζ => F (X,ζ)) = (fun p => F ((X,0) + p)) ∘ L := by
    funext ζ
    simp [L]
  have hShift : ContDiff ℝ ∞ (fun p => F ((X,0) + p)) := hF.comp (contDiff_const.add contDiff_id)
  rw [hEq,L.iteratedFDeriv_comp_right hShift z (by simp),iteratedFDeriv_comp_add_left]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Space3 Space3
  have hProd : ∏ _ : Fin n, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hProd)).trans_eq (by simp [L])

/-- Uniform remainders for slices of a Taylor-subtracted phase-space symbol. -/
theorem pilotGrazingSymbol_remainder (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (r k j : ℕ) {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (g : 𝓢(Space3, ℂ)),
    (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q g ≤ S q) →
    ∀ (F : Space3 × Space3 → ℂ), ContDiff ℝ ∞ F →
    (∀ n ≤ r, iteratedFDeriv ℝ n F 0 = 0) →
    (∀ n > r, ∀ p : Space3 × Space3, ‖p.2‖ ≤ c*l →
      ‖iteratedFDeriv ℝ n F p‖ ≤ (l⁻¹)^k * T n) →
    (∀ n, ∀ p : Space3 × Space3, c*l ≤ ‖p.2‖ →
      ‖iteratedFDeriv ℝ n F p‖ ≤ l^(m n) * T n * (1+‖p‖)^(r+1)) →
    ∀ X : Space3, let R := fun z : Space3 => F (X,z)
      Function.HasTemperateGrowth R ∧
      (1+‖X‖)^j * ‖faceFlatComplexFourier
        (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X)‖ ≤ K * (l⁻¹)^k := by
  let d := r+1
  let a (n : ℕ) := m n + k
  let C : ℝ := max 1 c⁻¹
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  let U (n : ℕ) := T d + T n + T n * C^(a n)
  have hU (n : ℕ) : 0 ≤ U n :=
    add_nonneg (add_nonneg (hT d) (hT n)) (mul_nonneg (hT n) (pow_nonneg hC (a n)))
  obtain ⟨K,hK,hFourier⟩ := pilotGrazingSymbol_bound S hS (fun n => d + a n) U hU (j+d)
  refine ⟨K,hK,?_⟩
  intro l hl g hg F hF hZero hNear hFar X
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let ε := (l⁻¹)^k
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hTaylor := grazingRemainder_near hF r (mul_nonneg hc.le hl₀.le)
    (mul_nonneg hε (hT d)) hZero (hNear d (by dsimp only [d]; omega))
  have hFull (n : ℕ) (p : Space3 × Space3) :
      ‖iteratedFDeriv ℝ n F p‖ ≤ ε * U n * (1+‖p‖)^d * (1+‖p.2‖)^(a n) := by
    have hWeight₁ : 1 ≤ (1+‖p‖)^d := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have hWeight₂ : 1 ≤ (1+‖p.2‖)^(a n) := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    by_cases hp : ‖p.2‖ ≤ c*l
    · have hUn : T n ≤ U n := by
        dsimp only [U]
        linarith only [hT d,mul_nonneg (hT n) (pow_nonneg hC (a n))]
      have hUd : T d ≤ U n := by
        dsimp only [U]
        linarith only [hT n,mul_nonneg (hT n) (pow_nonneg hC (a n))]
      by_cases hn : n ≤ r
      · have hPow : ‖p‖^(d-n) ≤ (1+‖p‖)^d :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
            (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.sub_le _ _))
        calc
          _ ≤ ε * T d * ‖p‖^(d-n) := hTaylor n (hn.trans (Nat.le_succ r)) p hp
          _ ≤ ε * U n * (1+‖p‖)^d := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hUd hε) hPow
              (by positivity) (mul_nonneg hε (hU n))
          _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hε (hU n)) (by positivity)) hWeight₂
      · calc
          _ ≤ ε * T n := hNear n (lt_of_not_ge hn) p hp
          _ ≤ ε * U n := mul_le_mul_of_nonneg_left hUn hε
          _ ≤ _ := (le_mul_of_one_le_right (mul_nonneg hε (hU n)) hWeight₁).trans
            (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hε (hU n)) (by positivity)) hWeight₂)
    · have hBase : l ≤ C * (1 + ‖p.2‖) := by
        calc
          _ ≤ ‖p.2‖ / c := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using le_of_not_ge hp)
          _ = c⁻¹ * ‖p.2‖ := by rw [div_eq_mul_inv,mul_comm]
          _ ≤ _ := mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left zero_le_one)
            (norm_nonneg _) hC
      have hPow : l^(a n) ≤ C^(a n) * (1 + ‖p.2‖)^(a n) := by
        simpa only [mul_pow] using pow_le_pow_left₀ hl₀.le hBase (a n)
      have hScale : ε * l^(a n) = l^(m n) := by
        dsimp only [ε,a]
        rw [pow_add,inv_pow,mul_left_comm (l^k)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ hl₀.ne'),mul_one]
      have hUt : T n * C^(a n) ≤ U n := by
        dsimp only [U]
        linarith only [hT n,hT d]
      calc
        _ ≤ l^(m n) * T n * (1+‖p‖)^d := hFar n p (le_of_not_ge hp)
        _ = (ε * l^(a n)) * T n * (1+‖p‖)^d := by rw [hScale]
        _ ≤ (ε * (C^(a n) * (1+‖p.2‖)^(a n))) * T n * (1+‖p‖)^d := by
          have hTn := hT n
          gcongr
        _ = ε * (T n * C^(a n)) * (1+‖p‖)^d * (1+‖p.2‖)^(a n) := by ring
        _ ≤ _ := by gcongr
  dsimp only
  let R (z : Space3) := F (X,z)
  let δ := ε * (1+‖X‖)^d
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hSlice (n : ℕ) (z : Space3) : ‖iteratedFDeriv ℝ n R z‖ ≤
      δ * U n * (1+‖z‖)^(d+a n) := by
    have hProd : 1 + ‖(X,z)‖ ≤ (1+‖X‖) * (1+‖z‖) := by
      rw [Prod.norm_def]
      have hMax : max ‖X‖ ‖z‖ ≤ ‖X‖ + ‖z‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      nlinarith only [hMax,mul_nonneg (norm_nonneg X) (norm_nonneg z)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n F (X,z)‖ := grazingRemainder_slice hF n X z
      _ ≤ ε * U n * (1+‖(X,z)‖)^d * (1+‖z‖)^(a n) := hFull n (X,z)
      _ ≤ ε * U n * ((1+‖X‖) * (1+‖z‖))^d * (1+‖z‖)^(a n) := by
        have hUn := hU n
        gcongr
      _ = _ := by dsimp only [δ]; rw [mul_pow,pow_add]; ring
  have hR : Function.HasTemperateGrowth R :=
    ⟨hF.comp (contDiff_const.prodMk contDiff_id),fun n => ⟨d+a n, δ * U n, hSlice n⟩⟩
  refine ⟨hR,?_⟩
  change (1+‖X‖)^j * ‖faceFlatComplexFourier
    (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X)‖ ≤ K * ε
  have hFᵣ := hFourier g hg hδ R hR hSlice X
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (1+‖X‖)^d)).mp
  calc
    _ = (1+‖X‖)^(j+d) * ‖faceFlatComplexFourier
        (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X)‖ := by rw [pow_add]; ring
    _ ≤ K * δ := hFᵣ
    _ = _ := by dsimp only [δ]; ring

end QG.Scalar.Measurements.Stations
