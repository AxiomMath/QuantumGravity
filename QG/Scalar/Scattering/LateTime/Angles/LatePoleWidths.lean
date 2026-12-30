import QG.Scalar.Scattering.LateTime.Angles.LateOrdinaryImages
import QG.Scalar.Scattering.LateTime.Angles.LatePairLogRow
import QG.Scalar.Scattering.LateTime.Angles.LateAngularBroad

/-! Individual angular bounds and uniform pole widths for the adjusted pair blocks. -/

noncomputable section

open Filter Set
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private SmoothMixedCollision.late_physical_profile from QG.Scalar.Scattering.LateTime.Angles.LatePairLogRow

private theorem lateAngularBound_raiseFloor {K : KernelRS 2 2} {δ ε e B : ℝ}
    (h : LateAngularBound K δ e B) (hle : δ ≤ ε) : LateAngularBound K ε e B := by
  intro p q ht hq hp i j
  exact h p q ht ⟨hq.energy, hle.trans hq.mass, fun a => hle.trans (hq.leg a)⟩
    (fun a => hle.trans (hp a)) i j

theorem SmoothMixedCollision.late_pole_widths {c : Constants} {A : CollisionData} {s : ℝ}
    (D : SmoothMixedCollision c A s) :
    ∃ e ∈ Ioo (0:ℝ) 1, ∀ (a : ℕ) (T : ℝ), 1 ≤ T →
      ∃ b : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ α ∈ Ioc (0:ℝ) ε,
      ∀ K ∈ latePositiveBands (adjusted A D.adjustment) c canonicalActiveBands 0 0,
        (∀ r > (0:ℝ), ∃ η ∈ Ioc (0:ℝ) r, ∃ B, LateAngularBound K η e B) ∧
        (LateAngularBound K (ε^25) e (α^b)⁻¹ ∨
          ∃ ρ ≥ (0:ℝ), T/ε*(ε^a)⁻¹*ρ ≤ α ∧
            ∀ (p q : Shell 2) (i j : Spins 2), K p q i j ≠ 0 → pairDistance p q i j ≤ ρ^2) := by
  obtain ⟨_, M, hM, hProfile⟩ := SmoothMixedCollision.late_physical_profile D 0
  have hAdjust : ∀ ξ ∈ Ioc (0:ℝ) (1/2), |(adjusted A D.adjustment).adjust ξ| ≤ M := by
    intro ξ hξ
    have hlog : Real.log ξ < 0 := Real.log_neg hξ.1 (hξ.2.trans_lt (by norm_num))
    simpa only [adjusted, iteratedDeriv_zero, Real.exp_log hξ.1, Real.norm_eq_abs]
      using hProfile 0 le_rfl (Real.log ξ) hlog
  obtain ⟨e, he, m, hBroad⟩ := late_angular_broad (adjusted A D.adjustment) c
    (D.solution.preparation D.adjustment).2.1 hM hAdjust
  obtain ⟨R, hR, hBroad⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hBroad
  obtain ⟨l, L, hl, hlL, hSupport⟩ := canonicalActiveBands.support
  have hL := hl.trans_le hlL
  refine ⟨e, he, ?_⟩
  intro a T hT
  have hT₀ := zero_lt_one.trans_le hT
  let n := a+3
  let N := 25+2*n+1
  refine ⟨N*m, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT hR,
    Ioc_mem_nhdsGT (div_pos one_pos hT₀), Ioc_mem_nhdsGT (div_pos one_pos hL)]
    with ε hε hεR hεT hεL α hα K hK
  have hTε : T*ε ≤ 1 := mul_comm ε T ▸ (le_div_iff₀ hT₀).mp hεT.2
  have hLε : L*ε ≤ 1 := mul_comm ε L ▸ (le_div_iff₀ hL).mp hεL.2
  have hα₁ := hα.2.trans hε.2
  obtain ⟨k, rfl⟩ := hK
  have hk : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  generalize k/2 = j at hk
  rcases hk with rfl | rfl
  · have hd : 0 < dyad j := by unfold dyad; positivity
    refine ⟨?_, ?_⟩
    · intro r hr
      let η := min r (min R (dyad j))
      have hη : 0 < η := lt_min hr (lt_min hR hd)
      have hηR : η ≤ R := (min_le_right _ _).trans (min_le_left _ _)
      have hηd : η ≤ dyad j := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨η, ⟨hη, min_le_left _ _⟩, (η^m)⁻¹, hBroad ⟨hη, hηR⟩ j hηd⟩
    · let δ := α^N
      have hδ₀ : 0 < δ := pow_pos hα.1 _
      have hδ : δ ≤ ε^25 := calc
        δ ≤ α^25 := pow_le_pow_of_le_one hα.1.le hα₁ (by dsimp only [N]; omega)
        _ ≤ ε^25 := pow_le_pow_left₀ hα.1.le hα.2 _
      have hεPow : ε^25 ≤ ε := by
        simpa only [pow_one] using pow_le_pow_of_le_one hε.1.le hε.2 (by decide : 1 ≤ 25)
      have hδR : δ ≤ R := hδ.trans (hεPow.trans hεR.2)
      by_cases hband : δ ≤ dyad j
      · left
        have h := lateAngularBound_raiseFloor (hBroad ⟨hδ₀, hδR⟩ j hband) hδ
        simpa only [δ, pow_mul] using h
      · right
        have hband := lt_of_not_ge hband
        have hj : j ≠ 0 := by
          rintro rfl
          simp only [dyad, pow_zero] at hband
          exact (not_lt_of_ge (pow_le_one₀ hα.1.le hα₁)) hband
        refine ⟨α^n, pow_nonneg hα.1.le _, ?_, ?_⟩
        · have hρ : α^n ≤ α*ε^(a+2) := calc
            α^n = α*α^(a+2) := by rw [show n = (a+2)+1 by omega, pow_succ, mul_comm]
            _ ≤ α*ε^(a+2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.1.le hα.2 _) hα.1.le
          have hPrice : 0 ≤ T/ε*(ε^a)⁻¹ :=
            mul_nonneg (div_nonneg hT₀.le hε.1.le) (inv_nonneg.mpr (pow_nonneg hε.1.le _))
          calc
            T/ε*(ε^a)⁻¹*α^n ≤ T/ε*(ε^a)⁻¹*(α*ε^(a+2)) :=
              mul_le_mul_of_nonneg_left hρ hPrice
            _ = T*ε*α := by
              rw [pow_add, pow_two]
              calc
                T/ε*(ε^a)⁻¹*(α*(ε^a*(ε*ε))) =
                    T/ε*((ε^a)⁻¹*ε^a)*(ε*ε)*α := by ring
                _ = T*ε*α := by
                  rw [inv_mul_cancel₀ (pow_ne_zero _ hε.1.ne'), mul_one, ← mul_assoc,
                    div_mul_cancel₀ _ hε.1.ne']
            _ ≤ α := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hTε hα.1.le
        · intro p q i j' hne
          change block canonicalActiveBands (adjusted A D.adjustment) c (2*j+1) 2 2
            p q i j' ≠ 0 at hne
          rw [block_original] at hne
          have hweight : canonicalActiveBands.angular j (pairDistance p q i j') ≠ 0 := by
            intro hz
            apply hne
            change (canonicalActiveBands.angular j (pairDistance p q i j') : ℂ) *
              pairKernel (adjusted A D.adjustment) c true p q i j' = 0
            simp [hz]
          have hs := ((hSupport j _ hweight).2).resolve_left hj
          have hδWidth : δ ≤ α*(α^n)^2 := calc
            δ ≤ α^(2*n+1) := pow_le_pow_of_le_one hα.1.le hα₁ (by dsimp only [N]; omega)
            _ = α*(α^n)^2 := by rw [pow_succ, Nat.mul_comm 2 n, pow_mul, mul_comm]
          calc
            pairDistance p q i j' ≤ L*dyad j := hs
            _ ≤ L*(α*(α^n)^2) := mul_le_mul_of_nonneg_left (hband.le.trans hδWidth) hL.le
            _ = (L*α)*(α^n)^2 := by rw [mul_assoc]
            _ ≤ (α^n)^2 := by
              simpa only [one_mul] using
                mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_left hα.2 hL.le).trans hLε) (sq_nonneg (α^n))
  · dsimp only
    rw [block_other]
    change (∀ r > (0:ℝ), ∃ η ∈ Ioc (0:ℝ) r, ∃ B, LateAngularBound (0 : KernelRS 2 2) η e B) ∧
      (LateAngularBound (0 : KernelRS 2 2) (ε^25) e (α^(N*m))⁻¹ ∨ _)
    refine ⟨?_, Or.inr ⟨0, le_rfl, ?_, ?_⟩⟩
    · intro r hr
      refine ⟨r, ⟨hr, le_rfl⟩, 0, ?_⟩
      intro p q _ _ _ i j
      simp
    · simpa only [mul_zero] using hα.1.le
    · intro p q i j hne
      exact (hne rfl).elim

end QG.Scalar.Scattering
