import QG.Scalar.Scattering.LateTime.Waves.LateManyAction
import QG.Scalar.Scattering.LateTime.Waves.LateManyFree

/-! Rescale the internal parameter of a finite product at the exact
observation date. The output size exponent is fixed before asking for
the gain in variation. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {N M : ℕ} {T : Op x.H}

/-- Power losses in the initial profiles can be taken in the incident
scale r, even when the observation is arbitrarily late relative to r. -/
theorem LateManyAction.phase (h : LateManyAction x N M T) (p m k : ℕ) :
    ∃ E > (0 : ℝ), ∃ h : ℕ, ∀ H ≥ h, ∀ C ≥ (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {σ t : ℝ}, σ ∈ Ioc 0 ((r^8)^H) → |t| = (σ^H)⁻¹ →
        1 ≤ |t| * (r^m)^24 ∧
        ∀ u, LateManyWave x N t E (C/r^p) (C/r^p) u →
          ∃ v, ‖x.F.free (-t) (T u) - v‖ ≤ r^k ∧
            LatePhaseWave x M true t σ⁻¹ (σ^(H-17))⁻¹ v := by
  obtain ⟨E,hE,hE'⟩ := h 1 one_pos
  obtain ⟨q,hq⟩ := hE' 1 1
  let Q := q+1
  obtain ⟨l,hl⟩ := hq (Q*17)
  let J := p+1+m*24+k
  refine ⟨E,hE,J*Q+l+18,?_⟩
  intro H hH C hC
  have hQ : 1 ≤ Q := Nat.succ_pos _
  have hH' : H ≤ Q*H := Nat.le_mul_of_pos_left H hQ
  obtain ⟨ε,hε,hact⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hl (Q*H) (by omega))
  filter_upwards [Ioc_mem_nhdsGT hε,Ioc_mem_nhdsGT one_pos,
    Ioc_mem_nhdsGT (inv_pos.mpr (show 0 < C+1 by positivity))] with r hr hr₁ hC' σ t hσ ht
  have hr₀ := hr.1
  let s := σ ^ (Q : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos hσ.1 _
  have he : s^Q = σ := Real.rpow_inv_natCast_pow hσ.1.le (by omega)
  have hsJ : s ≤ r^J := by
    apply le_of_pow_le_pow_left₀ (show Q ≠ 0 by omega) (by positivity)
    rw [he,← pow_mul]
    refine hσ.2.trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr₀.le hr₁.2 (by omega)
  have hsr : s ≤ r := hsJ.trans (by
    simpa only [pow_one] using pow_le_pow_of_le_one hr₀.le hr₁.2
      (show 1 ≤ J by unfold J; omega))
  have hs₁ := hsr.trans hr₁.2
  have htime : |t| = (s^(Q*H))⁻¹ := by rw [pow_mul,he,ht]
  have ht₁ : 1 ≤ |t| * r^(m*24) := by
    have hs' : s^(Q*H) ≤ s := by
      simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁
        (show 1 ≤ Q*H by omega)
    rw [htime]
    exact (inv_mul_cancel₀ (pow_ne_zero (Q*H) hs.ne')).symm.trans_le
      (mul_le_mul_of_nonneg_left (hs'.trans (hsJ.trans
        (pow_le_pow_of_le_one hr₀.le hr₁.2 (by unfold J; omega)))) (by positivity))
  refine ⟨by rwa [← pow_mul],?_⟩
  intro u hu
  have hsize : C/r^p ≤ s⁻¹ := by
    have hCr : C ≤ r⁻¹ :=
      (le_add_of_nonneg_right zero_le_one).trans
        (by simpa only [inv_inv] using inv_anti₀ hr₀ hC'.2)
    calc
      _ ≤ r⁻¹/r^p := div_le_div_of_nonneg_right hCr (by positivity)
      _ = (r^(p+1))⁻¹ := by rw [pow_succ,mul_inv_rev,div_eq_mul_inv]
      _ ≤ _ := inv_anti₀ hs (hsJ.trans (pow_le_pow_of_le_one hr₀.le hr₁.2
        (by unfold J; omega)))
  have hlip : s⁻¹ ≤ |t| * s^l := by
    rw [htime]
    calc
      _ = (s^(l+1))⁻¹ * s^l := by rw [pow_succ,mul_inv_rev,mul_assoc,inv_mul_cancel₀
          (pow_ne_zero _ hs.ne'),mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs₁ (by omega))) (by positivity)
  obtain ⟨v,hv,hw⟩ := hact (show s ∈ Ioc 0 ε from ⟨hs,hsr.trans hr.2⟩)
    t htime u (hu.mono le_rfl (by rwa [pow_one]) (hsize.trans hlip))
  refine ⟨x.F.free (-t) v,?_,(hw.free).mono ?_ ?_⟩
  · rw [← map_sub,free_norm]
    rw [pow_one] at hv
    exact hv.trans (hsJ.trans (pow_le_pow_of_le_one hr₀.le hr₁.2 (by unfold J; omega)))
  · rw [← he]
    exact inv_anti₀ (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs₁ (Nat.le_succ q))
  rw [pow_mul,he,ht]
  have hσ₀ : σ ≠ 0 := hσ.1.ne'
  have hexp : σ^H = σ^(H-17)*σ^17 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [hexp,mul_inv, mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hσ₀),mul_one]

end QG.Scalar.Scattering
