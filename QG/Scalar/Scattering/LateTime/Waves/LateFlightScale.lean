import QG.Scalar.Scattering.LateTime.Waves.LateProductLoss

/-! Use the eighth root r of the incident scale. Then b = r³ and
L = r⁻² satisfy the chronological energy tests and each Taylor degree
gains a full power of r. The tolerance is set after the Taylor order. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

theorem late_flight_scale (c : Constants) (n : ℕ) :
    Tendsto (fun r : ℝ => (r^2)⁻¹) (𝓝[>] 0) atTop ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc (0 : ℝ) 1 ∧
        (n : ℝ)*(2*(c.hbar*r^3)) ≤ c.hbar*(1/(r^2)⁻¹) ∧
        ((r^2)⁻¹)^(-1/2:ℝ) = r ∧ r^19 ≤ (r^9)^2/32 := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₂ : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [zero_pow (by decide : 2 ≠ 0)] using ht.pow 2,
      eventually_mem_nhdsWithin.mono fun _ hr => pow_pos (show (0:ℝ) < _ from hr) _⟩
  refine ⟨tendsto_inv_nhdsGT_zero.comp h₂,?_⟩
  have hsmall := ht.const_mul ((n : ℝ)*2)
  rw [mul_zero] at hsmall
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/32),
    hsmall.eventually_le_const zero_lt_one] with r hr hn
  have hr₀ := hr.1
  refine ⟨⟨hr₀,hr.2.le.trans (by norm_num)⟩,?_,?_,?_⟩
  · rw [one_div, inv_inv]
    calc
      _ = ((n:ℝ)*2*r)*(c.hbar*r^2) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg c.quantum.le (sq_nonneg _)) hn
  · rw [← Real.rpow_neg_eq_inv_rpow,
      show -(-1/2:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr₀.le]
  · rw [← pow_mul, show 9*2 = 18 by decide, show (19 : ℕ) = 18+1 by decide,
      pow_succ _ 18, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hr.2.le (by positivity)

/-- For mesh price r⁻ᵖ and Taylor order k, m bounds the cost of
the entire weighted sum. A further d powers pay for the approximation. -/
theorem late_flight_price (n p k d : ℕ) (hk : d+p ≤ k+1)
    {K H B : ℝ} (hK : 1 ≤ K) (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {r w : ℝ}, r ∈ Ioc (0 : ℝ) 1 → w ≤ K/r^p →
      let m := p + (p*n+9*lateProductCost n k)
      let D := K/r^p
      let L := D^n/(r^9)^lateProductCost n k
      w*(H*D^n/(r^9)^lateProductCost n k) ≤ C/r^m ∧
      B*(K*r^d) + w*(H*(L*r^(m+d) + r^(k+1))) ≤ C*r^d := by
  let C := B*K + K*H*(K^n + 1)
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨C,by unfold C; positivity,?_⟩
  intro r w hr hw m D L
  have hr₀ := hr.1
  let j := p*n+9*lateProductCost n k
  have hL : L = K^n/r^j := by
    dsimp only [L,D,j]
    rw [div_pow, ← pow_mul, ← pow_mul, div_div, ← pow_add]
  have hL₀ : 0 ≤ L := by rw [hL]; positivity
  have hs : L*r^(m+d) = K^n*r^(d+p) := by
    change L*r^(p+j+d) = _
    rw [hL,show p+j+d = j+(d+p) by omega,pow_add r j (d+p),← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hr₀.ne')]
  have hD₀ : 0 ≤ D := by unfold D; positivity
  constructor
  · rw [mul_div_assoc H]
    calc
      w * (H*L) ≤ K/r^p * (H*L) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = K*H*K^n/r^m := by
        change _ = _ / r^(p+j)
        rw [hL,pow_add]
        ring
      _ ≤ C/r^m := div_le_div_of_nonneg_right (by
        unfold C
        nlinarith only [mul_nonneg hB hK₀.le, mul_nonneg hK₀.le hH]) (by positivity)
  · have he : r^(k+1) ≤ r^(d+p) := pow_le_pow_of_le_one hr₀.le hr.2 hk
    rw [hs]
    calc
      _ ≤ B*(K*r^d) + K/r^p*(H*(K^n*r^(d+p)+r^(d+p))) :=
        add_le_add le_rfl (mul_le_mul hw (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl he) hH) (by positivity) (by positivity))
      _ = C*r^d := by
        unfold C
        rw [pow_add]
        field_simp

end QG.Scalar.Scattering
