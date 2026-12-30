import QG.Scalar.Fields.Newton.Cubic.NewtonCubicRemainder
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRight
import QG.Scalar.Fields.Transfers.MovingOrderedGraph

/-! Sum the operator remainders on the actual incident ball before
taking their low spectral part. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem cubic_budget_rates :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℝ, 0 ≤ n → n ≤ L^(1/64:ℝ) →
      let A := L^(1/32:ℝ)
      n*(L^2*A) ≤ L^3 ∧ n*(6*A^3) ≤ L^(1/8:ℝ) ∧
      n*(100*A^3/L) ≤ L^(-7/8:ℝ) ∧ L^(1/8:ℝ)*L^(1/4:ℝ) + L^(1/4:ℝ) ≤ L ∧
      2*L⁻¹ + L⁻¹ ≤ L^(-31/32:ℝ)/8 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).eventually_ge_atTop 100]
    with L hL late n _ hn A
  have hL₀ := zero_lt_one.trans_le hL
  have hA : 0 < A := by unfold A; positivity
  have hRate : n*(100*A^3) ≤ L^(1/8:ℝ) := by
    calc
      _ ≤ L^(1/64:ℝ)*(L^(1/64:ℝ)*A^3) := by gcongr
      _ = _ := by
        unfold A
        rw [← Real.rpow_mul_natCast hL₀.le,← Real.rpow_add hL₀,← Real.rpow_add hL₀]
        norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ L^2*A)).trans ?_
    unfold A
    rw [← Real.rpow_natCast L 2,← Real.rpow_natCast L 3,← Real.rpow_add hL₀,← Real.rpow_add hL₀]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  · refine le_trans ?_ hRate
    gcongr
    norm_num
  · rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right hRate hL₀.le).trans_eq ?_
    rw [div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add hL₀]
    norm_num
  · rw [← Real.rpow_add hL₀]
    calc
      _ ≤ L^(3/8:ℝ)+L^(3/8:ℝ) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
      _ ≤ L^(5/8:ℝ)*L^(3/8:ℝ) := by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_right
          (((by norm_num : (2:ℝ) ≤ 100).trans late).trans
            (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))) (by positivity)
      _ = L := by rw [← Real.rpow_add hL₀]; norm_num
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),show (2*L⁻¹ + L⁻¹)*8 = 24*L⁻¹ by ring]
    calc
      _ ≤ L^(1/32:ℝ)*L⁻¹ := mul_le_mul_of_nonneg_right
        (((by norm_num : (24:ℝ) ≤ 100).trans late).trans
          (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))) (by positivity)
      _ = _ := by rw [← Real.rpow_neg_one,← Real.rpow_add hL₀]; norm_num

/-- Absorb the part of the summed remainder with small shifted power
into the second coefficient. The doubled-power price increases by one,
also for data of norm as large as the incident graph budget. -/
theorem newton_cubic_budget {H : Hilbert} {J : Spectrum H} (hJ : J.nonnegative)
    {m : ℕ} (hm : 16 ≤ m) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (s.card:ℝ) ≤ L^(1/64:ℝ) →
      let p := ((m+m:ℕ):ℝ)
      let A := L^(1/32:ℝ)
      ∀ {v y : H.E}, Graph (J.power p) v y → ‖y‖ ≤ L^(1/4:ℝ) →
      ∀ (a : ℕ → ℝ) (q e : ℕ → movingEnergyCore J) (b : ℕ → ℝ),
      (∀ i ∈ s, |a i| ≤ L^2*A ∧
        ‖movingCorePower J m (q i)‖ ≤ 6*A^3*‖y‖ ∧
        ‖movingCorePower J m (e i)‖ ≤ (100*A^3/L)*‖y‖ ∧
        ∀ u, Graph (J.power (p+p)) v u → |(⟪u,(q i).val⟫_ℂ).im| ≤ b i*‖y‖^2) →
      |∑ i ∈ s, a i| ≤ L^3 ∧
      ∃ r : H.E, J.graphBound 16 r L ∧
        (∀ u, Graph (J.power (p+p)) v u →
          |(⟪u,r⟫_ℂ).im| ≤ ((∑ i ∈ s, b i)+1)*‖y‖^2) ∧
        2*L⁻¹ + ‖((∑ i ∈ s, (q i).val) + ∑ i ∈ s, (e i).val) - r‖ ≤ L^(-31/32:ℝ)/8 := by
  filter_upwards [cubic_budget_rates,eventually_ge_atTop (1:ℝ)]
    with L rates hL s hs p A v y hy hY a q e b price
  obtain ⟨scalar,second,tail,small,error⟩ := rates _ (Nat.cast_nonneg _) hs
  have hL₀ := zero_lt_one.trans_le hL
  have sumGraph (u : ℕ → movingEnergyCore J) {B C : ℝ}
      (hB : (s.card:ℝ)*B ≤ C) (hu : ∀ i ∈ s, ‖movingCorePower J m (u i)‖ ≤ B*‖y‖) :
      J.graphBound m (∑ i ∈ s, (u i).val) (C*‖y‖) := by
    have h := movingCorePower_graph J m (∑ i ∈ s, u i)
    rw [Submodule.coe_sum,map_sum] at h
    refine ⟨_,h,(norm_sum_le _ _).trans ((Finset.sum_le_sum hu).trans ?_)⟩
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hq := sumGraph q second (fun i hi => (price i hi).2.1)
  have he := sumGraph e tail (fun i hi => (price i hi).2.2.1)
  obtain ⟨r,hr,form,rest⟩ := newton_cubic_remainder hJ hm hL hy hY he
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i hi => (price i hi).1)).trans ?_),
    (∑ i ∈ s, (q i).val) + r,?_,?_,?_⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact scalar
  · obtain ⟨x,hx,hX⟩ := hq
    obtain ⟨x',hx',hX'⟩ := powerMono hJ (by exact_mod_cast hm : (16:ℝ) ≤ m) hx
    obtain ⟨z,hz,hZ⟩ := hr
    refine ⟨x'+z,graphMem.mpr ((J.power 16).graph.add_mem (graphMem.mp hx') (graphMem.mp hz)),
      (norm_add_le ..).trans ((add_le_add (hX'.trans hX) hZ).trans ?_)⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hY (by positivity)) hY).trans small
  · intro u hu
    rw [inner_add_right,inner_sum,Complex.add_im,Complex.im_sum,add_mul,one_mul,Finset.sum_mul]
    exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun i hi => (price i hi).2.2.2 u hu)) (form _ hu))
  · rw [add_sub_add_left_eq_sub]
    exact (add_le_add le_rfl rest).trans error

end QG.Scalar.Fields
