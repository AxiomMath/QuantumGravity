import QG.Scalar.Integration.Emission.RegisteredSignedWait
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnEntry

/-! A centred free energy graph bounds the true low-energy projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Laboratory (newton_projected_power)
open private turn_graph_tail from QG.Scalar.Laboratory.Newton.Shear.NewtonTurnEntry
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem centred_free_cut {H : Hilbert} {E : Spectrum H} {R d : ℝ}
    (hR : 0 < R) (hd : 2*R ≤ d) {v g : H.E} (hg : Graph E.operator v g) :
    ‖E.P (Iic R) v‖ ≤ R⁻¹ * ‖g - d • v‖ := by
  let f (e : ℝ) : ℂ := (e - d : ℝ)
  have hf : Measurable f := (measurable_id.sub_const d).complex_ofReal
  have hGraph : Graph (E.mult f) v (g - d • v) := by
    simpa only [f, ← sub_eq_add_neg, neg_smul] using (shiftGraph E (-d) v g).mpr hg
  have hBB := indBB (measurableSet_Iic (a := R))
  have hDom (e : ℝ) : ‖ind (Iic R) e‖ ≤ R⁻¹ * ‖f e‖ := by
    by_cases he : e ∈ Iic R
    · have he' : e ≤ R := he
      have hGap : R ≤ d - e := by linarith only [hd, he']
      dsimp only [f]
      rw [show ind (Iic R) e = 1 by simp [ind, he], norm_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith only [hR, hGap]), ← div_eq_inv_mul,
        le_div_iff₀ hR, one_mul]
      simpa only [neg_sub] using hGap
    · rw [show ind (Iic R) e = 0 by simp [ind, he], norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg _)
  obtain ⟨z, hz, hzN⟩ := graphOfDomination hBB.1 hf hGraph (inv_nonneg.mpr hR.le)
    (Eventually.of_forall hDom)
  rw [graphUnique hz (graphBounded E hBB v), boundedInd E measurableSet_Iic] at hzN
  exact hzN

set_option maxHeartbeats 1200000 in
/-- A centre at least linear in the scale excludes the true square-root
energy cut at the stated norm rate. The threshold is uniform in the vector,
graph output and centre. -/
theorem newton_low_separation {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) (ho : QG.Scalar.Integration.RegisteredCutOrders x)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ (u g : x.H.E) (d : ℝ), b*L ≤ d →
      Graph x.F.energy.operator (x.J.symm u) g →
      ‖g - d • x.J.symm u‖ ≤ L^(1/32:ℝ) → ‖u‖ ≤ 1 →
      ‖x.D.energy.P (Iic (L^(1/2:ℝ))) u‖ ≤ L^(-15/16:ℝ) := by
  obtain ⟨C, hC, inverse⟩ := ho.inverse 12 (by norm_num)
  have hOrder : QG.Scalar.Integration.lateInverseOrder (12:ℝ) = 20 := by norm_num [QG.Scalar.Integration.lateInverseOrder]
  rw [hOrder] at inverse
  let β := b/2
  have hβ : 0 < β := div_pos hb zero_lt_two
  let K := C * (2:ℝ)^(20:ℝ) / β^(12:ℝ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hDecay := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/32)).const_mul β⁻¹).add
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 17/16)).const_mul K)
  simp only [mul_zero, add_zero] at hDecay
  filter_upwards [eventually_ge_atTop (1:ℝ), hDecay.eventually_le_const zero_lt_one]
    with L hL hSmall
  intro u g d hd hg hResidual hu
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let t := L^(1/2:ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hL₀.le _
  let R := β * L
  have hR : 0 < R := mul_pos hβ hL₀
  have hdR : 2*R ≤ d := by
    calc
      2*R = b*L := by dsimp only [R, β]; ring
      _ ≤ d := hd
  let E := (S.fock c.hbar).energy
  have hE : E = x.F.energy := congrArg Fock.energy hFree.symm
  let y := x.D.energy.P (Iic t) u
  let v := x.J.symm u
  let w := x.J.symm y
  let P := E.P (Iic R)
  let Q := E.P (Ioi R)
  have hy : x.D.energy.P (Iic t) y = y := by
    simpa only [inter_self, mul_apply_eq_comp, y] using
      (DFunLike.congr_fun
        (x.D.energy.inter (Iic t) (Iic t) measurableSet_Iic measurableSet_Iic) u).symm
  obtain ⟨z, hz, hzN⟩ := newton_projected_power x.D.positive
    (by norm_num : (0:ℝ) ≤ 20) ht y
  rw [hy] at hz
  obtain ⟨a, ha, haN⟩ := inverse y z hz
  have hGraph : E.graphBound 12 w ((C * (1+t)^(20:ℝ)) * ‖y‖) := by
    rw [hE]
    refine ⟨a, ha, haN.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hzN hC
  have hPrice : C * (1+t)^(20:ℝ) ≤ (K * L^(-2:ℝ)) * (1+R)^(12:ℝ) := calc
    _ ≤ C * (2*t)^(20:ℝ) := by
      have ht₁ : 1 ≤ t := Real.one_le_rpow hL (by norm_num)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by linarith only [ht₁]) (by norm_num)) hC
    _ = (C * (2:ℝ)^(20:ℝ)) * L^(10:ℝ) := by
      rw [Real.mul_rpow zero_le_two ht, show t^(20:ℝ) = L^(10:ℝ) by
        dsimp only [t]
        rw [← Real.rpow_mul hL₀.le]
        norm_num, mul_assoc]
    _ = (K * L^(-2:ℝ)) * R^(12:ℝ) := by
      rw [show R^(12:ℝ) = β^(12:ℝ) * L^(12:ℝ) from Real.mul_rpow hβ.le hL₀.le]
      calc
        _ = (K * β^(12:ℝ)) * (L^(-2:ℝ) * L^(12:ℝ)) := by
          rw [← Real.rpow_add hL₀, show (-2:ℝ) + 12 = 10 by norm_num]
          dsimp only [K]
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hβ _).ne']
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hR.le (by linarith) (by norm_num)) (by positivity)
  have hTail : ‖Q w‖ ≤ (K * L^(-2:ℝ)) * ‖y‖ := by
    refine turn_graph_tail (by norm_num) hR.le ?_ hGraph
    exact (mul_le_mul_of_nonneg_right hPrice (norm_nonneg y)).trans_eq (mul_right_comm _ _ _)
  have hLow : ‖P v‖ ≤ R⁻¹ * L^(1/32:ℝ) := by
    have hg' : Graph E.operator v g := by rw [hE]; exact hg
    exact (centred_free_cut hR hdR hg').trans
      (mul_le_mul_of_nonneg_left hResidual (inv_nonneg.mpr hR.le))
  have hBudget : R⁻¹ * L^(1/32:ℝ) + K * L^(-2:ℝ) ≤ L^(-15/16:ℝ) := by
    have hLowRate : R⁻¹ * L^(1/32:ℝ) =
        (β⁻¹ * L^(-(1/32):ℝ)) * L^(-15/16:ℝ) := by
      calc
        _ = β⁻¹ * (L⁻¹ * L^(1/32:ℝ)) := by
          dsimp only [R]
          rw [mul_inv_rev]
          ring
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_neg_one L, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
          congr 1
          norm_num
    have hHighRate : K * L^(-2:ℝ) = (K * L^(-(17/16):ℝ)) * L^(-15/16:ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hL₀]
      congr 1
      norm_num
    rw [hLowRate, hHighRate, ← add_mul]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hL₀.le _) hSmall
  have hSplit : P v + Q v = v := by
    simpa only [P, Q, compl_Iic] using outer_projection_compl E (measurableSet_Iic (a := R)) v
  have hSelf : IsSelfAdjoint Q := E.symm (Ioi R) measurableSet_Ioi
  have hMove : ⟪Q w, v⟫_ℂ = ⟪w, Q v⟫_ℂ := by
    simpa only [hSelf.adjoint_eq] using Q.adjoint_inner_left v w
  have hPair : ‖⟪w,v⟫_ℂ‖ = ‖y‖^2 := by
    rw [show ⟪w,v⟫_ℂ = ⟪y,u⟫_ℂ from x.J.symm.inner_map_map y u, norm_inner_symm]
    let ev : Events x.H ℝ := ⟨x.D.energy.P, x.D.energy.unit, x.D.energy.symm, x.D.energy.inter⟩
    change ‖⟪u, ev.P (Iic t) u⟫_ℂ‖ = ‖ev.P (Iic t) u‖^2
    rw [ev.expect measurableSet_Iic, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hwNorm : ‖w‖ = ‖y‖ := x.J.symm.norm_map y
  have hvNorm : ‖v‖ ≤ 1 := (x.J.symm.norm_map u).le.trans hu
  have hOverlap : ‖y‖^2 ≤ L^(-15/16:ℝ) * ‖y‖ := calc
    _ = ‖⟪w,v⟫_ℂ‖ := hPair.symm
    _ = ‖⟪w, P v⟫_ℂ + ⟪Q w, v⟫_ℂ‖ := by rw [hMove, ← inner_add_right, hSplit]
    _ ≤ ‖w‖ * ‖P v‖ + ‖Q w‖ * ‖v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖y‖ * (R⁻¹ * L^(1/32:ℝ)) + (K * L^(-2:ℝ)) * ‖y‖ := by
      rw [hwNorm]
      exact add_le_add (mul_le_mul_of_nonneg_left hLow (norm_nonneg _))
        ((mul_le_of_le_one_right (norm_nonneg _) hvNorm).trans hTail)
    _ = (R⁻¹ * L^(1/32:ℝ) + K * L^(-2:ℝ)) * ‖y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBudget (norm_nonneg _)
  change ‖y‖ ≤ _
  rcases eq_or_lt_of_le (norm_nonneg y) with hZero | hyPos
  · exact hZero.ge.trans (Real.rpow_nonneg hL₀.le _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hOverlap) hyPos

end QG.Scalar.Fields
