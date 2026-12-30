import QG.Scalar.Dynamics.Radiation.Shares.BroadCuts

/-! Third energy graph of the error from cutting a broad displaced column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

/-- The simultaneous broad cut keeps all three support caps and supplies
a third graph for the difference from the original column. -/
theorem BroadInputs.restore {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {a : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (ha : BroadCentre c L a) (h : BroadInputs x L R D v) :
    ∀ᶠ n in atTop,
      let w := pulseLabFrame x S (L n) (a n) (v n)
      let l := L n
      ∃ u : x.H.E, ‖w-u‖ ≤ l^(-20 : ℝ)*D n ∧
        x.F.energy.graphBound 3 (w-u) ((l^(-20 : ℝ)*D n)*(l^8)^3) ∧
        ‖u‖ ≤ D n ∧ RareReturnLegCap x (l^(-(57/100) : ℝ)) u ∧
        boundedEnergy x (l^(201/200 : ℝ)) u ∧
        BroadHighCap x (l^(1/100 : ℝ)/l) (l^(1/100 : ℝ)*R n/l) u := by
  obtain ⟨C,hC,hMoment⟩ := h.moment S hF hL ha 3
  have hCuts := h.cuts S hF hL ha (δ := 1/100) (ξ := 1/100) (p := 20)
    (by norm_num) (by norm_num) (by norm_num)
  have hPower : Tendsto (fun l : ℝ => l^(1/2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hGrow := hL.eventually (hPower.eventually_ge_atTop (C+8))
  filter_upwards [hL.eventually_ge_atTop 1, hGrow, hCuts, hMoment]
    with n hl hLarge hCut hGraph
  intro w l
  obtain ⟨u,huDist,huNorm,huLeg,huEnergy,huHigh⟩ := hCut
  obtain ⟨z,hz,hzNorm⟩ := hGraph
  let E := x.F.energy
  let A := l^(201/200 : ℝ)
  have hlpos : 0 < l := zero_lt_one.trans_le hl
  have hA : 1 ≤ A := Real.one_le_rpow hl (by norm_num)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hD : 0 ≤ D n := (norm_nonneg _).trans huNorm
  have hE : E.nonnegative := by
    dsimp only [E]
    rw [hF]
    exact (S.energyScale c.quantum).nonnegative
  have huFix : E.P (Iic A) u = u := huEnergy
  have huLaw : ∀ᵐ e ∂E.law u, e ≤ A := by
    conv in E.law u => rw [← huFix, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  obtain ⟨q,hq,hqNorm⟩ := positivePower_of_upper_support E hE
    (by norm_num : (0 : ℝ) ≤ 3) hA₀ huLaw
  have hqPrice : ‖q‖ ≤ (1+A)^3*D n := by
    rw [Real.rpow_ofNat] at hqNorm
    exact hqNorm.trans (mul_le_mul_of_nonneg_left huNorm (by positivity))
  have hAprice : (1+A)^3 ≤ 8*l^(7/2 : ℝ) := calc
    _ ≤ (2*A)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hA]) _
    _ = 8*l^((201/200)*3 : ℝ) := by
      dsimp only [A]
      rw [mul_pow, ← Real.rpow_natCast (l^(201/200 : ℝ)) 3, ← Real.rpow_mul hlpos.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
      (by norm_num)
  have hPrice : C*l^3+(1+A)^3 ≤ l^4 := calc
    _ ≤ C*l^(7/2 : ℝ) + 8*l^(7/2 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) hC) hAprice
    _ = (C+8)*l^(7/2 : ℝ) := by ring
    _ ≤ l^(1/2 : ℝ)*l^(7/2 : ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hlpos.le _)
    _ = _ := by
      rw [← Real.rpow_add hlpos, ← Real.rpow_natCast l 4]
      congr 1
      norm_num
  have hRate : l^(-20 : ℝ)*(l^8)^3 = l^4 := by
    rw [← pow_mul, ← Real.rpow_natCast l (8*3), ← Real.rpow_add hlpos, ← Real.rpow_natCast l 4]
    congr 1
    norm_num
  refine ⟨u,huDist,⟨z-q,graphSub hz hq,?_⟩,huNorm,huLeg,huEnergy,huHigh⟩
  calc
    _ ≤ C*D n*l^3 + (1+A)^3*D n := (norm_sub_le _ _).trans (add_le_add hzNorm hqPrice)
    _ = (C*l^3+(1+A)^3)*D n := by ring
    _ ≤ l^4*D n := mul_le_mul_of_nonneg_right hPrice hD
    _ = _ := by rw [mul_right_comm (l^(-20 : ℝ)) (D n), hRate]

end QG.Scalar.Dynamics.Radiation
