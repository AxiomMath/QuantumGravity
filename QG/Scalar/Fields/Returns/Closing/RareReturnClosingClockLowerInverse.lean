import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockRadialAlgebra
import QG.Scalar.Fields.Returns.Closing.RareReturnRegisteredSplittingCarry

/-! Uniform comoving propagation by the original inverse registration. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering Canonical LogMass RadialGroup QG.Spectral
open private rareReturn_group_symm from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}

/-- The original shift and splice at time minus one preserve every
nonnegative homogeneous energy graph on the reducing lower interval. -/
theorem rareReturn_closing_radial_inverse_homogeneous
    (R : RadialProduct.Data p A f)
    (G : LowerClockGatedOperator p A R.ϑ R.bands (c.mass * R.M.B))
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {full : Bool} (g : GeneratorLaw p A full)
    (hscreen : OccupationRadialRestScreen x R.ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass/2)
    (hShift : R.low.shifts = hardShiftData c hB hhalf)
    {D M q : ℝ} (hD : 0 ≤ D) (hcut : ∀ t, |R.ϑ.value t| ≤ D) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hprice : ∀ n (u : collisionCoreSubmodule x) y, boundedEnergy x (c.mass * R.M.B) u →
      finiteCount x n u → Graph x.K.operator u y → ‖y‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) :
    ∃ C ≥ (0 : ℝ), ∀ {u w : x.H.E}, x.F.energy.P (Iio (c.mass * R.M.B)) u = u →
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w →
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (f.radial.symm u) z ∧
        ‖z‖ ≤ C * ‖w‖ := by
  rcases hq.eq_or_lt with hq | hq
  · subst q
    have hOne : radialFockEnergySymbol 0 0 = (1 : ℝ → ℂ) := by
      ext e
      simp [radialFockEnergySymbol]
    simp only [hOne]
    refine ⟨1, zero_le_one, fun {u w} _ hw => ?_⟩
    have hEq : w = u := graphUnique hw (graphOne x.F.energy u)
    exact ⟨f.radial.symm u, graphOne _ _, by simp only [LinearIsometryEquiv.norm_map, hEq, one_mul, le_rfl]⟩
  obtain ⟨J, hJ, hprop⟩ := rareReturn_lowerClock_splice_weight_propagation
    G hA hS hrows g R.low.total hscreen R.low.insert R.low.lifted hD hcut hq hM hprice
  let C := Real.exp J
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hW (t : ℝ) (ht : |t| ≤ 1) (u : x.H.E) :
      ‖rareReturn_lowerWeight x (c.mass * R.M.B) q (R.low.insert.run t u)‖ ≤
        C * ‖rareReturn_lowerWeight x (c.mass * R.M.B) q u‖ :=
    (hprop t u).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hJ ht)) (norm_nonneg _))
  let K := Real.exp ((2 : ℝ)^q * ‖hardShiftGatedSkew (x := x) hB hhalf‖)
  refine ⟨K*(C+2), by positivity, fun {u w} hu hw => ?_⟩
  obtain ⟨a, ha, haN⟩ := rareReturn_lowerClock_splice_preserves_homogeneous G hA hS hrows g
    R.low.total R.low.insert R.low.lifted hq.le hC hW (by norm_num : |(-1 : ℝ)| ≤ 1) hw
  obtain ⟨z, hz, hzN⟩ := rareReturn_hardShift_flow_preserves_homogeneous hB hhalf hq (-1) ha
  rw [← rareReturn_hardShift_flow_eq_of_data R.low hB hhalf hShift] at hz
  have hEq : f.radial.symm u = R.low.shift.run (-1) (R.low.insert.run (-1) u) := by
    rw [rareReturn_radial_symm_eq_lower R hu]
    change (R.low.shift.run 1).symm ((R.low.insert.run 1).symm u) = _
    rw [rareReturn_group_symm, rareReturn_group_symm]
  have hzN' : ‖z‖ ≤ K * ‖a‖ := by simpa only [K, abs_neg, abs_one, one_mul] using hzN
  exact ⟨z, hEq.symm ▸ hz, (hzN'.trans (mul_le_mul_of_nonneg_left haN (Real.exp_nonneg _))).trans_eq
    (by ring)⟩

private theorem closingClock_inverse_fixed {d : ℝ} (U : Unitary x.H x.H)
    (hU : ∀ u, boundedEnergy x d u → U u = u) {v : x.H.E} (hv : boundedEnergy x d v) :
    U.symm v = v := by
  apply U.injective
  rw [U.apply_symm_apply, hU v hv]

/-- The inverse of the actual registered product has a uniform comoving
energy bound. It uses both colours at time minus one and the same
physical low intervals for the prefix, outer and radial factors. -/
theorem rareReturn_closing_inverse_registration_scaled {N : ℕ}
    (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (hFactors : FactorBounds f) (Z O : Unitary x.H x.H) (hZ : w.Rotation C R ρ S Z)
    (hRegular : f.regular = Z.trans O) {d₁ d₂ d₃ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hPrefix : ∀ v, boundedEnergy x d₁ v →
      f.placement (f.binding (f.clockRotation.symm (f.occupied (f.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x d₂ v → O v = v)
    (hRadial : ∀ q ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {v z : x.H.E}, boundedEnergy x d₃ v →
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z →
      ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (f.radial.symm v) y ∧ ‖y‖ ≤ K*‖z‖)
    {m : ℝ} (hm : 0 ≤ m) :
    ∃ j K : ℝ, m ≤ j ∧ 0 ≤ K ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      let U := x.J.trans x.energyMap
      Graph ((S.fock (L*c.hbar)).energy.power j) v z →
        (S.fock (L*c.hbar)).energy.graphBound m (U.symm v) (K*‖z‖) := by
  let P := (((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans f.placement
  have hP : ∀ v, boundedEnergy x d₁ v → P v = v := hPrefix
  have hPInv : GraphControl x.F.energy P.symm := by
    dsimp only [P]
    simp only [LinearIsometryEquiv.symm_trans]
    exact graphControl_trans (hFactors f.placement (by simp)).2
      (graphControl_trans (hFactors f.binding (by simp)).2
        (graphControl_trans (by simpa only [LinearIsometryEquiv.symm_symm] using
          (hFactors f.clockRotation (by simp)).1)
          (graphControl_trans (hFactors f.occupied (by simp)).2 (hFactors f.emission (by simp)).2)))
  obtain ⟨V, hProd, hInv, hFlow⟩ := rareReturn_splittingWindow_scaledFlows C R hρ hρ₀ hρ₁
    w hd hcap S Z hZ
  have hZControl (i : Fin 2) : GraphControl x.F.energy (V i 1) := by
    intro q hq
    obtain ⟨D, hD, hFlow⟩ := hFlow q hq
    have hRun := hFlow (L := 1) le_rfl i
    rw [one_mul, ← hF] at hRun
    exact ⟨q, D, hq, hD, fun u => hRun 1 ⟨by norm_num, le_rfl⟩ ⟨u.property, rfl⟩⟩
  have hOeq : O.symm = f.regular.symm.trans Z := by
    rw [hRegular, LinearIsometryEquiv.symm_trans]
    ext u
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  have hOInv : GraphControl x.F.energy O.symm := by
    rw [hOeq, hProd]
    exact graphControl_trans (hFactors f.regular (by simp)).2
      (graphControl_trans (hZControl 0) (hZControl 1))
  obtain ⟨a, AP, hma, hAP, hAPrice⟩ :=
    rareReturn_scaled_carry_of_low_homogeneous S hF P.symm hd₁ hm zero_le_one
      (fun {v z} hv hz => ⟨z, by rwa [closingClock_inverse_fixed P hP hv], by rw [one_mul]⟩) hPInv
  obtain ⟨b, BO, hab, hBO, hBPrice⟩ :=
    rareReturn_scaled_carry_of_low_homogeneous S hF O.symm hd₂ (hm.trans hma) zero_le_one
      (fun {v z} hv hz => ⟨z, by rwa [closingClock_inverse_fixed O hOuter hv], by rw [one_mul]⟩) hOInv
  obtain ⟨KR, hKR, hR⟩ := hRadial b (hm.trans (hma.trans hab))
  obtain ⟨j, CR, hbj, hCR, hCPrice⟩ :=
    rareReturn_scaled_carry_of_low_homogeneous S hF f.radial.symm hd₃
      (hm.trans (hma.trans hab)) hKR hR (hFactors f.radial (by simp)).2
  obtain ⟨K, hK, hRun⟩ := hFlow a (hm.trans hma)
  refine ⟨j, AP*(K*(K*(BO*CR))), hma.trans (hab.trans hbj), by positivity, ?_⟩
  intro L hL v z U hz
  obtain ⟨z₁, hz₁, hz₁N⟩ := hCPrice hL hz
  obtain ⟨z₂, hz₂, hz₂N⟩ := hBPrice hL hz₁
  have hTime : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨z₃, hz₃, hz₃N⟩ := hRun hL 1 (-1) hTime hz₂
  obtain ⟨z₄, hz₄, hz₄N⟩ := hRun hL 0 (-1) hTime hz₃
  obtain ⟨z₅, hz₅, hz₅N⟩ := hAPrice hL hz₄
  have hU : U.symm v = P.symm (V 0 (-1) (V 1 (-1) (O.symm (f.radial.symm v)))) := by
    rw [← hInv 0, ← hInv 1]
    apply U.injective
    rw [U.apply_symm_apply]
    change v = x.energyMap (x.J _)
    rw [rareReturn_assigned_energy_order hAssigned, hRegular, hProd]
    change v = f.radial (O (V 1 1 (V 0 1 (P (P.symm _)))))
    simp only [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨z₅, hU.symm ▸ hz₅, hz₅N.trans ?_⟩
  calc
    _ ≤ AP*(K*(K*(BO*(CR*‖z‖)))) :=
      mul_le_mul_of_nonneg_left (hz₄N.trans (mul_le_mul_of_nonneg_left
        (hz₃N.trans (mul_le_mul_of_nonneg_left
          (hz₂N.trans (mul_le_mul_of_nonneg_left hz₁N hBO)) hK.le)) hK.le)) hAP
    _ = _ := by ring

end QG.Scalar.Fields
