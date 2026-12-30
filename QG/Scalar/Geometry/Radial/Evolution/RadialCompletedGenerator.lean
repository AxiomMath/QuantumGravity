import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalPhaseLimit

/-! The loss-one estimate and uniqueness on the screened completed phase. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private radial_memLp_mul_of_sup from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private strong_readout_eq from QG.Scalar.Geometry.Radial.Evolution.RadialLinearPhaseTime
open private radial_raw_slot_spatial_price radial_raw_coefficients_bounded
  from QG.Scalar.Geometry.Radial.Evolution.RadialGeneratorLoss
open private physicalRows physicalRows_lower physicalRows_antilipschitz from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalPhaseLimit
open private scalarField scalarPrincipal scalarGenerator scalar_selected_rate
  from QG.Scalar.Geometry.Radial.Evolution.RadialLinearScalar

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The four literal uncommuted ADM equations impose the order-six
loss-one bound on any completed screened rate. The rate need not have
an all-order smooth amplitude realization. -/
theorem radial_affine_phase_rate_orderSix_bound (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ {w : Amp}, SmoothEnergy w → ∀ {F : Phase},
      F ∈ freeSpace → RadialAffinePhaseRate A t w F → ‖F‖ ≤ C * xNorm 7 w := by
  obtain ⟨D, hD, hDirections⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨B, hB, hRaw⟩ := radial_linear_raw_remainder (A := A) hK hD
  obtain ⟨M, hM, hCoeff⟩ := radial_raw_coefficients_bounded A hK
  let d := (Fintype.card RadialEnergySlotSix : ℝ)
  let a := (Fintype.card Axis : ℝ)
  let c := B + a * d * (2 * M)
  have hc : 0 ≤ c := by dsimp only [c, a, d]; positivity
  refine ⟨Real.sqrt (10 * d) * c, by positivity, fun t ht w hw F hF hRate => ?_⟩
  obtain ⟨r, hr, hrw⟩ := hDirections t ht w hw
  have hSel : RadialSelectedPhaseRate r F :=
    (radial_selected_phase_rate_iff_affine r F).mpr (by simpa only [hr, hrw] using hRate)
  let U : freeSpace := ⟨F, hF⟩
  have hW : xNorm 6 w ≤ xNorm 7 w := (lower_X (by decide : 6 ≤ 7) (hw 7)).2
  have hSlot (i : RadialEnergySlotSix) : ‖physicalRows U i‖ ≤ c * xNorm 7 w := by
    obtain ⟨R, hR, he⟩ := hRaw r F hSel i
    simp only [hr, hrw, SelectedScalarDirection.weight] at hR he
    let f (k : Axis) (j : RadialEnergySlotSix) (x : Space3) :=
      radialRawPrincipalSix A t k x i j * partialD (rawRadialProfileSix w j) k x
    have hf (k : Axis) (j : RadialEnergySlotSix) : MemLp (f k j) 2 volume ∧
        lpNorm (f k j) 2 volume ≤ (2 * M) * xNorm 7 w := by
      have h := radial_raw_slot_spatial_price hw j k
      have hp := radial_memLp_mul_of_sup (hCoeff t ht k i j).1 h.1 hM (hCoeff t ht k i j).2 h.2
      exact ⟨hp.1, hp.2.trans_eq (by ring)⟩
    let S (k : Axis) : Function3 := ∑ j, f k j
    have hS (k : Axis) : MemLp (S k) 2 volume :=
      memLp_finsetSum' (f := f k) Finset.univ (fun j _ => (hf k j).1)
    have hSM (k : Axis) : lpNorm (S k) 2 volume ≤ d * ((2 * M) * xNorm 7 w) := by
      refine (lpNorm_sum_le (s := Finset.univ) (f := f k) (fun j _ => (hf k j).1) (by norm_num)).trans ?_
      exact (Finset.sum_le_sum fun j _ => (hf k j).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    change ‖radialRawProfileSixCLM i F‖ ≤ _
    have hE : ⇑(radialLinearSlot F i) =ᵐ[volume] fun x => R x + ∑ k, S k x := by
      simpa only [S, Finset.sum_apply, f] using he
    rw [strong_readout_eq, Lp.norm_def, eLpNorm_congr_ae hE]
    calc
      _ = lpNorm (fun x => R x + ∑ k, S k x) 2 volume := rfl
      _ ≤ lpNorm (⇑R) 2 volume + lpNorm (fun x => ∑ k, S k x) 2 volume :=
        lpNorm_add_le (g := fun x => ∑ k, S k x) (Lp.memLp R) (by norm_num)
      _ ≤ B * xNorm 7 w + a * (d * ((2 * M) * xNorm 7 w)) := by
        apply add_le_add
        · rw [← toReal_eLpNorm, ← Lp.norm_def]
          exact hR.trans (mul_le_mul_of_nonneg_left hW hB)
        refine (lpNorm_sum_le (s := Finset.univ) (f := S) (fun k _ => hS k) (by norm_num)).trans ?_
        exact (Finset.sum_le_sum fun k _ => hSM k).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      _ = c * xNorm 7 w := by dsimp only [c]; ring
  have hRows : ‖physicalRows U‖ ≤ c * xNorm 7 w :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hc (xNorm_nonneg _ _))).mpr hSlot
  calc
    ‖F‖ ≤ Real.sqrt (10 * d) * ‖physicalRows U‖ := physicalRows_lower U
    _ ≤ Real.sqrt (10 * d) * (c * xNorm 7 w) :=
      mul_le_mul_of_nonneg_left hRows (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The actual unprojected scalar orders are Lebesgue L² Sobolev rows,
with one weak spatial derivative available for every ordered extension. -/
theorem radial_selected_scalar_native_jets (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {C : ℝ} (hC : 0 ≤ C)
    (r : SelectedScalarDirection A K C) (a : Option Axis) :
    ∃ N : Function3, SpatialLpJets 2 6 N ∧
      ∀ x, HasDerivAt (fun s => scalarGenerator r a s x) (N x) 0 := by
  obtain ⟨B, hB, hCoef⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨_, _, hRate⟩ := scalar_selected_rate (A := A) hK hC a
  obtain ⟨d, hd, hD⟩ := hRate r
  let f (j : Axis × Option Axis) := scalarPrincipal (A := A) r.t a j
  let u (j : Axis × Option Axis) := scalarField r.w j.2
  have hF (j : Axis × Option Axis) : RadialCoefficientJets B (f j) := by
    by_cases h : a = j.2
    · rw [show f j = (A.a r.t).2.2 j.1 from funext fun x => by simp [f, scalarPrincipal, h]]
      exact (hCoef r.t r.ht).1 j.1
    by_cases h' : (a = none ∧ j.2 = some j.1) ∨ (j.2 = none ∧ a = some j.1)
    · rw [show f j = (fun x => radialPrincipalWeight A r.t x sc j.2) from
        funext fun x => by simp [f, scalarPrincipal, h, h']]
      exact (hCoef r.t r.ht).2 sc j.2
    · rw [show f j = 0 from funext fun x => by simp [f, scalarPrincipal, h, h']]
      exact ⟨fun _ => contDiff_const, fun l _ x => by
        simpa only [spatialDerivative_zero, Pi.zero_apply, norm_zero] using hB⟩
  have hU (j : Axis × Option Axis) : SpatialLpJets 2 7 (u j) := by
    rcases j with ⟨k, _ | b⟩
    · exact ⟨velocity_smooth_order r.hw sc, fun l hl => (radial_velocity_word_l2 l hl r.hw sc).1⟩
    · refine ⟨fun n => partialD_smooth (position_smooth_order r.hw sc (n+1)) b, fun l hl => ?_⟩
      have hw := (radial_position_word_l2 (m := 7) (l ++ [b]) (by simp)
        (by simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hl)
        r.hw sc).1
      simpa only [u, scalarField, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using hw
  let V (j : Axis × Option Axis) : Function3 := fun x => f j x * partialD (u j) j.1 x
  have hV (j : Axis × Option Axis) : SpatialLpJets 2 6 (V j) := by
    have hTop : SpatialLpJets ∞ 6 (f j) := ⟨(hF j).smooth, fun l hl =>
      memLp_top_of_bound (spatial_smooth (hF j).smooth l 0).continuous.aestronglyMeasurable
        B (.of_forall ((hF j).bound l hl))⟩
    exact hTop.mulLeft ((hU j).diff j.1)
  refine ⟨fun x => d x + ∑ j, V j x,
    (show SpatialLpJets 2 6 d from ⟨hd.smooth, fun l hl => (hd.bound l hl).1⟩).add
      (SpatialLpJets.sum Finset.univ fun j _ => hV j), ?_⟩
  exact hD

/-- The four affine ADM equations determine one and only one rate
in the screened completed order-six phase, when a rate exists. -/
theorem radial_affine_phase_rate_unique (A : Canonical.BH.Continuation g J)
    (t : ℝ) {w : Amp} (hw : SmoothEnergy w) {F V : Phase}
    (hF : F ∈ freeSpace) (hV : V ∈ freeSpace)
    (hFR : RadialAffinePhaseRate A t w F) (hVR : RadialAffinePhaseRate A t w V) : F = V := by
  let K : Set ℝ := {t}
  have hK : IsCompact K := isCompact_singleton
  have ht : t ∈ K := mem_singleton t
  obtain ⟨D,hD,hDirs⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨r,hr,hw'⟩ := hDirs t ht w hw
  have h₁ : RadialSelectedPhaseRate r F := (radial_selected_phase_rate_iff_affine r F).mpr
    (by simpa only [hr, hw'] using hFR)
  have h₂ : RadialSelectedPhaseRate r V := (radial_selected_phase_rate_iff_affine r V).mpr
    (by simpa only [hr, hw'] using hVR)
  have hZero (c : Component) (a : Option Axis) :
      radialLinearWord F c a [] (by simp) = radialLinearWord V c a [] (by simp) := by
    rcases c with ⟨p,q⟩ | ⟨⟩
    · cases a with
      | none =>
        obtain ⟨_,_,X,hX,hDeriv,_⟩ := radial_tensor_momentum_screened_price (A := A) hK hD
        have hm := (h₁.momentum _ (fun i j => hX r (i,j)) (hDeriv r)).trans
          (h₂.momentum _ (fun i j => hX r (i,j)) (hDeriv r)).symm
        exact congrArg (fun T : TensorL2 => T (p,q)) hm
      | some a =>
        obtain ⟨_,_,hG⟩ := radial_tensor_metric_gradient_full_price (A := A) hK hD a
        obtain ⟨N,hN,_,hRate,_,_,_⟩ := hG r
        exact (h₁.gradient a N hN hRate p q).trans (h₂.gradient a N hN hRate p q).symm
    · obtain ⟨N,hN,hRate⟩ := radial_selected_scalar_native_jets A hK hD r a
      exact (h₁.scalar a N hN.value hRate).trans (h₂.scalar a N hN.value hRate).symm
  let U : freeSpace := ⟨F,hF⟩
  let W : freeSpace := ⟨V,hV⟩
  have hEq : physicalRows U = physicalRows W := by
    funext i
    change radialRawProfileSixCLM i F = radialRawProfileSixCLM i V
    rw [strong_readout_eq, strong_readout_eq]
    exact radial_linear_word_eq_of_zero F i.1.2 i.2 _ (hZero i.1.2 i.2)
      (fun a l hl q => radial_linear_word_weak V i.1.2 i.2 a l hl q) _ _
  exact congrArg Subtype.val
    ((physicalRows_antilipschitz.injective) hEq)

end QG.Scalar.Geometry.Dirichlet
