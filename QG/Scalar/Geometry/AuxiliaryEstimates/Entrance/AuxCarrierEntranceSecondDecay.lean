import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSharpDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCommutedLoad
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLocalHessian

/-! Inverse-cubic pointwise second spatial derivatives on the original entrance. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private memLp_restrict_closedBall cutoff_value_L4_le_ball from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior
open private unit_ball_shell exists_cutoff_pointwise_of_L4 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay
open private partialD_spatialDilate from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular

private theorem ball_L4_bound {f : Function3} (hf : Continuous f) (z : Space3) {P : ℝ}
    (hP : 0 ≤ P) (h : ∀ x ∈ closedBall z (1 / 4), ‖f x‖ ≤ P) :
    lpNorm f 4 (volume.restrict (closedBall z (1 / 4))) ≤
      P * (volume (closedBall (0 : Space3) (1 / 4)) ^ (1 / 4 : ℝ)).toReal := by
  have hb : ∀ᵐ x ∂volume.restrict (closedBall z (1 / 4)), ‖f x‖ ≤ P := by
    filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := z) (ε := 1 / 4))] with x hx
    exact h x hx
  have hh := eLpNorm_le_of_ae_bound (p := (4 : ℝ≥0∞)) hf.aestronglyMeasurable hb
  rw [Measure.restrict_apply_univ, (volume : Measure Space3).addHaar_closedBall_center z] at hh
  norm_num only [ENNReal.toReal_ofNat] at hh
  let W := volume (closedBall (0 : Space3) (1 / 4)) ^ (1 / 4 : ℝ)
  have hW : W < (⊤ : ℝ≥0∞) := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (isCompact_closedBall (0 : Space3) (1 / 4)).measure_lt_top.ne
  change eLpNorm f 4 _ ≤ W * ENNReal.ofReal P at hh
  rw [← toReal_eLpNorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_lt_top hW ENNReal.ofReal_lt_top).ne hh).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hP, mul_comm]

private theorem partialD_dilatedAux {a : Aux} (ha : ∀ j, ContDiff ℝ 1 (auxiliarySlot a j))
    (r : ℝ) (j : AuxiliarySlot) (k : Axis) :
    partialD (auxiliarySlot (dilatedAux a r) j) k =
      fun x => r * partialD (auxiliarySlot a j) k (r • x) := by
  rw [funext (auxiliarySlot_dilatedAux _ _ _), partialD_spatialDilate (ha j)]
  rfl

private theorem partialD₂_dilatedAux {a : Aux} (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
    (r : ℝ) (j : AuxiliarySlot) (k l : Axis) (x : Space3) :
    partialD (auxiliarySlot (spatialDAux (dilatedAux a r) k) j) l x =
      r ^ 2 * partialD (partialD (auxiliarySlot a j) k) l (r • x) := by
  rw [auxiliarySlot_spatialDAux, partialD_dilatedAux (fun j => (ha j).of_le (by decide)),
    partialD_scale, partialD_spatialDilate (partialD_smooth (m := 1) (ha j) k)]
  change r * (r * _) = r ^ 2 * _
  ring

set_option maxHeartbeats 1400000 in
/-- On a fixed original entrance slice the rescaled Cartesian derivative
of the auxiliary solution has an inverse-distance interior W²,⁴ cost. -/
theorem CarrierEntranceSlice.sharp_commuted_annular_L4_of_value
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j)) {T C : ℝ} (hC : 0 ≤ C)
    (hEnd : ∀ (x : Space3), T ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (a t) j x‖ ≤ C / ‖x‖ ∧
        ∀ k, ‖partialD (auxiliarySlot (a t) j) k x‖ ≤ C / ‖x‖ ^ 2) :
    ∃ R P : ℝ, 1 ≤ R ∧ 0 ≤ P ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → 1 ≤ ‖z‖ →
      ∀ k : Axis,
        let d := cutAux (entranceBallCutoff z 0) (spatialDAux (dilatedAux (a t) r) k)
        auxiliaryValueL4 d + auxiliaryHessianL4 d ≤ P / r := by
  obtain ⟨R₀,H₀,hR₀,hH₀,hHessian⟩ := E.sharp_local_hessian_L4_of_value hu t ha hC
    (fun x hx j => (hEnd x hx j).1)
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := CarrierEntranceSlice.annularCommutedLoad_bound c
  obtain ⟨A,hA,hLoad⟩ := hLoad E hu (η := 1 / 2) (by norm_num) 1
  obtain ⟨μ,N,hμ,hN,hInterior⟩ := exists_entranceBall_hessian_L4_with_remainder c hK
  let B₀ := 4 * C + A
  let W₀ := B₀^3 + 2 * B₀^2
  let V₀ := (volume (closedBall (0 : Space3) (1 / 4)) ^ (1 / 4 : ℝ)).toReal
  let D₀ := (Fintype.card AuxiliarySlot : ℝ) * (4 * C * V₀)
  let R := max R₀ (max (2 * T) (1 + B₀ / min μ δ))
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀]; positivity
  have hV₀ : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  refine ⟨R,D₀ + N * (D₀ + (W₀ * V₀ + B₀ * H₀)),hR₀.trans (le_max_left _ _),
    by positivity, ?_⟩
  intro r z hr hz k
  dsimp only
  have hR₀r : R₀ ≤ r := (le_max_left _ _).trans hr
  have hr₁ : 1 ≤ r := hR₀.trans hR₀r
  have hp : 0 < r := zero_lt_one.trans_le hr₁
  let b := dilatedAux (a t) r
  let d := spatialDAux b k
  let V := 4 * C / r
  let M := B₀ / r
  let H (x : Space3) := ∑ l : (AuxiliarySlot × Axis) × Axis,
    ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖
  let W (x : Space3) := W₀ / r + B₀ * H x
  let ν := volume.restrict (closedBall z (1 / 4))
  have hb (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot b j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have hd (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot d j) := spatialDAux_smooth hb k j
  have hH (x : Space3) : 0 ≤ H x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hHcont : Continuous H :=
    continuous_finsetSum _ fun l _ =>
      (partialD_continuous (partialD_smooth (m := 1) ((hb l.1.1).of_le (by simp)) l.1.2) l.2).norm
  have hHLp : lpNorm H 4 ν ≤ H₀ / r := hHessian r z hR₀r hz
  have hVp : 0 ≤ V := by dsimp [V]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMB : M ≤ B₀ := div_le_self hB₀ hr₁
  have hVM : V ≤ M := div_le_div_of_nonneg_right (le_add_of_nonneg_right hA) hp.le
  have hMsmall : M < min μ δ := by
    have hmin : 0 < min μ δ := lt_min hμ hδ
    have hRr : 1 + B₀ / min μ δ ≤ r := (le_max_right (2 * T) _).trans
      ((le_max_right R₀ _).trans hr)
    have hx : B₀ / min μ δ < r := by linarith
    rw [div_lt_iff₀ hmin] at hx
    exact (div_lt_iff₀ hp).mpr (by rwa [mul_comm])
  have hFar (x : Space3) (hx : x ∈ closedBall z (1 / 4)) : r / 2 ≤ ‖r • x‖ := by
    have hShell := unit_ball_shell (le_trans (by norm_num) hz) hx
    rw [norm_smul, Real.norm_of_nonneg hp.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hShell) hp.le
  have hRegime : 2 * T ≤ r := (le_max_left _ _).trans ((le_max_right R₀ _).trans hr)
  have hEnvelope (x : Space3) (hx : x ∈ closedBall z (1 / 4)) (j : AuxiliarySlot) :
      ‖auxiliarySlot b j x‖ ≤ V ∧ ∀ l, ‖partialD (auxiliarySlot b j) l x‖ ≤ V := by
    have hs := hFar x hx
    have hf : T ≤ ‖r • x‖ := by linarith
    obtain ⟨hv,hg⟩ := hEnd (r • x) hf j
    refine ⟨?_, fun l => ?_⟩
    · rw [auxiliarySlot_dilatedAux]
      calc
        _ ≤ C / ‖r • x‖ := hv
        _ ≤ C / (r / 2) := div_le_div_of_nonneg_left hC (half_pos hp) hs
        _ = (2 * C) / r := by ring
        _ ≤ V := div_le_div_of_nonneg_right (by linarith) hp.le
    · rw [partialD_dilatedAux (fun j => (ha j).of_le (by simp)), norm_mul,
        Real.norm_of_nonneg hp.le]
      refine (mul_le_mul_of_nonneg_left (hg l) hp.le).trans ?_
      calc
        r * (C / ‖r • x‖ ^ 2) ≤ r * (C / (r / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC (by positivity)
            (pow_le_pow_left₀ (by positivity) hs 2)) hp.le
        _ = V := by dsimp [V]; field_simp; ring
  have hdValue (j : AuxiliarySlot) (x : Space3) (hx : x ∈ closedBall z (1 / 4)) :
      ‖auxiliarySlot d j x‖ ≤ V := by
    rw [auxiliarySlot_spatialDAux]
    exact (hEnvelope x hx j).2 k
  have hWLp : MemLp W 4 ν :=
    memLp_restrict_closedBall (continuous_const.add (continuous_const.mul hHcont)) z
  have hW (x : Space3) : 0 ≤ W x := by dsimp [W]; positivity
  have hWcost : lpNorm W 4 ν ≤ (W₀ * V₀ + B₀ * H₀) / r := by
    have hConst : MemLp (fun _ : Space3 => W₀ / r) 4 ν :=
      memLp_restrict_closedBall continuous_const z
    refine (lpNorm_add_le (g := B₀ • H) hConst (by norm_num)).trans ?_
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hB₀]
    refine (add_le_add (ball_L4_bound (f := fun _ => W₀ / r) continuous_const z
      (div_nonneg hW₀ hp.le) (fun _ _ => Real.norm_of_nonneg (div_nonneg hW₀ hp.le) |>.le))
      (mul_le_mul_of_nonneg_left hHLp hB₀)).trans_eq ?_
    ring
  have hdCost : auxiliaryBallValueL4 d z ≤ D₀ / r := by
    unfold auxiliaryBallValueL4
    calc
      _ ≤ ∑ _ : AuxiliarySlot, V * V₀ := Finset.sum_le_sum fun j _ =>
        ball_L4_bound (hd j).continuous z hVp (hdValue j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [D₀,V]; ring
  have hSource (j : AuxiliarySlot) (x : Space3) (hx : x ∈ closedBall z (1 / 4)) :
      ‖divergence (fun i p => physicalVacuumFlux c d p i j) x‖ ≤ K *
        ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot d l.1) l.2 x‖)^2 +
          M * (∑ l : (AuxiliarySlot × Axis) × Axis,
            ‖partialD (partialD (auxiliarySlot d l.1.1) l.1.2) l.2 x‖) + W x) := by
    let J := ∑ l : (AuxiliarySlot × Axis) × Axis,
      ‖partialD (partialD (auxiliarySlot d l.1.1) l.1.2) l.2 x‖
    have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hF : A / r ≤ M := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hp.le
    have hM₀ : V + A / r = M := by dsimp [M,V,B₀]; ring
    have hh := @hLoad t r x hp (unit_ball_shell (le_trans (by norm_num) hz) hx) k V V (H x) J
    simp only [pow_one] at hh
    have hf := hh hVp hVp (hH x) hJ (by rw [hM₀]; exact hMsmall.trans_le (min_le_right _ _))
      (fun j => (hEnvelope x hx j).1) (fun j l => (hEnvelope x hx j).2 l)
      (fun j l n => Finset.single_le_sum
        (f := fun p : (AuxiliarySlot × Axis) × Axis =>
          ‖partialD (partialD (auxiliarySlot b p.1.1) p.1.2) p.2 x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ ((j,l),n)))
      (fun j l n => Finset.single_le_sum
        (f := fun p : (AuxiliarySlot × Axis) × Axis =>
          ‖partialD (partialD (auxiliarySlot d p.1.1) p.1.2) p.2 x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ ((j,l),n))) j
    rw [hM₀] at hf
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hsquare : M * (A / r) ≤ B₀^2 / r := by
      refine (mul_le_mul hMB hF (div_nonneg hA hp.le) hB₀).trans_eq ?_
      dsimp [M]
      ring
    have hcube : M^3 ≤ B₀^3 / r := by
      calc
        M^3 = M^2 * M := by ring
        _ ≤ B₀^2 * M := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hMB 2) hM
        _ = _ := by dsimp [M]; ring
    change M^3 + M * (H x + A / r) + M * (J + A / r) ≤ _ + M * J + W x
    have hProduct := mul_le_mul_of_nonneg_right hMB (hH x)
    calc
      _ = M^3 + (M * H x + M * (A / r)) + (M * J + M * (A / r)) := by ring
      _ ≤ B₀^3 / r + (B₀ * H x + B₀^2 / r) + (M * J + B₀^2 / r) :=
        add_le_add (add_le_add hcube (add_le_add hProduct hsquare)) (add_le_add le_rfl hsquare)
      _ = M * J + W x := by dsimp [W,W₀]; ring
      _ ≤ _ := by linarith only [sq_nonneg (∑ l : AuxiliarySlot × Axis,
        ‖partialD (auxiliarySlot d l.1) l.2 x‖)]
  have hHess := hInterior hd z hM (hMsmall.le.trans (min_le_left _ _)) hW hWLp
    (fun j x hx => (hdValue j x hx).trans hVM) hSource
  have hVal := cutoff_value_L4_le_ball d (fun j => (hd j).continuous) z 0
  exact (add_le_add (hVal.trans hdCost)
    (hHess.trans (mul_le_mul_of_nonneg_left (add_le_add hdCost hWcost) hN.le))).trans_eq (by ring)

/-- At fixed carrier, frequency and phase all eight stationary auxiliary
fields on the actual original slice have inverse-cubic Cartesian Hessians,
uniformly outside one radius. -/
theorem CarrierEntranceSlice.sharp_second_spatial_decay
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j k l,
      ‖partialD (partialD (auxiliarySlot (a t) j) k) l x‖ ≤ C / ‖x‖ ^ 3 := by
  obtain ⟨T,C,hT,hC,hEnd⟩ := E.sharp_first_spatial_decay hu t ha hL2
  obtain ⟨R,P,hR,hP,hW⟩ := E.sharp_commuted_annular_L4_of_value hu t ha hC hEnd
  obtain ⟨K,hK,hMorrey⟩ := exists_cutoff_pointwise_of_L4
  refine ⟨R,K*P,hR,by positivity,?_⟩
  intro x hx j k l
  let r := ‖x‖
  let z := r⁻¹ • x
  have hr : 0 < r := zero_lt_one.trans_le (hR.trans hx)
  have hz : ‖z‖ = 1 := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hxz : r • z = x := by dsimp [z]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let b := dilatedAux (a t) r
  let d := spatialDAux b k
  have hb (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot b j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have hd (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot d j) :=
    (spatialDAux_smooth hb k j).of_le (by simp)
  have h := (hMorrey d z hd j).2 l
  have hSharp := h.trans (mul_le_mul_of_nonneg_left (hW r z hx hz.ge k) hK.le)
  change ‖partialD (auxiliarySlot (spatialDAux (dilatedAux (a t) r) k) j) l z‖ ≤ _ at hSharp
  rw [partialD₂_dilatedAux (fun j => (ha j).of_le (by simp)), hxz, norm_mul,
    Real.norm_of_nonneg (sq_nonneg r)] at hSharp
  change _ ≤ K * P / r ^ 3
  rw [le_div_iff₀ (pow_pos hr 3)]
  calc
    _ = (r^2 * ‖partialD (partialD (auxiliarySlot (a t) j) k) l x‖) * r := by ring
    _ ≤ (K * (P / r)) * r := mul_le_mul_of_nonneg_right hSharp hr.le
    _ = _ := by field_simp

end QG.Scalar.Geometry.AuxiliaryPrice
