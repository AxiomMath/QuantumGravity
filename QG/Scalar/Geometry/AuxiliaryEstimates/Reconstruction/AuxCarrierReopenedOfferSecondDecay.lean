import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferCommutedLoad
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSharpEnd
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSecondDecay

/-! The sharp second spatial derivative on the actual reopened graph. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private memLp_restrict_closedBall cutoff_value_L4_le_ball from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior
open private unit_ball_shell exists_cutoff_pointwise_of_L4 dilatedBallValueL4_of_value from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay
open private ball_L4_bound partialD_dilatedAux partialD₂_dilatedAux from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSecondDecay

set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

theorem ReopenedOfferAnnularSecondBackground.first {c : Constants} {v : CarrierData}
    {Z : Development} {t r F : ℝ} {x : Space3}
    (h : ReopenedOfferAnnularSecondBackground c v Z t r x F) :
    ReopenedOfferAnnularBackground c v Z t r x F := by
  have lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space3 → E}
      (hf : ReopenedOfferSecondJetBound f x F) :
      DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ F ∧ ∀ i : Axis, ‖fderiv ℝ f x (axis i)‖ ≤ F :=
    ⟨((hf.1).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x,
      hf.2.1,hf.2.2.1⟩
  unfold ReopenedOfferAnnularBackground
  constructor
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact lower h.1.1
    · exact lower h.1.2
  · intro d hd i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · exact lower (h.2 i).1
    · exact lower (h.2 i).2

/-- The inverse-distance value bound on the actual graph gives the same
local restricted Lebesgue L⁴ bound for its dilated Hessian. -/
theorem reopenedOffer_sharp_local_hessian_L4
    {c : Constants} {S ξ t : ℝ} {v : CarrierData} {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    (hEnd : ∀ j, Tendsto (auxiliarySlot (A θ) j) (Bornology.cobounded Space3) (𝓝 0))
    {Rback A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hBack : ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularBackground c v (Z θ) t r x (A₀ / r))
    {T C : ℝ} (hC : 0 ≤ C)
    (hVal : ∀ x : Space3, T ≤ ‖x‖ → ∀ j, ‖auxiliarySlot (A θ) j x‖ ≤ C / ‖x‖) :
    ∃ R P : ℝ, 1 ≤ R ∧ 0 ≤ P ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → 1 ≤ ‖z‖ →
      auxiliaryLocalHessianL4 (dilatedAux (A θ) r) z ≤ P / r := by
  have ha (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (A θ) j) :=
    (hAux θ j).of_le (by decide)
  obtain ⟨R₀,V,hR₀,hV,hValL4⟩ := dilatedBallValueL4_of_value (fun j => (ha j).continuous) hC hVal
  obtain ⟨R,D,hR,hD,hHess⟩ := reopenedOffer_annular_hessian_L4_of_ballValue
    hv hAux hWeak θ hOld hEnd hA₀ hBack (p := -1) le_rfl hR₀ hV hValL4
  obtain ⟨K,hK,hCover⟩ := exists_auxiliaryLocalHessianL4_le
  refine ⟨R,K*D,hR₀.trans hR,by positivity,fun r z hr hz => ?_⟩
  have hb (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (dilatedAux (A θ) r) j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  refine (hCover hb (η := 3 / 4) z (by linarith) (C := D / r) (fun w hw => ?_)).trans_eq (by ring)
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hHess r w hr hw

/-- The first Cartesian commutator of the actual correction has
inverse-distance cutoff W²,⁴ bounds on the rescaled annulus. -/
theorem reopenedOffer_sharp_commuted_annular_L4
    {c : Constants} {S ξ t : ℝ} {v : CarrierData} {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    (hTend : ∀ j, Tendsto (auxiliarySlot (A θ) j) (Bornology.cobounded Space3) (𝓝 0))
    {Rback A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hBack : ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularSecondBackground c v (Z θ) t r x (A₀ / r))
    {T C : ℝ} (hC : 0 ≤ C)
    (hEnd : ∀ (x : Space3), T ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (A θ) j x‖ ≤ C / ‖x‖ ∧
        ∀ k, ‖partialD (auxiliarySlot (A θ) j) k x‖ ≤ C / ‖x‖ ^ 2) :
    ∃ R P : ℝ, 1 ≤ R ∧ 0 ≤ P ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → 1 ≤ ‖z‖ →
      ∀ k : Axis,
        let d := cutAux (entranceBallCutoff z 0) (spatialDAux (dilatedAux (A θ) r) k)
        auxiliaryValueL4 d + auxiliaryHessianL4 d ≤ P / r := by
  obtain ⟨R₀,H₀,hR₀,hH₀,hHessian⟩ := reopenedOffer_sharp_local_hessian_L4 hv hAux hWeak θ hOld hTend
    hA₀ (fun r x hr hx => (hBack r x hr hx).first) hC (fun x hx j => (hEnd x hx j).1)
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := exists_reopenedOffer_commutedLoad_bound c
  obtain ⟨μ,N,hμ,hN,hInterior⟩ := exists_entranceBall_hessian_L4_C2_with_remainder c hK
  let B₀ := 4 * C + A₀
  let W₀ := B₀^3 + 2 * B₀^2
  let V₀ := (volume (closedBall (0 : Space3) (1 / 4)) ^ (1 / 4 : ℝ)).toReal
  let D₀ := (Fintype.card AuxiliarySlot : ℝ) * (4 * C * V₀)
  let R := max Rback (max R₀ (max (2 * T) (1 + B₀ / min μ δ)))
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀]; positivity
  have hV₀ : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  refine ⟨R,D₀ + N * (D₀ + (W₀ * V₀ + B₀ * H₀)),hR₀.trans ((le_max_left _ _).trans (le_max_right _ _)),
    by positivity, ?_⟩
  intro r z hr hz k
  dsimp only
  have hRback : Rback ≤ r := (le_max_left _ _).trans hr
  have hRr : max R₀ (max (2 * T) (1 + B₀ / min μ δ)) ≤ r := (le_max_right _ _).trans hr
  have hR₀r : R₀ ≤ r := (le_max_left _ _).trans hRr
  have hr₁ : 1 ≤ r := hR₀.trans hR₀r
  have hp : 0 < r := zero_lt_one.trans_le hr₁
  let b := dilatedAux (A θ) r
  let d := spatialDAux b k
  let V := 4 * C / r
  let M := B₀ / r
  let H (x : Space3) := ∑ l : (AuxiliarySlot × Axis) × Axis,
    ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖
  let W (x : Space3) := W₀ / r + B₀ * H x
  let ν := volume.restrict (closedBall z (1 / 4))
  have ha (j : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot (A θ) j) :=
    (hAux θ j).of_le (by decide)
  have hb (j : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot b j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have hd (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot d j) := by
    rw [auxiliarySlot_spatialDAux]
    exact partialD_smooth (m := 2) (hb j) k
  have hH (x : Space3) : 0 ≤ H x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hHcont : Continuous H :=
    continuous_finsetSum _ fun l _ =>
      (partialD_continuous (partialD_smooth (m := 1) ((hb l.1.1).of_le (by decide)) l.1.2) l.2).norm
  have hHLp : lpNorm H 4 ν ≤ H₀ / r := hHessian r z hR₀r hz
  have hVp : 0 ≤ V := by dsimp [V]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMB : M ≤ B₀ := div_le_self hB₀ hr₁
  have hVM : V ≤ M := div_le_div_of_nonneg_right (le_add_of_nonneg_right hA₀) hp.le
  have hMsmall : M < min μ δ := by
    have hmin : 0 < min μ δ := lt_min hμ hδ
    have hRr : 1 + B₀ / min μ δ ≤ r := (le_max_right (2 * T) _).trans
      ((le_max_right R₀ _).trans hRr)
    have hx : B₀ / min μ δ < r := by linarith
    rw [div_lt_iff₀ hmin] at hx
    exact (div_lt_iff₀ hp).mpr (by rwa [mul_comm])
  have hFar (x : Space3) (hx : x ∈ closedBall z (1 / 4)) : r / 2 ≤ ‖r • x‖ := by
    have hShell := unit_ball_shell (le_trans (by norm_num) hz) hx
    rw [norm_smul, Real.norm_of_nonneg hp.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hShell) hp.le
  have hRegime : 2 * T ≤ r := (le_max_left _ _).trans ((le_max_right R₀ _).trans hRr)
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
    · rw [partialD_dilatedAux (fun j => (ha j).of_le (by decide)), norm_mul,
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
    have hF : A₀ / r ≤ M := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hp.le
    have hM₀ : V + A₀ / r = M := by dsimp [M,V,B₀]; ring
    have hBackground := hBack r x hRback (unit_ball_shell ((by norm_num : (3 / 4 : ℝ) ≤ 1).trans hz) hx)
    have hf := hLoad hv hAux hWeak θ hOld r x k (V := V) (G := V) (H := H x) (J := J) (F := A₀/r)
      hVp hVp (hH x) hJ (div_nonneg hA₀ hp.le)
      (by rw [hM₀]; exact hMsmall.trans_le (min_le_right _ _)) hBackground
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
    have hsquare : M * (A₀ / r) ≤ B₀^2 / r := by
      refine (mul_le_mul hMB hF (div_nonneg hA₀ hp.le) hB₀).trans_eq ?_
      dsimp [M]
      ring
    have hcube : M^3 ≤ B₀^3 / r := by
      calc
        M^3 = M^2 * M := by ring
        _ ≤ B₀^2 * M := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hMB 2) hM
        _ = _ := by dsimp [M]; ring
    change M^3 + M * (H x + A₀ / r) + M * (J + A₀ / r) ≤ _ + M * J + W x
    have hProduct := mul_le_mul_of_nonneg_right hMB (hH x)
    calc
      _ = M^3 + (M * H x + M * (A₀ / r)) + (M * J + M * (A₀ / r)) := by ring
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

/-- All eight auxiliary fields of the same reopened graph have inverse-cubic
Cartesian Hessians at each fixed admitted phase. -/
theorem CarrierOfferFourierReopening.auxiliary_sharp_second_of_background {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (F : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    {Rback A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hBack : ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularSecondBackground c v (Z θ) t r x (A₀ / r)) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j k l,
      ‖partialD (partialD (auxiliarySlot (F.auxiliary θ) j) k) l x‖ ≤ C / ‖x‖ ^ 3 := by
  obtain ⟨T,C,_,hC,hEnd⟩ := F.auxiliary_sharp_end hJ hv θ hOld hA₀
    (fun r x hr hx => (hBack r x hr hx).first)
  obtain ⟨R,P,hR,hP,hW⟩ := reopenedOffer_sharp_commuted_annular_L4 hv F.auxiliary_regular
    F.residual θ hOld (fun j => (F.auxiliary_spatial_energy θ j).1) hA₀ hBack hC hEnd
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
  let b := dilatedAux (F.auxiliary θ) r
  let d := spatialDAux b k
  have ha (j : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot (F.auxiliary θ) j) :=
    (F.auxiliary_regular θ j).of_le (by decide)
  have hb (j : AuxiliarySlot) : ContDiff ℝ 3 (auxiliarySlot b j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have hd (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot d j) := by
    rw [auxiliarySlot_spatialDAux]
    exact partialD_smooth (m := 2) (hb j) k
  have h := (hMorrey d z hd j).2 l
  have hSharp := h.trans (mul_le_mul_of_nonneg_left (hW r z hx hz.ge k) hK.le)
  change ‖partialD (auxiliarySlot (spatialDAux (dilatedAux (F.auxiliary θ) r) k) j) l z‖ ≤ _ at hSharp
  rw [partialD₂_dilatedAux (fun j => (ha j).of_le (by decide)), hxz, norm_mul,
    Real.norm_of_nonneg (sq_nonneg r)] at hSharp
  change _ ≤ K * P / r ^ 3
  rw [le_div_iff₀ (pow_pos hr 3)]
  calc
    _ = (r^2 * ‖partialD (partialD (auxiliarySlot (F.auxiliary θ) j) k) l x‖) * r := by ring
    _ ≤ (K * (P / r)) * r := mul_le_mul_of_nonneg_right hSharp hr.le
    _ = _ := by field_simp

end QG.Scalar.Geometry.AuxiliaryPrice
