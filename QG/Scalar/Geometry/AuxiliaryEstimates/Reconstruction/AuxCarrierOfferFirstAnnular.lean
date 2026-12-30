import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFiniteInterior
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferDilatedLoad
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay

/-! Annular L⁴ and pointwise prices for the actual order-20 reopened graph. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry.Dirichlet
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_spatialDilate from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
open private cutoff_value_L4_le_ball from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior
open private unit_ball_shell exists_cutoff_pointwise_of_L4 dilatedBallValueL4_of_value
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

/-- The scaled old and free-added development values, rates and their
first derivatives on the exterior of the reference half ball. -/
def ReopenedOfferAnnularBackground (c : Constants) (v : CarrierData)
    (Z : Development) (t r : ℝ) (x : Space3) (F : ℝ) : Prop :=
  let Z₀ := fun p => densityValuePerturbation (offerDensityValues Z (t,r • p))
  let D₀ := fun p => scaleRates r (offerDensityRates c Z (t,r • p))
  let Zb := fun p => densityValuePerturbation
    ((offerDensityValues Z (t,r • p)).shiftBy (restartFreeValueIncrement c v (r • p)) 1)
  let Db := fun p => scaleRates r
    ((offerDensityRates c Z (t,r • p)).shiftBy (restartFreeRateIncrement c v (r • p)) 1)
  (∀ z ∈ ({Z₀,Zb} : Set (Space3 → ValueCoordinates)),
    DifferentiableAt ℝ z x ∧ ‖z x‖ ≤ F ∧ ∀ k : Axis, ‖fderiv ℝ z x (axis k)‖ ≤ F) ∧
  (∀ d ∈ ({D₀,Db} : Set (Space3 → DensityRates)), ∀ i,
    DifferentiableAt ℝ (fun p => (d p).entry i) x ∧ ‖(d x).entry i‖ ≤ F ∧
      ∀ k, ‖partialD (fun p => (d p).entry i) k x‖ ≤ F)

private theorem reopenedSmallAuxiliaryFar
    {a : Aux} (hend : ∀ j, Tendsto (auxiliarySlot a j) (Bornology.cobounded Space3) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Space3, R < ‖x‖ → ∀ j, ‖auxiliarySlot a j x‖ ≤ ε := by
  have h (j : AuxiliarySlot) : ∀ᶠ x : Space3 in Bornology.cobounded Space3, ‖auxiliarySlot a j x‖ ≤ ε := by
    filter_upwards [(hend j).eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with x hx
    exact (mem_ball_zero_iff.mp hx).le
  have hAll := eventually_all.mpr h
  rw [Metric.cobounded_eq_cocompact] at hAll
  obtain ⟨R,hR⟩ := (mem_cocompact_iff_closedBall_compl_subset (0 : Space3)).mp hAll
  refine ⟨max 0 R, le_max_left _ _, fun x hx => hR ?_⟩
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  exact (le_max_right 0 R).trans_lt hx

private theorem reopenedDilatedBallValueL4
    {a : Aux} (ha : ∀ j, Continuous (auxiliarySlot a j))
    (hSix : ∀ j, MemLp (auxiliarySlot a j) 6 volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), 0 < r →
      auxiliaryBallValueL4 (dilatedAux a r) z ≤ C * r ^ (-1 / 2 : ℝ) := by
  let f (j : AuxiliarySlot) := auxiliarySlot a j
  let W := volume (closedBall (0 : Space3) (1 / 4)) ^ (1 / 12 : ℝ)
  let P (j : AuxiliarySlot) := (W * eLpNorm (f j) 6 volume).toReal
  have hW : W < (⊤ : ℝ≥0∞) := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (isCompact_closedBall (0 : Space3) (1 / 4)).measure_lt_top.ne
  refine ⟨∑ j, P j, Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun r z hr => ?_⟩
  unfold auxiliaryBallValueL4
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hf : Continuous (f j) := ha j
  have e : auxiliarySlot (dilatedAux a r) j = fun x => f j (r • x) :=
    funext (auxiliarySlot_dilatedAux _ _ _)
  have hBall := annular_eLpNorm_four hf (closedBall z (1 / 4)) hr
  rw [(volume : Measure Space3).addHaar_closedBall_center z] at hBall
  change _ ≤ ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) * (W * eLpNorm (f j) 6 volume) at hBall
  have hFinite : ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) * (W * eLpNorm (f j) 6 volume) < (⊤ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hW (hSix j).eLpNorm_lt_top)
  dsimp only [P]
  rw [e, ← toReal_eLpNorm, mul_comm, ← ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hFinite.ne hBall

/-- The rescaled Hessian inherits the annular value decay down to
inverse distance when the developed background and free-added data
obey their inverse-distance scaled envelope. -/
theorem reopenedOffer_annular_hessian_L4_of_ballValue
    {c : Constants} {S ξ t : ℝ} {v : CarrierData} {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    (hend : ∀ j, Tendsto (auxiliarySlot (A θ) j) (Bornology.cobounded Space3) (𝓝 0))
    {Rback B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hBack : ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularBackground c v (Z θ) t r x (B₀ / r))
    {p Rval Cval : ℝ} (hp : -1 ≤ p) (hRval : 1 ≤ Rval) (hCval : 0 ≤ Cval)
    (hVal : ∀ (r : ℝ) (z : Space3), Rval ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryBallValueL4 (dilatedAux (A θ) r) z ≤ Cval * r ^ p) :
    ∃ R C : ℝ, Rval ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) (dilatedAux (A θ) r)) ≤ C * r ^ p := by
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := exists_reopenedOffer_dilatedLoad_bound c
  obtain ⟨μ,C,hμ,hC,hInterior⟩ := exists_entranceBall_hessian_L4_C2 c (A := 2 * K) (by positivity)
  let M := min (min μ (δ / 2)) 1
  have hM : 0 < M := lt_min (lt_min hμ (by positivity)) zero_lt_one
  have hMμ : M ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have hMδ : M < δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hM₁ : M ≤ 1 := min_le_right _ _
  obtain ⟨T,hT,hFar⟩ := reopenedSmallAuxiliaryFar hend (ε := M / 2) (by positivity)
  let R := max Rval (max Rback (max (2*T+1) (2*B₀/M)))
  refine ⟨R,C * (Cval + 2 * B₀),le_max_left _ _,by positivity,fun r z hr hz => ?_⟩
  have hrVal : Rval ≤ r := (le_max_left _ _).trans hr
  have hr₁ : 1 ≤ r := hRval.trans hrVal
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hBackr : Rback ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hTr : 2*T+1 ≤ r := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hFr : 2*B₀/M ≤ r := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  let F := B₀/r
  have hF : 0 ≤ F := div_nonneg hB₀ hr₀.le
  have hFM : F ≤ M / 2 := by
    dsimp [F]
    apply (div_le_iff₀ hr₀).mpr
    have h := (div_le_iff₀ hM).mp hFr
    nlinarith only [h]
  have hF₁ : F ≤ 1 := by linarith only [hFM, hM₁]
  let b := dilatedAux (A θ) r
  have hb (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot b j) := by
    rw [show auxiliarySlot b j = fun x => auxiliarySlot (A θ) j (r • x) from
      funext (auxiliarySlot_dilatedAux _ _ _)]
    exact ((hAux θ j).of_le (by decide)).comp (show ContDiff ℝ 2 (fun x : Space3 => r • x) from contDiff_id.const_smul r)
  have hSup (j : AuxiliarySlot) (x : Space3) (hx : x ∈ closedBall z (1 / 4)) :
      ‖auxiliarySlot b j x‖ ≤ M / 2 := by
    have hxn : 1 / 2 ≤ ‖x‖ := unit_ball_shell hz hx
    have hf : T < ‖r • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr₀.le]
      exact (show T < r / 2 by linarith).trans_le (by nlinarith [mul_le_mul_of_nonneg_left hxn hr₀.le])
    change ‖auxiliarySlot (dilatedAux (A θ) r) j x‖ ≤ M / 2
    rw [auxiliarySlot_dilatedAux]
    exact hFar (r • x) hf j
  have hBounds (j : AuxiliarySlot) (x : Space3) (hx : x ∈ closedBall z (1 / 4)) :
      ‖divergence (fun i p => physicalVacuumFlux c b p i j) x‖ ≤ (2 * K) *
        ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot b l.1) l.2 x‖) ^ 2 +
         M * (∑ l : (AuxiliarySlot × Axis) × Axis,
          ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖) + 2 * F) := by
    let G := ∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot b l.1) l.2 x‖
    let H := ∑ l : (AuxiliarySlot × Axis) × Axis,
      ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖
    have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hGrad (j : AuxiliarySlot) (k : Axis) : ‖partialD (auxiliarySlot b j) k x‖ ≤ G :=
      Finset.single_le_sum (f := fun l => ‖partialD (auxiliarySlot b l.1) l.2 x‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ (j,k))
    have hHess (j : AuxiliarySlot) (i k : Axis) :
        ‖partialD (partialD (auxiliarySlot b j) k) i x‖ ≤ H :=
      Finset.single_le_sum (f := fun l => ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ ((j,k),i))
    have hs : M / 2 + F < δ := by linarith
    have hBackground := hBack r x hBackr (unit_ball_shell hz hx)
    have h := hLoad hv hAux hWeak θ hOld r x (V := M/2) (G := G) (H := H) (F := F)
      (div_nonneg hM.le (by norm_num)) hG hH hF hs (fun l => hSup l x hx) hGrad hHess
      hBackground.1 hBackground.2 j
    change _ ≤ K * ((G + F) ^ 2 + (M/2 + F) * (H + F)) at h
    refine h.trans ?_
    have h₁ : (G + F) ^ 2 ≤ 2 * G ^ 2 + 2 * F := by
      nlinarith [sq_nonneg (G-F), mul_le_mul_of_nonneg_left hF₁ hF]
    have h₂ : (M/2 + F) * (H + F) ≤ M * H + F := by
      calc
        _ ≤ M * (H + F) :=
          mul_le_mul_of_nonneg_right (by linarith only [hFM]) (add_nonneg hH hF)
        _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left hF hM₁)
    change _ ≤ (2 * K) * (G ^ 2 + M * H + 2 * F)
    have h₃ := add_le_add h₁ h₂
    have h₄ := mul_le_mul_of_nonneg_left h₃ hK.le
    nlinarith [mul_nonneg hK.le (mul_nonneg hM.le hH), mul_nonneg hK.le hF]
  have h := hInterior hb z hM.le hMμ (show 0 ≤ 2 * F by positivity)
    (fun j x hx => (hSup j x hx).trans (by linarith [hM.le])) hBounds
  have hFpow : F ≤ B₀ * r ^ p := by
    dsimp [F]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hp) hB₀
  refine h.trans ?_
  calc
    _ ≤ C * (Cval * r ^ p + 2 * (B₀ * r ^ p)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hVal r z hrVal hz)
        (mul_le_mul_of_nonneg_left hFpow (by norm_num))) hC.le
    _ = _ := by ring

private theorem reopenedSpatialDecayOfBallValue {a : Aux}
    (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
    {p R V H : ℝ} (hR : 1 ≤ R) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hVal : ∀ (r : ℝ) (z : Space3), R ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryBallValueL4 (dilatedAux a r) z ≤ V * r ^ p)
    (hHess : ∀ (r : ℝ) (z : Space3), R ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) (dilatedAux a r)) ≤ H * r ^ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot a j x‖ ≤ C * ‖x‖ ^ p ∧
        ∀ i, ‖partialD (auxiliarySlot a j) i x‖ ≤ C * ‖x‖ ^ (p - 1) := by
  obtain ⟨C,hC,hMorrey⟩ := exists_cutoff_pointwise_of_L4
  refine ⟨C * (V+H),by positivity,fun x hx j => ?_⟩
  let r := ‖x‖
  let z := r⁻¹ • x
  have hr : 0 < r := zero_lt_one.trans_le (hR.trans hx)
  have hz : ‖z‖ = 1 := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hxz : r • z = x := by dsimp [z]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let b := dilatedAux a r
  have hb (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot b j) := by
    rw [show auxiliarySlot b j = fun y => auxiliarySlot a j (r • y) from
      funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (show ContDiff ℝ 2 (fun y : Space3 => r • y) from contDiff_id.const_smul r)
  obtain ⟨hm₀,hm₁⟩ := hMorrey b z hb j
  have hUpper : C * (auxiliaryValueL4 (cutAux (entranceBallCutoff z 0) b) +
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) b)) ≤ C * (V+H) * r ^ p :=
    (mul_le_mul_of_nonneg_left (add_le_add
      ((cutoff_value_L4_le_ball b (fun j => (hb j).continuous) z 0).trans (hVal r z hx (by rw [hz]; norm_num)))
      (hHess r z hx (by rw [hz]; norm_num))) hC.le).trans_eq (by ring)
  refine ⟨?_,fun i => ?_⟩
  · have hm := hm₀.trans hUpper
    change ‖auxiliarySlot (dilatedAux a r) j z‖ ≤ _ at hm
    rw [auxiliarySlot_dilatedAux, hxz] at hm
    exact hm
  · have hm := (hm₁ i).trans hUpper
    change ‖partialD (auxiliarySlot (dilatedAux a r) j) i z‖ ≤ _ at hm
    rw [show auxiliarySlot (dilatedAux a r) j = fun y => auxiliarySlot a j (r • y) from
      funext (auxiliarySlot_dilatedAux _ _ _),
      partialD_spatialDilate ((ha j).of_le (by simp)), Pi.smul_apply, smul_eq_mul, hxz, norm_mul,
      Real.norm_of_nonneg hr.le] at hm
    change _ ≤ C * (V + H) * r ^ (p - 1)
    apply le_of_mul_le_mul_left _ hr
    calc
      _ ≤ C * (V+H) * r ^ p := hm
      _ = _ := by
        rw [mul_left_comm r]
        congr 1
        calc
          _ = r ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]

/-- At a fixed phase the actual reopened graph has inverse-half-distance
values, inverse-three-halves-distance gradients, and the same inverse-half-distance
Lebesgue L⁴ price for its dilated cutoff Hessian. Constants are uniform in the
spatial point and annulus and may depend on the fixed data and phase. -/
theorem reopenedOffer_firstAnnularDecay
    {c : Constants} {S ξ t : ℝ} {v : CarrierData} {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    (hend : ∀ j, Tendsto (auxiliarySlot (A θ) j) (Bornology.cobounded Space3) (𝓝 0))
    (hSix : ∀ j, MemLp (auxiliarySlot (A θ) j) 6 volume)
    {Rback B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hBack : ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularBackground c v (Z θ) t r x (B₀ / r)) :
    ∃ R P C : ℝ, 1 ≤ R ∧ 0 ≤ P ∧ 0 ≤ C ∧
      (∀ (x : Space3), R ≤ ‖x‖ → ∀ j,
        ‖auxiliarySlot (A θ) j x‖ ≤ P * ‖x‖ ^ (-1 / 2 : ℝ) ∧
          ∀ i, ‖partialD (auxiliarySlot (A θ) j) i x‖ ≤ P * ‖x‖ ^ (-3 / 2 : ℝ)) ∧
      (∀ (r : ℝ) (z : Space3), R ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
        auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) (dilatedAux (A θ) r)) ≤
          C * r ^ (-1 / 2 : ℝ)) := by
  have ha (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (A θ) j) :=
    (hAux θ j).of_le (by decide)
  obtain ⟨V,hV,hValue⟩ := reopenedDilatedBallValueL4 (fun j => (ha j).continuous) hSix
  obtain ⟨R,C,hR,hC,hHess⟩ := reopenedOffer_annular_hessian_L4_of_ballValue hv hAux hWeak θ hOld hend
    hB₀ hBack (p := -1 / 2) (Rval := 1) (by norm_num) le_rfl hV
    (fun r z hr _ => hValue r z (zero_lt_one.trans_le hr))
  obtain ⟨P,hP,hPoint⟩ := reopenedSpatialDecayOfBallValue ha hR hV hC
    (fun r z hr _ => hValue r z (zero_lt_one.trans_le (hR.trans hr))) hHess
  refine ⟨R,P,C,hR,hP,hC,?_,hHess⟩
  simpa only [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] using hPoint

end QG.Scalar.Geometry.AuxiliaryPrice
