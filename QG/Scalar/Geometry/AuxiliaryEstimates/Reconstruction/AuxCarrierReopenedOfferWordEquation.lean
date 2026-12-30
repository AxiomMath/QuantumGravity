import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferExteriorBackground
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnularWords

/-! Finite-order Cartesian commutation and recovery of exterior derivatives. -/

noncomputable section
open MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry
open QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_spatialDilate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
open private exists_cutoff_pointwise_of_L4 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay
open private cutoff_value_L4_le_ball from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior
open private unit_ball_shell from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay
open private ball_L4_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSecondDecay

set_option maxHeartbeats 1300000

private theorem wordAux_regular {a : Aux} {n : ℕ} (w : List Axis)
    (ha : ∀ j, ContDiff ℝ (↑(n + w.length) : ℕ∞ω) (auxiliarySlot a j)) (j : AuxiliarySlot) :
    ContDiff ℝ n (auxiliarySlot (entranceSpatialAuxWord w a) j) := by
  rw [auxiliarySlot_entranceSpatialAuxWord]
  exact spatialDifferentialWord_contDiff w n (ha j)

private theorem wordAux_vacuumDivergence (c : Constants) {a : Aux} (w : List Axis)
    (ha : ∀ j, ContDiff ℝ (↑(3 + w.length) : ℕ∞ω) (auxiliarySlot a j)) (j : AuxiliarySlot) :
    divergence (fun i p => physicalVacuumFlux c (entranceSpatialAuxWord w a) p i j) =
      spatialDifferentialWord (divergence (fun i p => physicalVacuumFlux c a p i j)) w := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have ha' (l : AuxiliarySlot) : ContDiff ℝ (↑(3 + w.length) : ℕ∞ω) (auxiliarySlot a l) :=
      (ha l).of_le (by exact_mod_cast (show 3 + w.length ≤ 3 + (k :: w).length by simp))
    rw [entranceSpatialAuxWord, physicalVacuumDivergence_spatialDAux c
      (wordAux_regular w ha'), ih ha']
    rfl

/-- The exact dilated reopened equation commuted by any word allowed by the
graph's finite regularity. The right-hand side retains the old load. -/
theorem reopenedOffer_dilatedNewtonEquation_word {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)))
    (r : ℝ) (w : List Axis) (hw : w.length ≤ 17) (j : AuxiliarySlot) :
    let a := A θ
    let H₀ := fun x => offerDensityValues (Z θ) (t,r • x)
    let D₀ := fun x => scaleRates r (offerDensityRates c (Z θ) (t,r • x))
    let H₁ := fun x => reopenedOfferValues c v (Z θ) t a (r • x)
    let D₁ := fun x => scaleRates r (reopenedOfferRates c v (Z θ) t a (r • x))
    divergence (fun i x => physicalVacuumFlux c (entranceSpatialAuxWord w (dilatedAux a r)) x i j) =
      spatialDifferentialWord (fun x =>
        (valueSource c (H₁ x) (D₁ x) (D₁ x) j -
          divergence (fun i y => fluxSource c (H₁ y) (D₁ y) (j,i)) x) -
        (valueSource c (H₀ x) (D₀ x) (D₀ x) j -
          divergence (fun i y => fluxSource c (H₀ y) (D₀ y) (j,i)) x)) w := by
  have hb (l : AuxiliarySlot) :
      ContDiff ℝ (↑(3 + w.length) : ℕ∞ω) (auxiliarySlot (dilatedAux (A θ) r) l) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact ((hAux θ l).of_le (by exact_mod_cast (show 3 + w.length ≤ 20 by omega))).comp
      (contDiff_id.const_smul r)
  dsimp only
  rw [wordAux_vacuumDivergence c w hb, funext (reopenedOffer_dilatedNewtonEquation hv hAux hWeak θ hOld r j)]

private theorem word_dilate {f : Function3} (r : ℝ) (w : List Axis)
    (hf : ContDiff ℝ (↑w.length : ℕ∞ω) f) :
    spatialDifferentialWord (fun y => f (r • y)) w =
      r ^ w.length • (fun y => spatialDifferentialWord f w (r • y)) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    have hlow : ContDiff ℝ (↑w.length : ℕ∞ω) f :=
      hf.of_le (by exact_mod_cast (Nat.le_succ w.length))
    have hs : ContDiff ℝ 1 (spatialDifferentialWord f w) := by
      apply spatialDifferentialWord_contDiff w 1
      rwa [show 1 + w.length = (k :: w).length by simp [Nat.add_comm]]
    change partialD (spatialDifferentialWord (fun y => f (r • y)) w) k =
      r ^ (w.length + 1) • (fun y => partialD (spatialDifferentialWord f w) k (r • y))
    rw [ih hlow]
    have hscale (s : ℝ) (g : Function3) : partialD (s • g) k = s • partialD g k := by
      funext y
      simp only [partialD, fderiv_const_smul_field, smul_apply, Pi.smul_apply]
    rw [hscale, partialD_spatialDilate hs, smul_smul, pow_succ]

/-- Recover a sharp pointwise word from the cutoff L⁴ prices, using only the
finite differentiability required by that word. -/
theorem reopenedOffer_next_decay_of_annular {a : Aux} (w : List Axis)
    (ha : ∀ j, ContDiff ℝ (↑(2 + w.length) : ℕ∞ω) (auxiliarySlot a j))
    {η R P : ℝ} (hη : 0 < η) (hR : 1 ≤ R) (hP : 0 ≤ P)
    (hCut : ∀ (r : ℝ) (z : Space3), R ≤ r → ‖z‖ = η →
      let b := cutAux (entranceBallCutoff z 0) (entranceSpatialAuxWord w (dilatedAux a r))
      auxiliaryValueL4 b + auxiliaryHessianL4 b ≤ P / r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space3, η * R ≤ ‖x‖ → ∀ j i,
      ‖spatialDifferentialWord (auxiliarySlot a j) (i :: w) x‖ ≤ C / ‖x‖ ^ (w.length + 2) := by
  obtain ⟨K,hK,hMorrey⟩ := exists_cutoff_pointwise_of_L4
  refine ⟨K*P*η^(w.length+2),by positivity,?_⟩
  intro x hx j i
  let r := ‖x‖ / η
  let z := r⁻¹ • x
  have hrR : R ≤ r := (le_div_iff₀ hη).mpr (by rwa [mul_comm])
  have hr : 0 < r := zero_lt_one.trans_le (hR.trans hrR)
  have hnorm : ‖x‖ = η * r := by dsimp [r]; field_simp
  have hz : ‖z‖ = η := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    change r⁻¹ * ‖x‖ = η
    rw [hnorm]
    field_simp
  have hxz : r • z = x := by dsimp [z]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let b := entranceSpatialAuxWord w (dilatedAux a r)
  have hb (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot b l) := by
    apply wordAux_regular
    intro k
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha k).comp (contDiff_id.const_smul r)
  have h := (hMorrey b z hb j).2 i
  have hprice := h.trans (mul_le_mul_of_nonneg_left (hCut r z hrR hz) hK.le)
  change ‖partialD (auxiliarySlot (entranceSpatialAuxWord w (dilatedAux a r)) j) i z‖ ≤ _ at hprice
  rw [auxiliarySlot_entranceSpatialAuxWord] at hprice
  change ‖spatialDifferentialWord (auxiliarySlot (dilatedAux a r) j) (i :: w) z‖ ≤ _ at hprice
  have hf : ContDiff ℝ (↑(i :: w).length : ℕ∞ω) (auxiliarySlot a j) :=
    (ha j).of_le (by exact_mod_cast (show (i :: w).length ≤ 2 + w.length by simp))
  rw [funext (auxiliarySlot_dilatedAux a r j), word_dilate r (i :: w) hf] at hprice
  simp only [Pi.smul_apply, smul_eq_mul, hxz, List.length_cons, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hr.le _)] at hprice
  calc
    _ ≤ K * P / r ^ (w.length + 2) := by
      rw [le_div_iff₀ (pow_pos hr _)]
      calc
        _ = (r ^ (w.length + 1) * ‖spatialDifferentialWord (auxiliarySlot a j) (i :: w) x‖) * r := by
          rw [show w.length + 2 = w.length + 1 + 1 by omega, pow_succ]
          ring
        _ ≤ (K * (P / r)) * r := mul_le_mul_of_nonneg_right hprice hr.le
        _ = K * P := by field_simp
    _ = _ := by rw [hnorm, mul_pow]; field_simp

/-- The precise restricted L⁴ source hypothesis for the next exterior step.
The divergence is that of the word on the given auxiliary graph. -/
def ExteriorWordSourcePrice (c : Constants) (a : Aux) (n : ℕ) (η : ℝ) : Prop :=
  ∃ R K P : ℝ, 1 ≤ R ∧ 0 ≤ K ∧ 0 ≤ P ∧
    ∀ (r : ℝ) (z : Space3), R ≤ r → η ≤ ‖z‖ →
    ∀ w : List Axis, w.length = n →
      let d := entranceSpatialAuxWord w (dilatedAux a r)
      let U := closedBall z (1/4)
      ∃ W : Function3, (∀ x, 0 ≤ W x) ∧ MemLp W 4 (volume.restrict U) ∧
        lpNorm W 4 (volume.restrict U) ≤ P / r ∧
        ∀ j x, x ∈ U → ‖divergence (fun i y => physicalVacuumFlux c d y i j) x‖ ≤
          K * ((K / r) * (∑ l : (AuxiliarySlot × Axis) × Axis,
            ‖partialD (partialD (auxiliarySlot d l.1.1) l.1.2) l.2 x‖) + W x)

/-- The finite interior estimate absorbs the top Hessian in the word source
and preserves the inverse-distance cutoff bounds. -/
theorem exterior_cutoffWords_of_source {c : Constants} {a : Aux} {n : ℕ}
    (ha : ∀ j, ContDiff ℝ (↑(2 + n) : ℕ∞ω) (auxiliarySlot a j))
    {η : ℝ} (hη : 1 ≤ η) (hSource : ExteriorWordSourcePrice c a n η)
    {T B : ℝ} (hB : 0 ≤ B)
    (hPoint : ∀ x : Space3, T ≤ ‖x‖ → ∀ w : List Axis, w.length = n →
      ∀ j, ‖spatialDifferentialWord (auxiliarySlot a j) w x‖ ≤ B / ‖x‖ ^ (n+1)) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧
      ∀ (r : ℝ) (z : Space3), R ≤ r → η ≤ ‖z‖ →
      ∀ w : List Axis, w.length = n →
        let d := cutAux (entranceBallCutoff z 0) (entranceSpatialAuxWord w (dilatedAux a r))
        auxiliaryValueL4 d + auxiliaryHessianL4 d ≤ C / r := by
  obtain ⟨R₀,K,P,hR₀,hK,hP,hPrice⟩ := hSource
  obtain ⟨μ,N,hμ,hN,hInterior⟩ := exists_entranceBall_hessian_L4_C2_with_remainder c hK
  let L := max ((2 : ℝ) ^ (n+1) * B) K
  have hL : 0 ≤ L := hK.trans (le_max_right _ _)
  let R := max R₀ (max (2*T) (L/μ))
  let V := (volume (closedBall (0 : Space3) (1/4)) ^ (1/4 : ℝ)).toReal
  let D := (Fintype.card AuxiliarySlot : ℝ) * (L * V)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨R,D + N * (D + P),hR₀.trans (le_max_left _ _),by positivity,?_⟩
  intro r z hr hz w hw
  dsimp only
  have hr₀ : R₀ ≤ r := (le_max_left _ _).trans hr
  have hrp : 0 < r := zero_lt_one.trans_le (hR₀.trans hr₀)
  let M := L/r
  have hM : 0 ≤ M := div_nonneg hL hrp.le
  have hMμ : M ≤ μ := by
    have h := (le_max_right (2*T) (L/μ)).trans ((le_max_right _ _).trans hr)
    exact (div_le_iff₀ hrp).mpr (by simpa only [mul_comm] using (div_le_iff₀ hμ).mp h)
  let d := entranceSpatialAuxWord w (dilatedAux a r)
  have hd (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot d j) := by
    apply wordAux_regular
    intro l
    rw [funext (auxiliarySlot_dilatedAux _ _ _), hw]
    exact (ha l).comp (contDiff_id.const_smul r)
  have hv (j : AuxiliarySlot) (x : Space3) (hx : x ∈ closedBall z (1/4)) :
      ‖auxiliarySlot d j x‖ ≤ M := by
    have hHalf : r/2 ≤ ‖r • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrp.le]
      have hs := unit_ball_shell ((by norm_num : (3/4 : ℝ) ≤ 1).trans (hη.trans hz)) hx
      nlinarith only [mul_le_mul_of_nonneg_left hs hrp.le]
    have hTx : T ≤ ‖r • x‖ := by
      have ht := (le_max_left (2*T) (L/μ)).trans ((le_max_right _ _).trans hr)
      exact (show T ≤ r/2 by linarith).trans hHalf
    have hreg : ContDiff ℝ (↑w.length : ℕ∞ω) (auxiliarySlot a j) :=
      (ha j).of_le (by exact_mod_cast (show w.length ≤ 2+n by omega))
    rw [show d = entranceSpatialAuxWord w (dilatedAux a r) from rfl,
      auxiliarySlot_entranceSpatialAuxWord, funext (auxiliarySlot_dilatedAux _ _ _), word_dilate r w hreg]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hrp.le _),hw]
    calc
      _ ≤ r ^ n * (B / ‖r • x‖ ^ (n+1)) :=
        mul_le_mul_of_nonneg_left (hPoint _ hTx w hw j) (by positivity)
      _ ≤ r ^ n * (B / (r/2) ^ (n+1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB (by positivity)
          (pow_le_pow_left₀ (by positivity) hHalf _)) (by positivity)
      _ = (2 : ℝ) ^ (n+1) * B / r := by
        rw [div_pow, div_div_eq_mul_div, pow_succ r]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hrp.le
  obtain ⟨W,hW,hWLp,hWP,hLoad⟩ := hPrice r z hr₀ hz w hw
  have hH := hInterior hd z hM hMμ hW hWLp hv (fun j x hx => ?_)
  swap
  · refine (hLoad j x hx).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hKM : K/r ≤ M := div_le_div_of_nonneg_right (le_max_right _ _) hrp.le
    have hJ : 0 ≤ ∑ l : (AuxiliarySlot × Axis) × Axis,
        ‖partialD (partialD (auxiliarySlot d l.1.1) l.1.2) l.2 x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h₁ := mul_le_mul_of_nonneg_right hKM hJ
    have h₂ := sq_nonneg (∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot d l.1) l.2 x‖)
    linarith only [h₁,h₂]
  have hVal : auxiliaryBallValueL4 d z ≤ D/r := by
    unfold auxiliaryBallValueL4
    exact (Finset.sum_le_sum (g := fun _ => M*V) (fun j _ =>
      ball_L4_bound (hd j).continuous z hM (hv j))).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [D,M]
        ring)
  exact (add_le_add ((cutoff_value_L4_le_ball d (fun j => (hd j).continuous) z 0).trans hVal)
    (hH.trans (mul_le_mul_of_nonneg_left (add_le_add hVal hWP) hN.le))).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
