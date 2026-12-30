import QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestColumn
import Mathlib.Analysis.Normed.Group.Tannery

/-! The spin-transported physical crossings as one screened rest column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private ShapeL2 selectSpin quasi_selectSpin from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinAction
open private continuousAt_compLp_of_strong from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp RestHilbert.E 2 angularPhase

/-- The ordinary contribution in a single outgoing occupation. -/
def fixedTotalPhysicalOrdinaryColumnTerm (A : CollisionData) (c : Constants)
    (P : futureCone) (n : ℕ) : ExitColumn :=
  ((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).compLp
    (ordinaryMixedRestColumnLp A c n P)

/-- The added marked contribution in occupation three. -/
def fixedTotalPhysicalAddedColumnTerm (A : CollisionData) (c : Constants)
    (P : futureCone) : ExitColumn :=
  ((fixedTotalRestColumnInclusion 1).comp (mixedRestSpinAction 1 P)).compLp
    (markedPhysicalRestColumnLp A c P)

/-- The complete ordinary and added marked exit in the common screened
occupation sum. Its outgoing spin slots are transported before projection. -/
def fixedTotalPhysicalMixedColumnLp (A : CollisionData) (c : Constants)
    (P : futureCone) : ExitColumn :=
  (∑' n, fixedTotalPhysicalOrdinaryColumnTerm A c P n) +
    fixedTotalPhysicalAddedColumnTerm A c P

private def spinWeight (n : ℕ) : ℝ := 2 * 10 ^ (2 * (n+2))

private theorem spinWeight_pos (n : ℕ) : 0 < spinWeight n := by
  unfold spinWeight
  positivity

private theorem norm_mixedRestSpinAction_le_weight (n : ℕ) (P : futureCone) :
    ‖mixedRestSpinAction n P‖ ≤ spinWeight n := by
  refine (norm_mixedRestSpinAction_le n P).trans ?_
  have hcard : Fintype.card (Spins (2+n)) = 10 ^ (2+n) := by simp
  have hone : (1 : ℝ) ≤ 10 ^ (2+n) := one_le_pow₀ (by norm_num)
  have hs : Real.sqrt (10 ^ (2+n) : ℝ) ≤ 10 ^ (2+n) := by
    have h := Real.sqrt_le_sqrt (le_mul_of_one_le_right (zero_le_one.trans hone) hone)
    simpa only [← pow_two, Real.sqrt_sq (zero_le_one.trans hone)] using h
  have htwo : Real.sqrt 2 ≤ 2 := by
    simpa only [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
      Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, spinWeight, Nat.mul_comm, pow_mul,
    show n+2 = 2+n by omega]
  simpa only [pow_two] using
    mul_le_mul htwo (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hone))
      (mul_nonneg (zero_le_one.trans hone) (Real.sqrt_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)

private theorem physicalColumn_norm_le (n : ℕ) (P : futureCone)
    (f : Lp (ShapeL2 n) 2 angularPhase) :
    ‖((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).compLp f‖ ≤
      spinWeight n * ‖f‖ := by
  refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_fixedTotalRestColumnInclusion_le n)).trans
    (norm_mixedRestSpinAction_le_weight n P)

private theorem continuousAt_physicalColumn (n : ℕ) (P : futureCone)
    (f : futureCone → Lp (ShapeL2 n) 2 angularPhase) (hf : ContinuousAt f P) :
    ContinuousAt (fun Q =>
      ((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n Q)).compLp (f Q)) P := by
  let T (Q : futureCone) := (mixedRestSpinAction n Q).compLpL 2 angularPhase
  have hT (Q : futureCone) : ‖T Q‖ ≤ spinWeight n :=
    (ContinuousLinearMap.norm_compLpL_le _).trans (norm_mixedRestSpinAction_le_weight n Q)
  have h₁ : Tendsto (fun Q => T Q (f Q - f P)) (𝓝 P) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun Q => spinWeight n * ‖f Q - f P‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · exact Eventually.of_forall fun Q => ((T Q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hT Q) (norm_nonneg _))
    · simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul (spinWeight n)
  have h₂ : Tendsto (fun Q => T Q (f P)) (𝓝 P) (𝓝 (T P (f P))) :=
    continuousAt_mixedRestSpinAction_columns n P (f P)
  have h : ContinuousAt (fun Q => T Q (f Q)) P := by
    have hs := h₁.add h₂
    simp only [map_sub, sub_add_cancel, zero_add] at hs
    exact hs
  have hc := ((fixedTotalRestColumnInclusion n).compLpL 2 angularPhase).continuous.continuousAt.comp h
  apply hc.congr_of_eventuallyEq
  exact Eventually.of_forall fun Q => by
    apply Lp.ext
    filter_upwards [(fixedTotalRestColumnInclusion n).coeFn_compLp (T Q (f Q)),
      (mixedRestSpinAction n Q).coeFn_compLp (f Q),
      ((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n Q)).coeFn_compLp (f Q)]
      with a h₁ h₂ h₃
    change _ = ((fixedTotalRestColumnInclusion n).compLp (T Q (f Q))) a
    exact h₃.trans (by rw [h₁, show T Q (f Q) a = _ from h₂]; rfl)

private theorem spinWeight_eq (n : ℕ) :
    spinWeight n = 2 * Real.exp ((2 * Real.log 10) * ((n+2 : ℕ) : ℝ)) := by
  rw [spinWeight, show 2 * Real.log 10 * ((n+2 : ℕ) : ℝ) =
    ((2 * (n+2) : ℕ) : ℝ) * Real.log 10 by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]

/-- With the selected ordinary ceilings the physical screened crossing
has an absolutely convergent degree sum and is continuous at every future
total in the small-mass chart. Its norm retains the cubic mass bound. -/
theorem exists_fixedTotalPhysicalMixedColumnLp (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants), ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
        ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 → ∀ (P : futureCone),
          let z := c.vertex * invariantMass P
          z < 1 →
            Summable (fun n => ‖fixedTotalPhysicalOrdinaryColumnTerm A c P n‖) ∧
            ContinuousAt (fixedTotalPhysicalMixedColumnLp A c) P ∧
            ‖fixedTotalPhysicalMixedColumnLp A c P‖ ≤ C * z^3 * (1 + Real.log (1/z))^b := by
  obtain ⟨R₀, _, hR₀p, hR₀c, hBudget⟩ := exists_ordinaryMixedRestColumnLp_weighted_sum cap hcap
  obtain ⟨R, hRanti, hRp, hRc, hReserve⟩ := exists_ordinaryMixedRestColumnLp_degreeReserve R₀ hR₀p
  refine ⟨R, hRanti, hRp, (fun d => (hRc d).trans (hR₀c d)), fun c => ?_⟩
  let θ := 2 * Real.log 10
  have hθ : 0 ≤ θ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  obtain ⟨C, hC, hCbound⟩ := hBudget θ hθ
  obtain ⟨D, hD, b, hMark⟩ := exists_markedPhysicalRestColumnLp_cubic c
  let Db := spinWeight 1 * D
  have hDb : 0 ≤ Db := mul_nonneg (spinWeight_pos 1).le hD
  refine ⟨2*C + Db, add_nonneg (mul_nonneg (by norm_num) hC) hDb,
    max 15 b, ?_⟩
  intro A hA hRs P z hz
  let L := 1 + Real.log (1/z)
  have hz₀ : 0 < z := mul_pos (vertex_pos c) (invariantMass_pos_of_future P P.property)
  have hL : 1 ≤ L := le_add_of_nonneg_right
    (Real.log_nonneg ((le_div_iff₀ hz₀).mpr (by simpa using hz.le)))
  let T (Q : futureCone) := fixedTotalPhysicalOrdinaryColumnTerm A c Q
  let B (n : ℕ) := 2 * ordinaryDegreeBudget 1 θ univ (n+4)
  have hB : Summable B :=
    ((summable_nat_add_iff 4).mpr (summable_ordinaryDegreeBudget zero_le_one θ univ)).mul_left 2
  have hUnif (Q : futureCone) (hQz : c.vertex * invariantMass Q ≤ 1) (n : ℕ) :
      ‖T Q n‖ ≤ B n := by
    have hres := hReserve A hA c n Q.property
    have ht := physicalColumn_norm_le n Q (ordinaryMixedRestColumnLp A c n Q)
    change ‖T Q n‖ ≤ spinWeight n * ‖ordinaryMixedRestColumnLp A c n Q‖ at ht
    let x := c.vertex * invariantMass Q
    change ‖ordinaryMixedRestColumnLp A c n Q‖ ≤ ordinaryDegreeBudget x 0 univ (n+4) at hres
    refine ht.trans ((mul_le_mul_of_nonneg_left hres (spinWeight_pos n).le).trans ?_)
    by_cases hd : 5 ≤ n+4 ∧ n+4 ∈ (univ : Set ℕ)
    · have hxpow : x ^ ((n+4 : ℕ)-2-1/4 : ℝ) ≤ 1 := by
        apply Real.rpow_le_one (mul_nonneg (vertex_pos c).le
          (invariantMass_pos_of_future Q Q.property).le) hQz
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have he : Real.exp (θ * ((n+2 : ℕ) : ℝ)) ≤ Real.exp (θ * ((n+4 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hθ)
      simp only [B, spinWeight_eq, ordinaryDegreeBudget, ite_eq_left hd, zero_mul, Real.exp_zero,
        mul_one, Real.one_rpow]
      calc
        _ ≤ (2 * Real.exp (θ * ((n+4 : ℕ) : ℝ))) *
            (Real.exp (-((n+4 : ℕ) : ℝ)^3) * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
            (mul_le_mul_of_nonneg_left hxpow (Real.exp_nonneg _))
            (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (mul_nonneg (vertex_pos c).le
              (invariantMass_pos_of_future Q Q.property).le) _)) (by positivity)
        _ = _ := by ring
    · simp only [B, ordinaryDegreeBudget, ite_eq_right hd, mul_zero, le_refl]
  have hsum := hB.of_nonneg_of_le (fun n => norm_nonneg _) (hUnif P hz.le)
  have hlocal : ∀ᶠ Q : futureCone in 𝓝 P, c.vertex * invariantMass Q < 1 := by
    have hc : Continuous (fun Q : futureCone => c.vertex * invariantMass Q) := by
      unfold invariantMass minkowski
      fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds hz)
  have hContOrd : ContinuousAt (fun Q => ∑' n, T Q n) P :=
    tendsto_tsum_of_dominated_convergence hB
      (fun n => continuousAt_physicalColumn n P _ ((continuousAt_ordinaryMixedRestColumnLp
        A c n P.property).comp continuous_subtype_val.continuousAt))
      (hlocal.mono fun Q hQ => hUnif Q hQ.le)
  have hContMark : ContinuousAt (fixedTotalPhysicalAddedColumnTerm A c) P :=
    continuousAt_physicalColumn 1 P _ ((continuousAt_markedPhysicalRestColumnLp A c hRs
      P.property hz).comp continuous_subtype_val.continuousAt)
  refine ⟨hsum, hContOrd.add hContMark, ?_⟩
  obtain ⟨hsW, hsumW⟩ := hCbound A (fun d => (hA d).trans (hRc d)) c P.property hz.le
  have hweighted (n : ℕ) :
      ‖T P n‖ ≤ 2 * (Real.exp (θ * ((n+2 : ℕ) : ℝ)) * ‖ordinaryMixedRestColumnLp A c n P‖) := by
    simpa only [T, fixedTotalPhysicalOrdinaryColumnTerm, spinWeight_eq, θ, mul_assoc] using
      physicalColumn_norm_le n P (ordinaryMixedRestColumnLp A c n P)
  have hOrd : ‖∑' n, T P n‖ ≤ (2*C) * z^3 * L^15 := by
    have hn := (norm_tsum_le_tsum_norm hsum).trans
      (hsum.tsum_le_tsum hweighted (hsW.mul_left 2))
    rw [tsum_mul_left] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left hsumW (by norm_num)).trans_eq (by ring))
  have hAdded : ‖fixedTotalPhysicalAddedColumnTerm A c P‖ ≤ Db * z^3 * L^b :=
    (physicalColumn_norm_le 1 P (markedPhysicalRestColumnLp A c P)).trans
      ((mul_le_mul_of_nonneg_left (hMark A P hRs P.property hz) (spinWeight_pos 1).le).trans_eq
        (by dsimp only [Db, L]; ring))
  calc
    _ ≤ (2*C) * z^3 * L^15 + Db * z^3 * L^b := (norm_add_le _ _).trans (add_le_add hOrd hAdded)
    _ ≤ (2*C) * z^3 * L^(max 15 b) + Db * z^3 * L^(max 15 b) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

end QG.Scalar.Scattering
