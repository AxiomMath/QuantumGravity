import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPicard
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Transfer logarithmic derivative bounds on the supported Picard map to its fixed point. -/

noncomputable section
open Filter Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace QG.Scalar.Scattering

/-- The normalized trial profile on the real logarithmic mass axis. -/
def mixedAdjustmentLogProfile {T : ℝ} (r : MixedAdjustmentTrial T) (x : ℝ) : ℝ :=
  r.val ⟨Real.exp x, Real.exp_pos x⟩

private theorem derivative_sub_le_of_uniform_bounds {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hfg : Differentiable ℝ (deriv (f - g)))
    {B D δ : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hDifference : ∀ x, ‖f x - g x‖ ≤ D) (hSecond : ∀ x, ‖deriv (deriv (f - g)) x‖ ≤ B)
    (x : ℝ) : ‖deriv f x - deriv g x‖ ≤ 2 * D / δ + B * δ := by
  let w := f - g
  have hw : Differentiable ℝ w := hf.sub hg
  obtain ⟨y, hy, hSlope⟩ := exists_deriv_eq_slope w (lt_add_of_pos_right x hδ)
    hw.continuous.continuousOn hw.differentiableOn
  have hY : ‖y - x‖ ≤ δ := by rw [Real.norm_of_nonneg (sub_nonneg.mpr hy.1.le)]; linarith [hy.2]
  have hDv := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hfg z) (fun z _ => hSecond z) (mem_univ x) (mem_univ y)
  have hSlopeBound : ‖deriv w y‖ ≤ 2 * D / δ := by
    rw [hSlope, add_sub_cancel_left, norm_div, Real.norm_of_nonneg hδ.le]
    apply div_le_div_of_nonneg_right _ hδ.le
    exact (norm_sub_le _ _).trans (by simpa only [w, Pi.sub_apply, two_mul] using
      (add_le_add (hDifference (x+δ)) (hDifference x)))
  rw [← deriv_sub (hf x) (hg x)]
  change ‖deriv w x‖ ≤ _
  calc
    _ ≤ ‖deriv w x - deriv w y‖ + ‖deriv w y‖ := norm_le_norm_sub_add _ _
    _ ≤ B * δ + 2 * D / δ := by
      rw [norm_sub_rev]
      exact add_le_add (hDv.trans (mul_le_mul_of_nonneg_left hY hB)) hSlopeBound
    _ = _ := add_comm _ _

private theorem smooth_of_uniform_log_derivative_bounds {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hbound : ∀ j, ∃ C ≥ (0 : ℝ), ∀ n x, ‖iteratedDeriv j (f n) x‖ ≤ C)
    (hlim : TendstoUniformly f g atTop) :
    ContDiff ℝ ∞ g ∧ ∀ j, ∃ C ≥ (0 : ℝ), ∀ x, ‖iteratedDeriv j g x‖ ≤ C := by
  choose C hC hbound using hbound
  let F (j n : ℕ) : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (iteratedDeriv j (f n))
      ((hf n).continuous_iteratedDeriv j (by simp)) (C j) (hbound j n)
  have hF (j n : ℕ) : ⇑(F j n) = iteratedDeriv j (f n) := rfl
  have hDeriv (j n : ℕ) : Differentiable ℝ (F j n) := by
    rw [hF]
    exact (hf n).differentiable_iteratedDeriv j
      (ENat.natCast_lt_of_coe_top_le_withTop (by rfl) j)
  have hNext (j n : ℕ) : deriv (F j n) = F (j+1) n := by
    rw [hF, hF, iteratedDeriv_succ]
  have hCauchy (j : ℕ) : CauchySeq (F j) := by
    induction j with
    | zero =>
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hlim) (ε/3) (by positivity))
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ((BoundedContinuousFunction.dist_le
        (by positivity : 0 ≤ (ε/3)+(ε/3))).mpr fun x => ?_) (by linarith)⟩
      simp only [hF, iteratedDeriv_zero]
      exact (dist_triangle (f m x) (g x) (f n x)).trans
        (add_le_add ((dist_comm _ _).trans_lt (hN m hm x)).le (hN n hn x).le)
    | succ j ih =>
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      let B := 2 * C (j+2)
      let δ := ε / (4 * (B+1))
      have hB : 0 ≤ B := mul_nonneg (by norm_num) (hC (j+2))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ih (δ * ε / 8) (by positivity)
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ((BoundedContinuousFunction.dist_le
        (by positivity : 0 ≤ ε/2)).mpr fun x => ?_) (half_lt_self hε)⟩
      rw [dist_eq_norm, ← hNext, ← hNext]
      have hd : deriv (⇑(F j m) - ⇑(F j n)) = ⇑(F (j+1) m) - ⇑(F (j+1) n) := by
        funext z
        rw [deriv_sub (hDeriv j m z) (hDeriv j n z), hNext, hNext, Pi.sub_apply]
      have h := derivative_sub_le_of_uniform_bounds (hDeriv j m) (hDeriv j n)
        (by rw [hd]; exact (hDeriv (j+1) m).sub (hDeriv (j+1) n)) hδ hB
        (fun z => ((BoundedContinuousFunction.dist_coe_le_dist z).trans_lt (hN m hm n hn)).le) ?_ x
      · refine h.trans ?_
        have h₁ : 2 * (δ * ε / 8) / δ = ε / 4 := by field_simp [hδ.ne']; ring
        have h₂ : B * δ ≤ ε / 4 := by
          dsimp only [δ]
          rw [← mul_div_assoc]
          exact (div_le_iff₀ (show 0 < 4 * (B+1) by positivity)).mpr (by nlinarith)
        linarith
      · intro z
        rw [hd, deriv_sub (hDeriv (j+1) m z) (hDeriv (j+1) n z), hNext, hNext]
        have h := (norm_sub_le (F (j+2) m z) (F (j+2) n z)).trans
          (add_le_add (hbound (j+2) m z) (hbound (j+2) n z))
        exact h.trans_eq (by dsimp [B]; ring)
  choose G hG using fun j => cauchySeq_tendsto_of_complete (hCauchy j)
  have hUniform (j : ℕ) : TendstoUniformly (fun n => ⇑(F j n)) (G j) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hG j)
  have hChain (j : ℕ) (x : ℝ) : HasDerivAt (G j) (G (j+1) x) x := by
    refine hasDerivAt_of_tendstoUniformly (hUniform (j+1)) (Eventually.of_forall fun n y => ?_)
      (hUniform j).tendsto_at x
    rw [← hNext]
    exact (hDeriv j n y).hasDerivAt
  have hIdent (j : ℕ) : iteratedDeriv j g = ⇑(G j) := by
    induction j with
    | zero =>
      rw [iteratedDeriv_zero]
      exact funext fun x => tendsto_nhds_unique (hlim.tendsto_at x) ((hUniform 0).tendsto_at x)
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun x => (hChain j x).deriv
  constructor
  · apply contDiff_infty.mpr
    intro j
    refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun i _ => ?_, fun i _ => ?_⟩
    · rw [hIdent]; exact (G i).continuous
    · rw [hIdent]; exact fun x => (hChain i x).differentiableAt
  · intro j
    refine ⟨C j, hC j, fun x => ?_⟩
    rw [hIdent]
    exact le_of_tendsto ((hUniform j).tendsto_at x).norm (Eventually.of_forall fun n => hbound j n x)

/-- The derivative prices on the logarithmic axis are uniform up to the
upper edge, with an independent constant for each order. -/
def MixedLogRegular {T : ℝ} (r : MixedAdjustmentTrial T) : Prop :=
  ContDiff ℝ ∞ (mixedAdjustmentLogProfile r) ∧
    ∀ j, ∃ C ≥ (0 : ℝ), ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) x‖ ≤ C

theorem MixedLogRegular.bounds {T : ℝ} {r : MixedAdjustmentTrial T}
    (hr : MixedLogRegular r) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ j ≤ k, ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) x‖ ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C,hC,h⟩ := hr.2 0
    exact ⟨C,hC,fun j hj => Nat.eq_zero_of_le_zero hj ▸ h⟩
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,_,hD⟩ := hr.2 (k+1)
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    intro j hj x
    rcases eq_or_lt_of_le hj with rfl|hj
    · exact (hD x).trans (le_max_right _ _)
    · exact (h j (Nat.le_of_lt_succ hj) x).trans (le_max_left _ _)

private theorem smooth_mixedAdjustmentProfile_of_invariant {T : ℝ}
    {Φ : MixedAdjustmentTrial T → MixedAdjustmentTrial T} (hΦ : ContractingWith (1/2 : ℝ≥0) Φ)
    (P : MixedAdjustmentTrial T → Prop) (hzero : P 0) (hstep : ∀ r, P r → P (Φ r))
    (hSmooth : ∀ r, P r → ContDiff ℝ ∞ (mixedAdjustmentLogProfile r))
    (hDerivatives : ∀ j > 0, ∀ D ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ r, P r →
      (∀ i < j, ∀ x, ‖iteratedDeriv i (mixedAdjustmentLogProfile r) x‖ ≤ D) →
      ∀ B ≥ (0 : ℝ), (∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) x‖ ≤ B) →
      ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile (Φ r)) x‖ ≤ B / 2 + C) :
    (∀ j : ℕ, ContDiffOn ℝ j (mixedAdjustmentProfile hΦ.fixedPoint) (Ioi 0)) ∧
    ∀ j, ∃ C ≥ (0 : ℝ), ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile hΦ.fixedPoint) x‖ ≤ C := by
  let r (n : ℕ) := Φ^[n] 0
  have hp (n : ℕ) : P (r n) := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      rw [show r (n+1) = Φ (r n) from Function.iterate_succ_apply' Φ n 0]
      exact hstep _ ih
  have hr (n : ℕ) := hSmooth _ (hp n)
  have hOrders (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ n i, i ≤ j →
      ∀ x, ‖iteratedDeriv i (mixedAdjustmentLogProfile (r n)) x‖ ≤ C := by
    induction j with
    | zero =>
      refine ⟨1,zero_le_one,fun n i hi x => ?_⟩
      rw [Nat.eq_zero_of_le_zero hi, iteratedDeriv_zero]
      exact ((r n).val.norm_coe_le_norm ⟨Real.exp x, Real.exp_pos x⟩).trans (r n).property.1
    | succ j ih =>
      obtain ⟨D,hD,hLower⟩ := ih
      obtain ⟨C,hC,hIter⟩ := hDerivatives (j+1) (Nat.succ_pos j) D hD
      refine ⟨max D (2*C), hD.trans (le_max_left _ _),?_⟩
      intro n i hi
      rcases eq_or_lt_of_le hi with rfl|hi
      · suffices ∀ x, ‖iteratedDeriv (j+1) (mixedAdjustmentLogProfile (r n)) x‖ ≤ 2*C from
          fun x => (this x).trans (le_max_right _ _)
        induction n with
        | zero =>
          change ∀ x, ‖iteratedDeriv (j+1) (fun _ : ℝ => (0 : ℝ)) x‖ ≤ 2*C
          simp [hC]
        | succ n hn =>
          rw [show r (n+1) = Φ (r n) from Function.iterate_succ_apply' Φ n 0]
          exact fun x => (hIter (r n) (hp n)
            (fun l hl => hLower n l (Nat.le_of_lt_succ hl)) (2*C) (by positivity) hn x).trans_eq
              (by ring)
      · exact fun x => (hLower n i (Nat.le_of_lt_succ hi) x).trans (le_max_left _ _)
  have hbound (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ n x, ‖iteratedDeriv j (mixedAdjustmentLogProfile (r n)) x‖ ≤ C := by
    obtain ⟨C,hC,h⟩ := hOrders j
    exact ⟨C,hC,fun n => h n j le_rfl⟩
  have hlim : TendstoUniformly (fun n => mixedAdjustmentLogProfile (r n))
      (mixedAdjustmentLogProfile hΦ.fixedPoint) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hΦ.tendsto_iterate_fixedPoint 0) ε hε] with n hn x
    rw [dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨Real.exp x, Real.exp_pos x⟩).trans_lt hn
  obtain ⟨hLog, hLogBounds⟩ := smooth_of_uniform_log_derivative_bounds hr hbound hlim
  refine ⟨fun j => ?_, hLogBounds⟩
  have hLogComp := ((contDiff_infty.mp hLog j).comp_contDiffOn
    (Real.contDiffOn_log.mono (fun x hx => ne_of_gt (show 0 < x from hx))))
  have hPower : ContDiffOn ℝ j (fun x : ℝ => x ^ (3/2 : ℝ)) (Ioi 0) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const (Or.inl (ne_of_gt (show 0 < x from hx)))).contDiffWithinAt
  refine (hPower.mul hLogComp).congr (fun x hx => ?_)
  rw [mixedAdjustmentProfile_pos hΦ.fixedPoint ⟨x,hx⟩]
  simp only [Function.comp_apply, mixedAdjustmentLogProfile, mixedProfileWeight,
    Real.exp_log (show 0 < x from hx)]

/-- A contraction that preserves smooth logarithmic profiles and bounds each
new highest derivative by half the old bound plus a constant depending on
the lower derivatives has a smooth fixed profile. The derivative estimates
are on the entire normalized logarithmic mass axis, including the upper edge. -/
theorem smooth_mixedAdjustmentProfile_of_picard {T : ℝ}
    {Φ : MixedAdjustmentTrial T → MixedAdjustmentTrial T} (hΦ : ContractingWith (1/2 : ℝ≥0) Φ)
    (hSmooth : ∀ r, ContDiff ℝ ∞ (mixedAdjustmentLogProfile r) →
      ContDiff ℝ ∞ (mixedAdjustmentLogProfile (Φ r)))
    (hDerivatives : ∀ j > 0, ∀ M : ℕ → ℝ, ∃ C ≥ (0 : ℝ), ∀ r,
      ContDiff ℝ ∞ (mixedAdjustmentLogProfile r) →
      (∀ i < j, ∀ x, ‖iteratedDeriv i (mixedAdjustmentLogProfile r) x‖ ≤ M i) →
      ∀ B ≥ (0 : ℝ), (∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) x‖ ≤ B) →
      ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile (Φ r)) x‖ ≤ B / 2 + C) :
    (∀ j : ℕ, ContDiffOn ℝ j (mixedAdjustmentProfile hΦ.fixedPoint) (Ioi 0)) ∧
    ∀ j, ∃ C ≥ (0 : ℝ), ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile hΦ.fixedPoint) x‖ ≤ C := by
  exact smooth_mixedAdjustmentProfile_of_invariant hΦ
    (fun r => ContDiff ℝ ∞ (mixedAdjustmentLogProfile r))
    (contDiff_const (c := (0 : ℝ))) hSmooth (fun _ h => h)
    (fun j hj D _ => hDerivatives j hj (fun _ => D))

/-- Smoothness only needs to be preserved on strict trials with bounded
logarithmic derivatives. The fixed point itself may lie on the boundary. -/
theorem smooth_mixedAdjustmentProfile_of_strict_picard {T : ℝ}
    {Φ : MixedAdjustmentTrial T → MixedAdjustmentTrial T} (hΦ : ContractingWith (1/2 : ℝ≥0) Φ)
    (hzero : ‖(Φ 0).val‖ ≤ 1/2)
    (hSmooth : ∀ r : MixedAdjustmentTrial T, ‖r.val‖ < 1 → MixedLogRegular r →
      ContDiff ℝ ∞ (mixedAdjustmentLogProfile (Φ r)))
    (hDerivatives : ∀ j > 0, ∀ D ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ r : MixedAdjustmentTrial T, ‖r.val‖ < 1 →
      MixedLogRegular r → (∀ i < j, ∀ x, ‖iteratedDeriv i (mixedAdjustmentLogProfile r) x‖ ≤ D) →
      ∀ B ≥ (0 : ℝ), (∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) x‖ ≤ B) →
      ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile (Φ r)) x‖ ≤ B / 2 + C) :
    (∀ j : ℕ, ContDiffOn ℝ j (mixedAdjustmentProfile hΦ.fixedPoint) (Ioi 0)) ∧
    ∀ j, ∃ C ≥ (0 : ℝ), ∀ x, ‖iteratedDeriv j (mixedAdjustmentLogProfile hΦ.fixedPoint) x‖ ≤ C := by
  have hstep (r : MixedAdjustmentTrial T) (h : ‖r.val‖ < 1 ∧ MixedLogRegular r) :
      ‖(Φ r).val‖ < 1 ∧ MixedLogRegular (Φ r) := by
    refine ⟨?_,hSmooth r h.1 h.2,?_⟩
    · have hd : dist (Φ r).val (Φ 0).val ≤ (1 / 2 : ℝ) * dist r.val 0 := by
        simpa only [Subtype.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
          show (0 : MixedAdjustmentTrial T).val = (0 : PositiveMassParameter →ᵇ ℝ) from rfl] using
          hΦ.dist_le_mul r 0
      rw [dist_zero_right, dist_eq_norm] at hd
      exact (norm_le_norm_sub_add _ (Φ 0).val).trans_lt
        ((add_le_add hd hzero).trans_lt (by linarith [h.1]))
    · intro j
      by_cases hj : j = 0
      · subst j
        rw [iteratedDeriv_zero]
        exact ⟨1,zero_le_one,fun x =>
          ((Φ r).val.norm_coe_le_norm ⟨Real.exp x,Real.exp_pos x⟩).trans (Φ r).property.1⟩
      obtain ⟨D,hD,hL⟩ := h.2.bounds j
      obtain ⟨C,hC,hIter⟩ := hDerivatives j (Nat.pos_of_ne_zero hj) D hD
      exact ⟨D/2+C,by positivity,hIter r h.1 h.2 (fun i hi => hL i hi.le) D hD (hL j le_rfl)⟩
  refine smooth_mixedAdjustmentProfile_of_invariant hΦ (fun r => ‖r.val‖ < 1 ∧ MixedLogRegular r)
    ?_ hstep (fun _ h => h.2.1) ?_
  · change ‖(0 : PositiveMassParameter →ᵇ ℝ)‖ < 1 ∧
      ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) ∧
      ∀ j, ∃ C ≥ (0 : ℝ), ∀ x, ‖iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) x‖ ≤ C
    refine ⟨by simp,contDiff_const,fun j => ⟨0,le_rfl,?_⟩⟩
    simp
  · intro j hj D hD
    obtain ⟨C,hC,hIter⟩ := hDerivatives j hj D hD
    exact ⟨C,hC,fun r hr => hIter r hr.1 hr.2⟩

end QG.Scalar.Scattering
