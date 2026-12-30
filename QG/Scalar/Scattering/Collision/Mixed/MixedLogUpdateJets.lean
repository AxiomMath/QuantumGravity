import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentMeasuredUpdate
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedCrossingProduct

/-! The two full measured columns enter the logarithmic update through
one real inner product. Bounds are uniform over open subcharts, in
particular over the two-sided germs used for the Taylor substitution. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private norm_iteratedDeriv_bilinear_on
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedCrossingProduct

local notation "Column" => Lp ℂ 2 (angularPhase.prod angularPhase)

private theorem norm_add_logJets {V : Set ℝ} (hV : IsOpen V)
    {F G : ℝ → Column} (hF : ContDiffOn ℝ ∞ F V) (hG : ContDiffOn ℝ ∞ G V)
    {x : ℝ} (hx : x ∈ V) {k : ℕ} {A B : ℝ}
    (hA : ∀ i ≤ k, ‖iteratedDeriv i F x‖ ≤ A) (hB : ∀ i ≤ k, ‖iteratedDeriv i G x‖ ≤ B) :
    ∀ i ≤ k, ‖iteratedDeriv i (fun y => F y + G y) x‖ ≤ A+B := by
  intro i hi
  rw [iteratedDeriv_fun_add ((hF.of_le (by simp)).contDiffAt (hV.mem_nhds hx))
    ((hG.of_le (by simp)).contDiffAt (hV.mem_nhds hx))]
  exact (norm_add_le _ _).trans (add_le_add (hA i hi) (hB i hi))

private theorem norm_exp_logJets {V : Set ℝ} (hV : IsOpen V)
    {F : ℝ → Column} (hF : ContDiffOn ℝ ∞ F V)
    {x : ℝ} (hx : x ∈ V) (hx₀ : x ≤ 0) {k : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ i ≤ k, ‖iteratedDeriv i F x‖ ≤ A) :
    ∀ i ≤ k, ‖iteratedDeriv i (fun y => Real.exp (3/2*y) • F y) x‖ ≤ (5/2 : ℝ)^k * A := by
  intro i hi
  refine (norm_iteratedDeriv_exp_smul_on hV
    (hF.of_le (by simp : (i : WithTop ℕ∞) ≤ ∞)) hx (3/2)
    (fun l hl => hb l (hl.trans hi))).trans ?_
  rw [show |(3:ℝ)/2|+1 = 5/2 by norm_num]
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0:ℝ) ≤ 3/2) hx₀)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) he).trans (pow_le_pow_right₀ (by norm_num) hi)) hA

structure MixedLogUpdatePrices (A : CollisionData) (c : Constants) (s : Set ℝ) : Prop where
  smooth : ∀ {f : ℝ → ℝ} (hf : MixedLogTest f) {V : Set ℝ}, V ⊆ s →
    ∀ {U : ℝ → Column}, ContDiffOn ℝ ∞ U V → ContDiffOn ℝ ∞ (mixedLogUpdate A c hf U) V
  bound : ∀ k : ℕ, ∀ B ≥ (0 : ℝ), ∀ L ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ),
    ∀ {f : ℝ → ℝ} (hf : MixedLogTest f), (∀ i ≤ k, ∀ y, ‖iteratedDeriv i f y‖ ≤ B) →
      ∀ {V : Set ℝ}, IsOpen V → V ⊆ s → ∀ {U : ℝ → Column}, ContDiffOn ℝ ∞ U V →
      ∀ x ∈ V, (∀ i ≤ k, ‖iteratedDeriv i U x‖ ≤ L) →
        ‖iteratedDeriv k (mixedLogUpdate A c hf U) x‖ ≤ M

set_option maxHeartbeats 750000 in
/-- Select the mass ceiling before the order and all three jet prices. -/
theorem mixedLogUpdatePrices (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) :
    MixedLogUpdatePrices A c {x | Real.exp x < min 1 (A.edge/4)} := by
  obtain ⟨hRef,hDelta,hJet⟩ := mixedAngularNormalizedJets A c hCharge
  let e (y : ℝ) := Real.exp (3/2*y)
  have he : ContDiff ℝ ∞ e := by unfold e; fun_prop
  refine ⟨?_,?_⟩
  · intro f hf V hv U hU
    have hD := ((hDelta hf).mono hv).add hU
    have hF := hRef.mono hv
    exact hf.smooth.contDiffOn.sub (contDiffOn_const.mul
      (((hF.add hF).add (he.contDiffOn.smul hD)).inner ℝ hD))
  intro k B hB L hL
  obtain ⟨E,hE,hBound⟩ := hJet k B hB
  let H := E+L
  let P := E+E+(5/2 : ℝ)^k * H
  let Q := innerSL ℝ (E := Column)
  let κ := (physicalMixedAdjustmentSlope A)⁻¹
  have hH : 0 ≤ H := add_nonneg hE hL
  have hP : 0 ≤ P := by unfold P; positivity
  have hκ : 0 ≤ κ := inv_nonneg.mpr (physicalMixedAdjustmentSlope_pos A).le
  refine ⟨B + κ * (2^k * (‖Q‖ * P) * H),by positivity,?_⟩
  intro f hf hb V hV hv U hU x hx hu
  let F := mixedAngularReference A c
  let D (y : ℝ) := mixedAngularVariation A c hf y + U y
  let G (y : ℝ) := F y + F y + e y • D y
  have hF : ContDiffOn ℝ ∞ F V := hRef.mono hv
  have hD : ContDiffOn ℝ ∞ D V := ((hDelta hf).mono hv).add hU
  have hG : ContDiffOn ℝ ∞ G V := (hF.add hF).add (he.contDiffOn.smul hD)
  have hAt := hBound hf hb x (hv hx)
  have hd : ∀ i ≤ k, ‖iteratedDeriv i D x‖ ≤ H :=
    norm_add_logJets hV ((hDelta hf).mono hv) hU hx (fun i hi => (hAt i hi).2) hu
  have hff := norm_add_logJets hV hF hF hx (fun i hi => (hAt i hi).1)
    (fun i hi => (hAt i hi).1)
  have hx₀ := Real.exp_le_one_iff.mp ((le_of_lt (hv hx)).trans (min_le_left _ _))
  have hg : ∀ i ≤ k, ‖iteratedDeriv i G x‖ ≤ P :=
    norm_add_logJets hV (hF.add hF) (he.contDiffOn.smul hD) hx hff
      (norm_exp_logJets hV hD hx hx₀ hH hd)
  have hpair := norm_iteratedDeriv_bilinear_on hV (k := k) Q
    (hG.of_le (by simp)) (hD.of_le (by simp)) hx hP hg hd
  have hterm : ContDiffOn ℝ k (fun y => κ * Q (G y) (D y)) V :=
    (contDiffOn_const.mul ((Q.contDiff.comp_contDiffOn hG).clm_apply hD)).of_le (by simp)
  change ‖iteratedDeriv k (fun y => f y - κ * Q (G y) (D y)) x‖ ≤ _
  rw [iteratedDeriv_fun_sub (contDiff_infty.mp hf.smooth k).contDiffAt
    (hterm.contDiffAt (hV.mem_nhds hx)),iteratedDeriv_const_mul_field]
  refine (norm_sub_le _ _).trans (add_le_add (hb k le_rfl x) ?_)
  rw [norm_mul,Real.norm_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left hpair hκ

end QG.Scalar.Scattering
