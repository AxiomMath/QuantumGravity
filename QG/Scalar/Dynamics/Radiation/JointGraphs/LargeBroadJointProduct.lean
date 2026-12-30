import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointFactor
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileJet
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalSmooth

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N : ℕ} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

/-- The ordered profile product has the joint jet of the global smooth mask
and approximates it on every joint column. -/
theorem broad_joint_product {L d : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → Amp} {δ a : ℝ}
    {A R B S : ℕ → EndJ} (hL : Tendsto L atTop atTop) (hp : BroadPrices w L y)
    (hy : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n)))
    (hi : ∀ᶠ n in atTop, idealColourCutRadius w (i n) ≤ L n ^ 32)
    (hδ : 0 < δ) (ha : 0 < a)
    (hR : ∀ᶠ n in atTop, BroadCharge c (L n) (d n) (1 / idealColourCutRadius w (i n))
      (toAmp c (y n)) (A n) (R n))
    (hS : ∀ᶠ n in atTop, BroadCharge c (L n) (d n)
      ((w.J (i n)) ^ 32 / idealColourCutRadius w (i n)) (toAmp c (y n)) (B n) (S n))
    (k : ℕ) (hk : 2 ≤ k) :
    let s n := idealColourCutRadius w (i n)
    let u n := w.J (i n)
    let χ n := newtonColourLogFactor δ a (u n)
    let ψ n := newtonColourAffineFactor δ (u n)
    let x n := newtonProfileCentre c (L n) (d n) (1 / s n) (toAmp c (y n))
    let z n := newtonProfileCentre c (L n) (d n) ((u n) ^ 32 / s n) (toAmp c (y n))
    let U n := (completedSectors.displacement (L n • toAmp c (y n))).trans
      (completedSectors.scaling (L n))
    ∃ P : ℕ → EndJ,
      BroadJet Jc L P (fun n => ((χ n (x n) * ψ n (z n) : ℝ) : ℂ) • 1)
        (fun n => broadProfileFirst (χ n) (ψ n) (x n) (z n) (R n) (S n))
        (fun n => broadProfileSecond (χ n) (ψ n) (x n) (z n) (A n) (R n) (B n) (S n)) ∧
      ∀ v : ℕ → CoreJ, Einstein.JointColumn Jc L (fun n => (v n).1) →
        ∀ᶠ n in atTop, ‖newtonGlobalSmooth c δ a (d n) (s n) (u n) (U n (v n).1) -
          U n (P n (v n)).1‖ ≤ L n ^ (-(k : ℝ)) := by
  intro s u χ ψ x z U
  have hStage (n : ℕ) : 2 ≤ u n := (by norm_num : (2 : ℝ) ≤ 3).trans (w.stage (i n)).1
  have hStagePrice : subpower atTop L u 0 := by
    obtain ⟨D, hD, hBounds⟩ := hp 0
    intro ε hε
    filter_upwards [hBounds, hi, hD ε hε] with n hBoundsn hin hDn
    rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (hStage n))]
    exact (hBoundsn.shell (i n) hin).1.trans ((le_abs_self _).trans hDn)
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (χ n) ∧ ContDiff ℝ ∞ (ψ n) :=
    newtonColourFactor_smooth hδ ha (hStage n)
  have hχ : ∀ᶠ n in atTop, ContDiff ℝ ∞ (χ n) ∧ ∀ q, |χ n q| ≤ 1 :=
    Eventually.of_forall fun n => ⟨(hSmooth n).1, newtonColourLogFactor_abs_le_one δ a (u n)⟩
  have hψ : ∀ᶠ n in atTop, ContDiff ℝ ∞ (ψ n) ∧ ∀ q, |ψ n q| ≤ 1 :=
    Eventually.of_forall fun n => ⟨(hSmooth n).2, newtonColourAffineFactor_abs_le_one δ (u n)⟩
  obtain ⟨D, _, hDer⟩ := newtonColourFactor_jet_bound hδ ha (k + 1 + 1)
  have hM := broad_subpower_price hL hStagePrice D (k + 1 + 1)
  have hk' : 2 ≤ k + 1 := hk.trans (Nat.le_succ k)
  obtain ⟨P, hP, eP⟩ := broad_joint_factor hL hp hy hR hχ (k + 1) hk' hM
    (Eventually.of_forall fun n j hj q => (hDer (u n) (hStage n) j hj q).1)
  obtain ⟨Q, hQ, eQ⟩ := broad_joint_factor hL hp hy hS hψ (k + 1) hk' hM
    (Eventually.of_forall fun n j hj q => (hDer (u n) (hStage n) j hj q).2)
  refine ⟨fun n => P n * Q n, ?_, ?_⟩
  · simpa only [newtonProfileConstantCoefficient, smul_mul_smul_comm, one_mul,
      Complex.ofReal_mul, broadProfileFirst, broadProfileSecond] using hP.mul hQ hL
  · let F n := ((newtonColourCharge c (d n) (1 / s n)).spectral completedSectors).bounded
      (fun q => (χ n q : ℂ))
    let G n := ((newtonColourCharge c (d n) ((u n) ^ 32 / s n)).spectral completedSectors).bounded
      (fun q => (ψ n q : ℂ))
    have hContract (n : ℕ) (v w : completedHilbert.E) : ‖F n v - F n w‖ ≤ ‖v - w‖ := by
      have hNorm (q : ℝ) : ‖(χ n q : ℂ)‖ ≤ 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          newtonColourLogFactor_abs_le_one δ a (u n) q
      have hBorel : IsBoundedBorel (fun q => (χ n q : ℂ)) :=
        ⟨(hSmooth n).1.continuous.measurable.complex_ofReal, 1, hNorm⟩
      rw [← map_sub]
      simpa only [one_mul] using (F n).le_of_opNorm_le
        (boundedNorm _ hBorel zero_le_one hNorm) (v - w)
    intro v hv
    have hQv := hQ.controlled hL v hv
    filter_upwards [eQ v hv, eP (fun n => Q n (v n)) hQv, hL.eventually_ge_atTop (2 : ℝ)]
      with n eQn ePn hLn
    change ‖F n (G n (U n (v n).1)) - U n (P n (Q n (v n))).1‖ ≤ _
    have hLn₀ : 0 < L n := (by norm_num : (0 : ℝ) < 2).trans_le hLn
    calc
      _ ≤ ‖F n (G n (U n (v n).1)) - F n (U n (Q n (v n)).1)‖ +
          ‖F n (U n (Q n (v n)).1) - U n (P n (Q n (v n))).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L n ^ (-((k + 1 : ℕ) : ℝ)) + L n ^ (-((k + 1 : ℕ) : ℝ)) :=
        add_le_add ((hContract _ _ _).trans eQn) ePn
      _ ≤ L n ^ (-(k : ℝ)) := by
        have hExponent : -((k + 1 : ℕ) : ℝ) = -(k : ℝ) - 1 := by push_cast; ring
        rw [hExponent, Real.rpow_sub hLn₀, Real.rpow_one, ← two_mul]
        calc
          2 * (L n ^ (-(k : ℝ)) / L n) = L n ^ (-(k : ℝ)) * (2 / L n) := by ring
          _ ≤ L n ^ (-(k : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hLn₀).2 hLn) (Real.rpow_nonneg hLn₀.le _)
          _ = _ := mul_one _

end QG.Scalar.Dynamics.Radiation
