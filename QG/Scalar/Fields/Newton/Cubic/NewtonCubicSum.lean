import QG.Scalar.Fields.Newton.Cubic.NewtonCubicBudget
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPiece

/-! Sum all terms on the physical projection. The constant for the
imaginary part is independent of the meeting, incident cutoff and
number of active shells. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {N j₀ : ℕ} {c : Constants} {W : Windows} {w : SplittingWindows N c}

/-- Geometric payment of the two parts of the paired-power estimate.
The unit term comes from retaining the low part of the remainder. -/
private theorem cubic_form_sum (hw : Scheduled W j₀ w) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ M ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ z (s : Finset ℕ),
      (∀ i ∈ s, newtonProfileRegion w z L i) →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
      normAmp (weightAmp (labelWeight 0) f) ≤ D →
        (∑ i ∈ s, B*(newtonCubicCost w i L f + (L/idealColourCutRadius w i)*(w.J i)^4))+1 ≤
          c.hbar*M := by
  obtain ⟨K,hK,localPrice⟩ := newton_cubic_local_cost w
  have hℏ := c.quantum
  refine ⟨(B*(K*D+1)+1)/c.hbar,by positivity,?_⟩
  filter_upwards [newton_cubic_gain hw zero_lt_one,eventually_ge_atTop (1:ℝ)]
    with L gain hL z s hs f hf hW hN
  have cost := (localPrice hL hf hW z s hs).trans (mul_le_mul_of_nonneg_left hN hK)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_div_cancel₀ _ hℏ.ne']
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add cost (gain z s hs)) hB) le_rfl

/-- Collect the scalar, the single signed generator and the bounded
second column of the same physical row. -/
theorem newton_cubic_sum (hw : Scheduled W j₀ w) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 < D)
    {m : ℕ} (hm : 160 ≤ m) :
    ∃ M ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ z (s : Finset ℕ),
    (∀ i ∈ s, newtonProfileRegion w z L i) →
    ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
      normAmp (weightAmp (labelWeight 0) f) ≤ D →
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let U := (S.displacement (L • f)).trans (S.scaling L)
      let p := ((m+m:ℕ):ℝ)
      let Z := L^(1/32:ℝ)
      ∀ (d : ℝ) (x : completedHilbert.E) (T : ℕ → completedHilbert.E) (g : ℕ → Amp),
      let X : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      ∀ {v y}, Graph (J.power p) v y → ‖y‖ ≤ L^(1/4:ℝ) →
      ‖X (x - ∑ i ∈ s, T i)‖ ≤ L^(-17/16:ℝ) →
      (∀ i ∈ s, ∃ (a : ℝ) (u : completedHilbert.E) (q e : movingEnergyCore J),
        |a| ≤ L^2*Z ∧ ‖movingCorePower J m q‖ ≤ 6*Z^3*‖y‖ ∧
        ‖movingCorePower J m e‖ ≤ (100*Z^3/L)*‖y‖ ∧
        (∀ y', Graph (J.power (p+p)) v y' → |(⟪y',q.val⟫_ℂ).im| ≤ B*(newtonCubicCost w i L f +
          (L/idealColourCutRadius w i)*(w.J i)^4)*‖y‖^2) ∧
        (Amplitude (g i) ∧ ∃ (Y : Spectrum completedHilbert) (z' : completedHilbert.E),
          Stone Y (fun r => S.displacement (r • g i)) ∧
          Graph Y.operator v z' ∧ u = -c.hbar • z') ∧
        ‖X (T i - U (a • v + u + q.val + e.val))‖ ≤ 5*(L^3)⁻¹) →
      ∀ G : Spectrum completedHilbert, Stone G (fun r => S.displacement (r • (∑ i ∈ s, g i))) →
      ∀ u, Graph G.operator v u →
      ∃ (a : ℝ) (q : completedHilbert.E),
        |a| ≤ L^3 ∧ J.graphBound 16 q L ∧
        (∀ y', Graph (J.power (p+p)) v y' → |(⟪y',q⟫_ℂ).im| ≤ c.hbar*M*‖y‖^2) ∧
        ‖X (x - U (a • v + (q - c.hbar • u)))‖ ≤ L^(-31/32:ℝ)/8 := by
  obtain ⟨M,hM,paid⟩ := cubic_form_sum hw hB hD
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  refine ⟨M,hM,?_⟩
  filter_upwards [paid,newton_cubic_budget hJ (show 16 ≤ m by omega),
    newton_cubic_left_sum (N := N) c,newton_profile_cardinality (by norm_num : (0:ℝ) < 1/64)]
    with L cost budget left card z s hs f hf hW hNorm S J U p Z d x T g X v y hy hY ht pieces
      G hG u hu
  choose! a l q e ha hq he hform line err using pieces
  let b (i : ℕ) := B*(newtonCubicCost w i L f + (L/idealColourCutRadius w i)*(w.J i)^4)
  have hc := card w.d s (fun i hi => (hs i hi).2.2)
  obtain ⟨scalar,r,hr,form,rest⟩ := budget s hc hy hY a q e b
    (fun i hi => ⟨ha i hi,hq i hi,he i hi,hform i hi⟩)
  obtain ⟨_,Y,y',hStone,graph,eq⟩ := newton_cubic_first_sum c s g l v line
  have heq : y' = u := smul_right_injective _ Complex.I_ne_zero
    (((hStone.2 _ _).mpr graph).unique ((hG.2 _ _).mpr hu))
  rw [heq] at eq
  have hcost := cost z s hs hf hW hNorm
  refine ⟨_,r,scalar,hr,fun o ho => (form o ho).trans (mul_le_mul_of_nonneg_right
    hcost (sq_nonneg _)),?_⟩
  let β := ∑ i ∈ s, a i
  let Q := ∑ i ∈ s, (q i).val
  let R := ∑ i ∈ s, (e i).val
  let t := β • v + -c.hbar • u + Q + R
  let w' := β • v + (r - c.hbar • u)
  have h₁ : ‖X (x - U t)‖ ≤ 2*L⁻¹ := by
    have h := left w z s hs d x T (fun i => U (a i • v + l i + (q i).val + (e i).val)) ht err
    rw [← map_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.sum_smul,eq] at h
    exact h
  have h₂ : ‖X (U t - U w')‖ ≤ ‖Q+R-r‖ := by
    refine ((fromSpectral (base c).F.energy).contract measurableSet_Icc _).trans_eq ?_
    rw [← map_sub]
    refine (U.norm_map _).trans (congrArg norm ?_)
    unfold t w'
    rw [neg_smul]
    abel
  change ‖X (x - U w')‖ ≤ _
  rw [← sub_add_sub_cancel x (U t) (U w'),map_add]
  exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans rest)

end QG.Scalar.Fields
