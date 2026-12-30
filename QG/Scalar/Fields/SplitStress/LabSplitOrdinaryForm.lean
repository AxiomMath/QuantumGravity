import QG.Scalar.Fields.SplitStress.LabSplitNormalMixed
import QG.Scalar.Fields.SplitStress.LabSplitNormalPair

/-! The ordinary part of the vacuum-subtracted product at a fixed frame.
The two mixed terms have the opposite sign from the two pure terms, by
the ordinary symbol −i (⟨u,f⟩ − ⟨f,v⟩). All four legs are scalar. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {H : Hilbert}

/-- The two orders of the mixed coefficient and the two same-sign tensors.
The frame axes have zero amplitude at every nonscalar spin. -/
def labSplitOrdinaryForm (S : Sectors H) (c : Constants) (R : Smoothing) (h : Mat3)
    (i j : Index) (ρ : ℝ) (r : Space3) (n : ℕ) (v w : H.E) : ℂ :=
  normal S (pairLift (d := 1) (e := 1) rfl sc sc (labSplitMixedPair c R h i j sc sc ρ r n)) v w +
  normal S (pairLift (d := 1) (e := 1) rfl sc sc (labSplitMixedPair c R h j i sc sc ρ r n)) v w -
    (normal S (pairLift (d := 2) (e := 0) rfl sc sc
      (labSplitOrdinaryCreation c R h i j sc sc ρ r n)) v w +
    normal S (pairLift (d := 0) (e := 2) rfl sc sc
      (labSplitOrdinaryAnnihilation c R h i j sc sc ρ r n)) v w)

/-- Applied convergence on the maximal second graph with the exact stage form. -/
def LabSplitOrdinaryLimit (S : Sectors H) (E : Spectrum H) (c : Constants) (R : Smoothing)
    (h : Mat3) (i j : Index) (ρ : ℝ) (r : Space3) (B : ℝ) : Prop :=
  ∃ (Tn : ℕ → Op H) (T : Op H), (∀ w, Tendsto (fun n => Tn n w) atTop (𝓝 (T w))) ∧
    (∀ n, ‖Tn n‖ ≤ B) ∧ ‖T‖ ≤ B ∧
    ∀ n v w, ⟪v, Tn n w⟫_ℂ = labSplitOrdinaryForm S c R h i j ρ r n v (graphInverse E 2 w)

private theorem ordinary_limit (S : Sectors H) {E : Spectrum H} (hE : E.nonnegative)
    (c : Constants) (R : Smoothing) (h : Mat3) (i j : Index) (ρ : ℝ) (r : Space3)
    {M P : ℝ} {L₁ L₂ L₃ L₄ : MomentumPair → ℂ}
    (h₁ : LabSplitMixedNormalConvergence S E sc sc (labSplitMixedPair c R h i j sc sc ρ r) L₁ M)
    (h₂ : LabSplitMixedNormalConvergence S E sc sc (labSplitMixedPair c R h j i sc sc ρ r) L₂ M)
    (h₃ : LabSplitPairNormalConvergence S E (rfl : 2 + 0 = 2) sc sc
      (labSplitOrdinaryCreation c R h i j sc sc ρ r) L₃ P)
    (h₄ : LabSplitPairNormalConvergence S E (rfl : 0 + 2 = 2) sc sc
      (labSplitOrdinaryAnnihilation c R h i j sc sc ρ r) L₄ P) :
    LabSplitOrdinaryLimit S E c R h i j ρ r (M + M + (P + P)) := by
  obtain ⟨An,A,ha,ha₁,ha₂,ha₃,_⟩ := h₁
  obtain ⟨Bn,B,hb,hb₁,hb₂,hb₃,_⟩ := h₂
  obtain ⟨Cn,C,hc,hc₁,hc₂,hc₃,_⟩ := h₃
  obtain ⟨Dn,D,hd,hd₁,hd₂,hd₃,_⟩ := h₄
  let G := graphInverse E 1
  let T (a b c d : Op H) := a + b - (c + d) * G
  have hG : ‖G‖ ≤ 1 := (inversePowerAt hE (Nat.cast_nonneg 1)).2
  have bound {a b c d : Op H} (h₁ : ‖a‖ ≤ M) (h₂ : ‖b‖ ≤ M)
      (h₃ : ‖c‖ ≤ P) (h₄ : ‖d‖ ≤ P) : ‖T a b c d‖ ≤ M + M + (P + P) :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le_of_le h₁ h₂)
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hG).trans
        (norm_add_le_of_le h₃ h₄))))
  refine ⟨fun n => T (An n) (Bn n) (Cn n) (Dn n), T A B C D, ?_,
    fun n => bound (ha₁ n) (hb₁ n) (hc₁ n) (hd₁ n), bound ha₂ hb₂ hc₂ hd₂, ?_⟩
  · intro w
    have hp := ((ContinuousLinearMap.apply ℂ H.E (G w)).continuous.tendsto _).comp (hc.add hd)
    exact ((ha w).add (hb w)).sub hp
  · intro n v w
    simp only [T, sub_apply, add_apply, mul_apply_eq_comp, inner_sub_right, inner_add_right,
      ha₃, hb₃, hc₃, hd₃, labSplitOrdinaryForm]
    rw [show graphInverse E 2 w = G (G w) from graphInverse_add hE 1 1 w]

def labSplitOrdinaryJointPrice (c : Constants) (R : Smoothing) (ρ : ℝ) : ℝ :=
  let M := labSplitMixedPairPrice c R ρ
  let P := 3 * (labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4))
  M + M + (P + P)

def labSplitOrdinaryEnergyPrice (c : Constants) (R : Smoothing) (ρ : ℝ) : ℝ :=
  let M := labSplitMixedPairPrice c R ρ
  let P := (3 / (min 1 (Real.sqrt c.hbar)) ^ 2) * labSplitPureRemovalConstant c R ρ
  M + M + (P + P)

/-- One ordinary form and two estimates, with constants independent of
the point of the strip, the frame, the entry and the stage. -/
theorem labSplitOrdinary_limit (S : Sectors H) (c : Constants) (R : Smoothing) (h : Mat3)
    (i j : Index) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3/16) :
    LabSplitOrdinaryLimit S (S.jointEnergy c.hbar 1) c R h i j ρ r
        (labSplitOrdinaryJointPrice c R ρ) ∧
      LabSplitOrdinaryLimit S (S.fock c.hbar).energy c R h i j ρ r
        (labSplitOrdinaryEnergyPrice c R ρ) := by
  obtain ⟨a,b⟩ := labSplitNormalMixed_tendsto S c R h i j sc sc hρ r hh hclose
  obtain ⟨a',b'⟩ := labSplitNormalMixed_tendsto S c R h j i sc sc hρ r hh hclose
  obtain ⟨p,q⟩ := labSplitNormalPair_creation_tendsto S c R h i j sc sc hρ r hh hclose
  obtain ⟨p',q'⟩ := labSplitNormalPair_annihilation_tendsto S c R h i j sc sc hρ r hh hclose
  exact ⟨ordinary_limit S (S.jointScale c.quantum zero_le_one).nonnegative c R h i j ρ r a a' p p',
    ordinary_limit S (S.energyScale c.quantum).nonnegative c R h i j ρ r b b' q q'⟩

/-- At large widths the ordinary terms cost one inverse spatial volume. -/
theorem labSplitOrdinaryJointPrice_le (c : Constants) (R : Smoothing) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    labSplitOrdinaryJointPrice c R ρ ≤ labSplitOrdinaryJointPrice c R 1 * ρ^(-3:ℤ) := by
  have hρ₀ := zero_lt_one.trans_le hρ
  have hm : max 1 ρ⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hρ)
  have hC : 0 ≤ labSplitTimePureConstant c R := labSplitTimePureConstant_nonneg c R
  have hp : labSplitTimePureConstant c R / ρ^4 ≤ labSplitTimePureConstant c R / ρ^3 :=
    div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ hρ (by decide : 3 ≤ 4))
  simp only [labSplitOrdinaryJointPrice, labSplitMixedPairPrice, hm, inv_one, max_self, mul_one,
    one_pow, div_one, zpow_neg, zpow_ofNat]
  calc
    _ ≤ _ := add_le_add (le_refl _)
      (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
        (sq_nonneg labSplitFourierNormalization)) (by norm_num : (0:ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
          (sq_nonneg labSplitFourierNormalization)) (by norm_num : (0:ℝ) ≤ 3)))
    _ = _ := by ring

end QG.Scalar.Fields
