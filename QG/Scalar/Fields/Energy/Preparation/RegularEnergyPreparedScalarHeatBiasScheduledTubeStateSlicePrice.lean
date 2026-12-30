import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeStateRead
import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintTraceFlow
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The fixed-radius state jets inherit the compact selected Dirichlet price. -/

noncomputable section

open Metric Filter Function Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry Dirichlet

open private AuxDirichlet State
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeStateRead

set_option maxHeartbeats 280000

private theorem stateFromRead_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n regularHeatScheduledTubeStateFromRead {z | 0 < 1 + z.1} := by
  let U : Set State := {z | 0 < 1 + z.1}
  let ψ (z : State) := Real.sqrt (Real.sqrt (1 + z.1))
  have hBase : ContDiffOn ℝ n (fun z : State => 1 + z.1) U := contDiffOn_const.add contDiffOn_fst
  have hψ : ContDiffOn ℝ n ψ U :=
    (hBase.sqrt (fun z hz => (show 0 < 1 + z.1 from hz).ne')).sqrt
      (fun z hz => (Real.sqrt_pos.2 (show 0 < 1 + z.1 from hz)).ne')
  have hh (p : State) (hp : p ∈ U) : 4 * ψ p ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _
      (Real.sqrt_pos.2 (Real.sqrt_pos.2 (show 0 < 1 + p.1 from hp))).ne')
  exact hψ.prodMk ((contDiffOn_snd.fst.div (contDiffOn_const.mul (hψ.pow 3)) hh).prodMk
    ((hψ.pow 4).mul contDiffOn_snd.snd))

set_option backward.isDefEq.respectTransparency false in
/-- A common Dirichlet profile controls each exact fixed-radius
coefficient jet of the constraint state. The constant is independent
of the aperture, the parameter dimension, the radius and the dilation
in its physical range. -/
theorem regularHeatScheduledTube_state_slice_price (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {I : Set X}, IsOpen I → ∀ {L r : ℝ}, (1 / 4 : ℝ) ≤ L → 0 < r →
      ∀ {q : X → Amp} {a : X → Aux} {ψ : X → ℝ → ℝ} {W : X → AuxDirichlet},
      ContDiffOn ℝ n W I →
      (∀ p ∈ I, regularSolve (q p) (a p) (ψ p) ∧ ScalarOnly (toEnergy units (q p)) ∧ radialScalar (q p)) →
      (∀ p ∈ I, ∀ i x, auxiliarySlot (a p) i x = dirichletValue 4 (W p i) (L⁻¹ • x)) →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ m ≤ n, ∀ p ∈ I, ‖iteratedFDeriv ℝ m W p‖ ≤ A * B ^ m) →
      ContDiffOn ℝ n (fun p => radialConstraintState q a ψ (p, r)) I ∧
      ∀ m ≤ n, ∀ p ∈ I, ‖iteratedFDeriv ℝ m (fun x => radialConstraintState q a ψ (x, r)) p‖ ≤ C * B ^ m := by
  classical
  obtain ⟨R, hR, hRead⟩ := regularHeatScheduledTubeDirichletRead_uniform
  let U : Set State := {z | 0 < 1 + z.1}
  let K : Set State := closedBall 0 (R * A) ∩ {z | 1 ≤ 1 + z.1}
  have hU : IsOpen U := isOpen_Ioi.preimage (continuous_const.add continuous_fst)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Ici.preimage (continuous_const.add continuous_fst))
  have hKU : K ⊆ U := fun z hz => show 0 < 1 + z.1 from zero_lt_one.trans_le hz.2
  have hF := stateFromRead_contDiffOn n
  have hContinuity (m : Fin (n + 1)) :
      ContinuousOn (fun z => ‖iteratedFDeriv ℝ m.val regularHeatScheduledTubeStateFromRead z‖) K := by
    have h := (hF.continuousOn_iteratedFDerivWithin (m := m.val)
      (by exact_mod_cast Nat.le_of_lt_succ m.isLt) hU.uniqueDiffOn).norm
    exact (h.mono hKU).congr fun z hz =>
      congrArg norm (iteratedFDerivWithin_of_isOpen m.val hU (hKU hz)).symm
  choose D hD using fun m => hK.exists_bound_of_continuousOn (hContinuity m)
  let D₀ := ∑ m, max 0 (D m)
  let R₀ := max 1 (R * A)
  let C := (n ! : ℝ) * D₀ * R₀ ^ n
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  have hR₀' : 0 ≤ R₀ := (mul_nonneg hR hA).trans (le_max_right _ _)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro X _ _ I hI L r hL hr q a ψ W hW hSolve hRep B hB hJet
  let T : AuxDirichlet →L[ℝ] State := regularHeatScheduledTubeDirichletRead L r
  let E : X → State := T ∘ W
  have hE : ContDiffOn ℝ n E I := T.contDiff.comp_contDiffOn hW
  have hJet' (m : ℕ) (hm : m ≤ n) (p : X) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ m E p‖ ≤ R * A * B ^ m := by
    have hmN : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
    have hWAt : ContDiffAt ℝ n W p := hW.contDiffAt (hI.mem_nhds hp)
    have hT := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) T
      (f := W) (x := p) (n := m) hWAt hmN
    calc
      ‖iteratedFDeriv ℝ m E p‖ ≤ ‖T‖ * ‖iteratedFDeriv ℝ m W p‖ := hT
      _ ≤ R * (A * B ^ m) :=
        mul_le_mul (hRead hL r) (hJet m hm p hp) (norm_nonneg (iteratedFDeriv ℝ m W p)) hR
      _ = R * A * B ^ m := (mul_assoc _ _ _).symm
  have hState (p : X) (hp : p ∈ I) := regularHeatScheduledTube_state_from_dirichlet
    (hSolve p hp).1 (hSolve p hp).2.1 (hSolve p hp).2.2 hr (W p) (hRep p hp)
  have hMap (p : X) (hp : p ∈ I) : E p ∈ K := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, (hState p hp).1⟩
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hJet' 0 (Nat.zero_le _) p hp
  have hMapU : MapsTo E I U := fun p hp => hKU (hMap p hp)
  have hAgree (p : X) (hp : p ∈ I) :
      (regularHeatScheduledTubeStateFromRead ∘ E) p = radialConstraintState q a ψ (p, r) :=
    (hState p hp).2
  refine ⟨(hF.comp hE hMapU).congr (fun p hp => (hAgree p hp).symm), ?_⟩
  intro m hm p hp
  have hEv : (regularHeatScheduledTubeStateFromRead ∘ E) =ᶠ[𝓝 p]
      fun q' => radialConstraintState q a ψ (q', r) := by
    filter_upwards [hI.mem_nhds hp] with q' hq
    exact hAgree q' hq
  have hOuter (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDerivWithin ℝ i regularHeatScheduledTubeStateFromRead U (E p)‖ ≤ D₀ := by
    rw [iteratedFDerivWithin_of_isOpen i hU (hMapU hp)]
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le (hi.trans hm)⟩
    exact ((le_abs_self _).trans (hD j _ (hMap p hp))).trans
      ((le_max_right _ _).trans (Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ j)))
  have hInner (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) :
      ‖iteratedFDerivWithin ℝ i E I p‖ ≤ (R₀ * B) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hI hp, mul_pow]
    exact (hJet' i (hi'.trans hm) p hp).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ hR₀ (by omega))) (pow_nonneg hB _))
  have hChain := norm_iteratedFDerivWithin_comp_le hF hE (n := m) (by exact_mod_cast hm)
    hU.uniqueDiffOn hI.uniqueDiffOn hMapU hp hOuter hInner
  rw [iteratedFDerivWithin_of_isOpen m hI hp, (hEv.iteratedFDeriv ℝ m).eq_of_nhds, mul_pow, ← mul_assoc] at hChain
  have hFac : (m ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hm
  exact hChain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right hFac hD₀) (pow_le_pow_right₀ hR₀ hm)
      (pow_nonneg hR₀' _) (by positivity)) (pow_nonneg hB _))

end QG.Scalar.Fields
