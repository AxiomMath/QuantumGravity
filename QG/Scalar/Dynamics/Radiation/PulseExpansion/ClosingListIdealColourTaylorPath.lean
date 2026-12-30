import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorAlgebra
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourFinite
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticTransferGraph

/-! The polynomial centre, its weighted derivative, and the exact scalar action. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private idealColourTaylorLabels idealColourTaylorLp idealColourTaylorOne
  idealColourTaylorTwoPolar idealColourTaylorTwoPolar_diag idealColourTaylor_bilinear_sum
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {H : Hilbert}

private def idealColourTaylorCentre (f : ℕ → idealColourTaylorLabels) (m : ℕ) (s : ℝ) :
    idealColourTaylorLabels := ∑ j ∈ Finset.range (m+1), s^j • f j

private def idealColourTaylorDerivative (f : ℕ → idealColourTaylorLabels) (m : ℕ) (s : ℝ) :
    idealColourTaylorLabels := ∑ j ∈ Finset.range m, (((j : ℝ)+1)*s^j) • f (j+1)

private theorem idealColourTaylor_map_centre
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (L : idealColourTaylorLabels →ₗ[ℝ] E)
    (f : ℕ → idealColourTaylorLabels) (m : ℕ) (s : ℝ) :
    L (idealColourTaylorCentre f m s) = ∑ j ∈ Finset.range (m+1), s^j • L (f j) := by
  simp only [idealColourTaylorCentre, map_sum, map_smul]

private theorem idealColourTaylor_map_derivative
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (L : idealColourTaylorLabels →ₗ[ℝ] E)
    (f : ℕ → idealColourTaylorLabels) (m : ℕ) (s : ℝ) :
    L (idealColourTaylorDerivative f m s) =
      ∑ j ∈ Finset.range m, (((j : ℝ)+1)*s^j) • L (f (j+1)) := by
  simp only [idealColourTaylorDerivative, map_sum, map_smul]

private theorem idealColourTaylor_hasDerivAt (f : ℕ → idealColourTaylorLabels) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun r => idealColourTaylorLp (idealColourTaylorCentre f m r))
      (idealColourTaylorLp (idealColourTaylorDerivative f m s)) s := by
  simp only [idealColourTaylor_map_centre, idealColourTaylor_map_derivative]
  have h := HasDerivAt.fun_sum (u := Finset.range (m+1))
    (fun j _ => (hasDerivAt_pow j s).smul_const (idealColourTaylorLp (f j)))
  convert h using 1
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.cast_succ, Nat.add_sub_cancel]

private def idealColourTaylorWeight (w : Space3 → ℝ) : Amp →ₗ[ℝ] Amp where
  toFun := weightAmp w
  map_add' u v := by
    funext k
    exact smul_add (w k : ℂ) (u k) (v k)
  map_smul' a u := by
    funext k
    change (w k : ℂ) • ((a : ℂ) • u k) = (a : ℂ) • ((w k : ℂ) • u k)
    exact smul_comm _ _ _

private theorem idealColourTaylor_weighted (c : Constants)
    (f : ℕ → idealColourTaylorLabels) (m : ℕ) {r R : ℝ} (hr : 0 < r)
    (hSupp : ∀ j ≤ m, ∀ k, (f j : Amp) k ≠ 0 → ‖k‖ ∈ Icc r R) :
    ∃ fW : ℕ → idealColourTaylorLabels,
      (∀ s, weightAmp (labelWeight 1) (idealColourTaylorCentre f m s : Amp) =
        (idealColourTaylorCentre fW m s : Amp)) ∧
      ∀ s, weightAmp (labelWeight 1) (idealColourTaylorDerivative f m s : Amp) =
        (idealColourTaylorDerivative fW m s : Amp) := by
  let W := idealColourTaylorWeight (labelWeight 1)
  let fW (j : ℕ) : idealColourTaylorLabels := if hj : j ≤ m then
    ⟨W (f j : Amp), (idealColour_radial_interval_weights c (f j).property hr (hSupp j hj)).1⟩ else 0
  have hW (j : ℕ) (hj : j ≤ m) : (fW j : Amp) = W (f j : Amp) := by simp [fW, hj]
  refine ⟨fW, ?_, ?_⟩
  · intro s
    change (W.comp idealColourTaylorLabels.subtype) (idealColourTaylorCentre f m s) =
      idealColourTaylorLabels.subtype (idealColourTaylorCentre fW m s)
    rw [idealColourTaylor_map_centre, idealColourTaylor_map_centre]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (s^j • ·) (hW j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).symm
  · intro s
    change (W.comp idealColourTaylorLabels.subtype) (idealColourTaylorDerivative f m s) =
      idealColourTaylorLabels.subtype (idealColourTaylorDerivative fW m s)
    rw [idealColourTaylor_map_derivative, idealColourTaylor_map_derivative]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg ((((j : ℝ)+1)*s^j) • ·) (hW (j+1) (Finset.mem_range.mp hj)).symm

private theorem idealColourTaylor_make_path (S : Sectors H) (c : Constants) (A : Op H)
    (f : ℕ → idealColourTaylorLabels) (m : ℕ) (t : ℝ) {r R : ℝ} (hr : 0 < r)
    (hSupp : ∀ j ≤ m, ∀ k, (f j : Amp) k ≠ 0 → ‖k‖ ∈ Icc r R) :
    ∃ X : IdealColourFinitePath (-1/c.hbar) t,
      (∀ s, X.centre s = (idealColourTaylorCentre f m s : Amp)) ∧
      (∀ s, X.velocity s = (idealColourTaylorDerivative f m s : Amp)) ∧
      X.action 0 = 0 ∧
      ∀ s, X.scalar s = (idealColourSymbol S A (X.centre s) (X.centre s)).re := by
  obtain ⟨fW, hW, hW'⟩ := idealColourTaylor_weighted c f m hr hSupp
  let F := idealColourTaylorCentre f m
  let G := idealColourTaylorDerivative f m
  let σ (s : ℝ) := (idealColourSymbol S A (F s : Amp) (F s : Amp)).re
  have hContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : idealColourTaylorLabels →ₗ[ℝ] E) : Continuous (fun s => L (F s)) := by
    simp only [F, idealColourTaylor_map_centre]
    exact continuous_finsetSum _ (fun j _ => (continuous_id.pow j).smul continuous_const)
  have hOne : Continuous (fun s => datedGapPower S 1 (F s : Amp)) := hContinuous (idealColourTaylorOne S)
  have hTwo : Continuous (fun s => datedGapPower S 2 (F s : Amp)) := by
    have hDiag (s : ℝ) : datedGapPower S 2 (F s : Amp) =
        (1/2 : ℂ) • idealColourTaylorTwoPolar S (F s) (F s) := by
      rw [idealColourTaylorTwoPolar_diag, smul_smul, show (1/2 : ℂ)*2 = 1 by norm_num, one_smul]
    simp_rw [hDiag]
    apply Continuous.const_smul _ (1/2 : ℂ)
    simp only [F, idealColourTaylorCentre, idealColourTaylor_bilinear_sum]
    exact continuous_finsetSum _ (fun p _ => (continuous_id.pow (p.1+p.2)).smul continuous_const)
  have hσ : Continuous σ := by
    unfold σ idealColourSymbol
    exact Complex.continuous_re.comp ((hTwo.inner (A.continuous.comp hOne)).add
      (hOne.inner (A.continuous.comp hTwo)))
  have hVel : Continuous (fun s => idealColourTaylorLp (G s)) := by
    simp only [G, idealColourTaylor_map_derivative]
    exact continuous_finsetSum _ (fun j _ => (continuous_const.mul (continuous_id.pow j)).smul continuous_const)
  have hPair : Continuous (fun s => (pairAmp (F s : Amp) (G s : Amp)).im) := by
    have h (s : ℝ) : pairAmp (F s : Amp) (G s : Amp) =
        ⟪idealColourTaylorLp (F s), idealColourTaylorLp (G s)⟫_ℂ :=
      (ampLp_inner (F s).property (G s).property).symm
    simp_rw [h]
    exact Complex.continuous_im.comp ((hContinuous idealColourTaylorLp).inner hVel)
  let a (s : ℝ) := (-1/c.hbar) * σ s - (pairAmp (F s : Amp) (G s : Amp)).im
  have hAction : Continuous a := (continuous_const.mul hσ).sub hPair
  let X : IdealColourFinitePath (-1/c.hbar) t := {
    centre := fun s => (F s : Amp)
    velocity := fun s => (G s : Amp)
    action := fun s => ∫ u in (0 : ℝ)..s, a u
    scalar := σ
    amplitude := fun s => (F s).property
    weighted := fun s => (hW s).symm ▸ (idealColourTaylorCentre fW m s).property
    velocity_amplitude := fun s _ => ⟨(G s).property,
      (hW' s).symm ▸ (idealColourTaylorDerivative fW m s).property⟩
    centre_derivative := fun s _ => idealColourTaylor_hasDerivAt f m s
    weighted_derivative := fun s _ => by
      simp only [F, G, hW, hW']
      exact idealColourTaylor_hasDerivAt fW m s
    action_derivative := fun s _ => intervalIntegral.integral_hasDerivAt_right
      (hAction.intervalIntegrable 0 s) hAction.stronglyMeasurable.stronglyMeasurableAtFilter
      hAction.continuousAt }
  exact ⟨X, fun _ => rfl, fun _ => rfl, intervalIntegral.integral_same, fun _ => rfl⟩

end QG.Scalar.Dynamics.Radiation
