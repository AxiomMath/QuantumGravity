import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered

/-! The graph outputs and norm rates for the two Newton colour turns. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (raw : ∀ i, ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage (K i) (H i) near d)
    {b : ℝ} (hb : 0 < b)

include installed pos hC hB raw hb

/-- At entry the ordered colours give a graph vector with price D.
A local step before the colours adds one unit to the norm error rate. -/
theorem newton_colour_entry_rate :
    ∀ᶠ L : ℝ in atTop, ∀ {p θ D : ℝ} {x y : Amp},
      17 ≤ p → D ≤ L^(1/4 : ℝ) →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (f : Amp) := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
      NewtonColourPair c s visible stage K H near false b L p ((1+L^θ)^p) D x y →
      ∀ (Z : Unitary completedHilbert completedHilbert) (v : completedHilbert.E),
        E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 → ‖Z (U x v) - U x v‖ ≤ L^(-15/16 : ℝ) →
        ∃ w, E.graphBound p w D ∧ ‖V (Z (U x v)) - U y w‖ ≤ 3 * L^(-15/16 : ℝ) := by
  have hE := completedSectors.joint_nonnegative c.quantum zero_le_one
  filter_upwards [newton_colour_ordered installed pos hC hB raw hb, eventually_ge_atTop (1 : ℝ)]
    with L move hL
  intro p θ D x y hp hD E U pair Z v hv hvN localStep
  have hp₀ : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 17).trans hp
  have hθ : 0 ≤ L^θ := Real.rpow_nonneg (zero_le_one.trans hL) _
  have hA : 0 < (1 + L^θ)^p := Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hθ) _
  obtain ⟨z, hz, hzN⟩ := newton_projected_power hE hp₀ hθ v
  rw [hv] at hz
  have hvG : E.graphBound p v ((1 + L^θ)^p) :=
    ⟨z, hz, hzN.trans (mul_le_of_le_one_right hA.le hvN)⟩
  obtain ⟨w, _, hw, globalStep⟩ := move hp hA hD pair hvG
  have hLocal : ‖V (Z (U x v)) - V (U x v)‖ ≤ L^(-15/16 : ℝ) := by
    rw [← map_sub, V.norm_map]
    exact localStep
  refine ⟨w, hw, (norm_sub_le_norm_sub_add_norm_sub _ (V (U x v)) _).trans ?_⟩
  calc
    _ ≤ L^(-15/16 : ℝ) + 2 * L^(-15/16 : ℝ) := add_le_add hLocal globalStep
    _ = _ := by ring

/-- At exit the inverse word gives a graph vector on which the normalized
local comparison applies. Its original graph bound is retained. -/
theorem newton_colour_exit_rate :
    ∀ᶠ L : ℝ in atTop, ∀ {p A : ℝ} {x y : Amp}, 17 ≤ p → 0 < A →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (f : Amp) := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
      NewtonColourPair c s visible stage K H near true b L p A (L^(1/4 : ℝ)) x y →
      ∀ Z : Unitary completedHilbert completedHilbert,
        (∀ v, E.P (Iic (L^(1/8 : ℝ))) v = v → ‖v‖ ≤ 1 →
          E.graphBound 16 v (L^(1/4 : ℝ)) → ‖Z (U y v) - U y v‖ ≤ L^(-15/16 : ℝ)) →
        ∀ w, E.graphBound p w A → ‖w‖ ≤ 2 →
          ∃ a, E.graphBound p a (L^(1/4 : ℝ)) ∧
            ‖U x w - V (Z (U y a))‖ ≤ 6 * L^(-15/16 : ℝ) := by
  have hJoint := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hSmall : ∀ᶠ L : ℝ in atTop, L^(-15/16 : ℝ) ≤ 1 := by
    simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15/16)).eventually_le_const zero_lt_one
  filter_upwards [newton_colour_ordered installed pos hC hB raw hb, hSmall] with L move hSmall
  intro p A x y hp hA E U pair Z localStep w hw hwNorm
  obtain ⟨a, haP, haGraph, globalStep⟩ := move (reverse := true) hp hA le_rfl pair hw
  change E.P (Iic (L^(1/8 : ℝ))) a = a at haP
  change ‖V.symm (U x w) - U y a‖ ≤ 2 * L^(-15/16 : ℝ) at globalStep
  have haNorm : ‖a‖ ≤ 4 := calc
    _ = ‖U y a‖ := ((U y).norm_map a).symm
    _ ≤ ‖U y a - V.symm (U x w)‖ + ‖V.symm (U x w)‖ := by
      simpa only [sub_zero] using
        norm_sub_le_norm_sub_add_norm_sub (U y a) (V.symm (U x w)) (0 : completedHilbert.E)
    _ ≤ _ := by
      rw [norm_sub_rev (U y a), V.symm.norm_map, (U x).norm_map]
      linarith only [globalStep, hSmall, hwNorm]
  let α : ℂ := 1 / 4
  have hα : ‖α‖ = (1/4 : ℝ) := by
    norm_num [α, norm_div]
  let a₀ := α • a
  have ha₀P : E.P (Iic (L^(1/8 : ℝ))) a₀ = a₀ := by
    dsimp only [a₀]
    rw [map_smul, haP]
  have ha₀Norm : ‖a₀‖ ≤ 1 := by
    change ‖α • a‖ ≤ 1
    rw [norm_smul, hα]
    linarith only [haNorm]
  have ha₀Graph : E.graphBound 16 a₀ (L^(1/4 : ℝ)) := by
    obtain ⟨z, hz, hzNorm⟩ := haGraph
    obtain ⟨z₁₆, hz₁₆, hBound⟩ := powerMono hJoint (by linarith : (16 : ℝ) ≤ p) hz
    refine ⟨α • z₁₆, graphMem.mpr ((E.power 16).graph.smul_mem α (graphMem.mp hz₁₆)), ?_⟩
    rw [norm_smul, hα]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hBound.trans hzNorm)
  have hLocal : ‖Z (U y a) - U y a‖ ≤ 4 * L^(-15/16 : ℝ) := by
    have h := localStep a₀ ha₀P ha₀Norm ha₀Graph
    simp only [a₀, map_smul, ← smul_sub, norm_smul, hα] at h
    linarith only [h]
  refine ⟨a, haGraph, ?_⟩
  rw [← V.symm.norm_map (U x w - V (Z (U y a))), map_sub, V.symm_apply_apply]
  calc
    _ ≤ ‖V.symm (U x w) - U y a‖ + ‖U y a - Z (U y a)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [norm_sub_rev (U y a)]; linarith only [globalStep, hLocal]

end QG.Scalar.Fields
