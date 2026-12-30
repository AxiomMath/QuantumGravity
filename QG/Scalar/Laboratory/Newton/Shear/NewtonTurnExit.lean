import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered

/-! The terminal energy test for the inverse Newton turning word. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral Fields
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The low joint-energy output of the inverse global product can be tested
against the forward local comparison after normalization. -/
theorem newton_turn_exit {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (raw : ∀ i, ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage (K i) (H i) near d)
    {b : ℝ} (hb : 0 < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {p A : ℝ} {x y : Amp}, 17 ≤ p → 0 < A →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (f : Amp) := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
      NewtonColourPair c s visible stage K H near true b L p A (L^(1/4 : ℝ)) x y →
      ∀ Z : Unitary completedHilbert completedHilbert,
        (∀ v, E.P (Iic (L^(1/8 : ℝ))) v = v → ‖v‖ ≤ 1 →
          E.graphBound 16 v (L^(1/4 : ℝ)) → ‖Z (U y v) - U y v‖ ≤ L^(-15/16 : ℝ)) →
        ∀ w, E.graphBound p w A → ‖w‖ ≤ 2 →
          let u := (U y).symm (Z.symm (V.symm (U x w)))
          ‖u - E.P (Iic (L^(1/2 : ℝ))) u‖ ≤ η := by
  have hJoint := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hDecay : Tendsto (fun L : ℝ => L^(-15/16 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (show 0 < (15/16 : ℝ) by norm_num)
  filter_upwards [newton_colour_ordered installed pos hC hB raw hb, eventually_ge_atTop (1 : ℝ),
    hDecay.eventually_le_const zero_lt_one, hDecay.eventually_le_const (show 0 < η/6 by positivity)]
    with L move hL hSmall hCost
  intro p A x y hp hA E U pair Z localStep w hw hwNorm u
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
  have hCompare : ‖u - a‖ ≤ η := by
    rw [← (U y).norm_map (u-a), map_sub,
      show U y u = Z.symm (V.symm (U x w)) from (U y).apply_symm_apply _,
      ← Z.norm_map (Z.symm (V.symm (U x w)) - U y a), map_sub, Z.apply_symm_apply]
    calc
      _ ≤ ‖V.symm (U x w) - U y a‖ + ‖U y a - Z (U y a)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η := by rw [norm_sub_rev (U y a)]; linarith only [globalStep, hLocal, hCost]
  let R := L^(1/2 : ℝ)
  have hSub : Iic (L^(1/8 : ℝ)) ⊆ Iic R :=
    Iic_subset_Iic.mpr (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have haWide : E.P (Iic R) a = a := by
    simpa only [haP] using outer_projection_of_subset E measurableSet_Iic measurableSet_Iic hSub a
  have hTail (z : completedHilbert.E) : z - E.P (Iic R) z = E.P (Ioi R) z := by
    rw [← compl_Iic, sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl E measurableSet_Iic z).symm
  have hZero : E.P (Ioi R) a = 0 := by rw [← hTail, haWide, sub_self]
  change ‖u - E.P (Iic R) u‖ ≤ η
  rw [hTail, ← show E.P (Ioi R) (u-a) = E.P (Ioi R) u by rw [map_sub, hZero, sub_zero]]
  exact ((fromSpectral E).toEvents.contract measurableSet_Ioi _).trans hCompare

end QG.Scalar.Laboratory
