import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel
import QG.Scalar.Fields.Reconstruction.ProbeRemovalWeight
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Laboratory.Communication.Controllers.JointInsertion

/-! From maximal graph insertion on controlled columns to the physical cut Weyl. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition QG.Spectral Removal
open QG.Scalar.Measurements.Laboratory (jointLabelWeight ordinary_linear_joint_graph)
open private orbit_graph from QG.Boson.Propagation
open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {f : Amp} {L : ℕ → ℝ}

/-- The unit occupation term in the joint energy permits polynomial label
weights throughout, including at zero momentum. -/
private theorem probe_joint_label (hf : Probe c f) (m : ℕ) :
    Amplitude (weightAmp (jointLabelWeight m) f) := by
  apply (weightAmp_budget hf.1 (by unfold jointLabelWeight; fun_prop)
    (probeRemoval_of_probe m hf) zero_le_one ?_).1
  intro k
  rw [one_mul, abs_of_nonneg (by unfold jointLabelWeight; positivity),
    abs_of_nonneg (by unfold probeRemovalWeight removalWeight; positivity)]
  exact le_mul_of_one_le_right (by unfold jointLabelWeight; positivity)
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))

/-- Joint control propagates uniformly on the unit interval of the ordinary
probe line, so the strength can vary arbitrarily with the scale. -/
theorem JointColumn.probe_displacement (S : Sectors x.H) (hf : Probe c f)
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1) :
    JointColumn (S.jointEnergy c.hbar 1) L (fun n => S.displacement (s n • f) (v n)) := by
  intro m p hp
  obtain ⟨D, hD, hV⟩ := hv m p hp
  let E := S.jointEnergy c.hbar 1
  have hE := S.joint_nonnegative c.quantum zero_le_one
  by_cases hm : m = 0
  · subst m
    refine ⟨D, hD, ?_⟩
    filter_upwards [hV] with n hn
    obtain ⟨z, hz, hzn⟩ := hn
    have hz' := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hz)
    refine ⟨S.displacement (s n • f) (v n), ?_, ?_⟩
    · simpa only [Nat.cast_zero] using (powerZero E _ _).mpr rfl
    · rwa [LinearIsometryEquiv.norm_map, hz']
  obtain ⟨C, hC, hReal⟩ := ordinary_linear_joint_graph S c.quantum m
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hf.1) (ordinary_continuous S hf.1)
  obtain ⟨T, _, Q, _, _, hQ, hT, _, hComm⟩ := hReal hf.1 (probe_joint_label hf (m+1)) hX
  let K := C * normAmp (weightAmp (jointLabelWeight (m+1)) f)
  have hK : 0 ≤ K := mul_nonneg hC.le (Real.sqrt_nonneg _)
  refine ⟨Real.exp K * D, mul_nonneg (Real.exp_nonneg _) hD, ?_⟩
  filter_upwards [hV] with n hn
  obtain ⟨z, hz, hzn⟩ := hn
  obtain ⟨y, hy, hyn⟩ := propagate_inverse hE hX (ordinary_line S hf.1) m
    (Nat.pos_of_ne_zero hm) T Q hT hComm (s n) z
  rw [← (graphInverse_iff hE m _ _).mp hz] at hy
  refine ⟨y, (graphInverse_iff hE m _ _).mpr hy, hyn.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul _ hzn (norm_nonneg _) (Real.exp_nonneg _)
  apply Real.exp_le_exp.mpr
  have habs : |s n| ≤ 1 := by rw [abs_of_nonneg (hs n).1]; exact (hs n).2
  exact (mul_le_mul_of_nonneg_right hQ (abs_nonneg _)).trans (mul_le_of_le_one_right hK habs)

/-- A graph insertion comparison on every controlled column supplies the
bounded cut displacement comparison on each such column. -/
theorem cutDisplacement_of_insertion (S : Sectors x.H)
    (hPos : ∀ n, 0 < L n) (w : Field x) (hF : x.F = S.fock c.hbar) (hf : Probe c f) :
    let E := S.jointEnergy c.hbar 1
    let I (n : ℕ) := (S.scaling (L n)).trans x.J
    (∀ u : ℕ → x.H.E, JointColumn E L u →
      ∃ a b : ℕ → x.H.E, (∀ᶠ n in atTop,
        Graph (w.freeΦ f).operator (u n) (a n) ∧
        Graph (w.Φ (dilate (L n) f)).operator (I n (u n)) (I n (b n))) ∧
        Tendsto (fun n => ‖b n - a n‖) atTop (𝓝 0)) →
    ∀ v : ℕ → x.H.E, JointColumn E L v →
      JointColumn E L (fun n => S.displacement f (v n)) ∧
        Tendsto (fun n => ‖w.W (dilate (L n) f) (I n (v n)) -
          I n (S.displacement f (v n))‖) atTop (𝓝 0) := by
  classical
  intro E I hInsertion v hv
  have hDisplace {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1) :
      JointColumn E L (fun n => S.displacement (s n • f) (v n)) :=
    JointColumn.probe_displacement S hf hv hs
  constructor
  · simpa only [one_smul] using hDisplace (s := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  let V (s : ℝ) := S.displacement (s • f)
  have hV : Stone (w.freeΦ f) V := by
    have h := w.ordinary f hf.1
    rw [hF] at h
    exact h
  obtain ⟨a₀, b₀, hZero, _⟩ := hInsertion v hv
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ a b : x.H.E, Graph (w.freeΦ f).operator (V s (v n)) a ∧
        Graph (w.Φ (dilate (L n) f)).operator (I n (V s (v n))) (I n b) ∧
        ‖b - a‖ ≤ ε := by
    let good (n : ℕ) (s : ℝ) := ∃ a b : x.H.E, Graph (w.freeΦ f).operator (V s (v n)) a ∧
      Graph (w.Φ (dilate (L n) f)).operator (I n (V s (v n))) (I n b) ∧ ‖b - a‖ ≤ ε
    change ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1, good n s
    by_contra h
    let bad (n : ℕ) := ∃ s ∈ Icc (0 : ℝ) 1, ¬good n s
    let s (n : ℕ) : ℝ := if hn : bad n then Classical.choose hn else 0
    have hs (n : ℕ) : s n ∈ Icc (0 : ℝ) 1 := by
      by_cases hn : bad n
      · simpa only [s, dite_eq_left hn] using (Classical.choose_spec hn).1
      · simpa only [s, dite_eq_right hn] using (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    obtain ⟨a, b, hGraph, hLim⟩ := hInsertion _ (hDisplace hs)
    have hPrice := hLim.eventually (gt_mem_nhds hε)
    have hSelected : ∀ᶠ n in atTop, good n (s n) := by
      filter_upwards [hGraph, hPrice] with n hn hp
      exact ⟨a n, b n, hn.1, hn.2, hp.le⟩
    obtain ⟨n, hn, hn'⟩ := ((not_eventually.mp h).and_eventually hSelected).exists
    have hb : bad n := by
      obtain ⟨t, ht⟩ := not_forall.mp hn
      obtain ⟨htMem, htBad⟩ := not_imp.mp ht
      exact ⟨t, htMem, htBad⟩
    exact (Classical.choose_spec hb).2 (by simpa only [s, dite_eq_left hb] using hn')
  apply tendsto_order.2
  refine ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (norm_nonneg _), ?_⟩
  intro ε hε
  filter_upwards [hZero, hUniform (ε/2) (half_pos hε)] with n hStart hAt
  have hU := w.physical _ (dilate_valid (hPos n) hf.1)
  have hCmp := response_stone_wait_comparison hU hV (I n) hStart.1 1
    (M := ε/2) (by
      intro s hs
      obtain ⟨a, b, ha, hb, hNorm⟩ := hAt s hs
      have hEq := graphUnique ((orbit_graph hV (response_stone_group hV) hStart.1 s).2) ha
      refine ⟨I n b, ?_, ?_⟩
      · simpa only [one_mul] using hb
      · rw [one_mul, hEq, ← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
        exact hNorm)
  rw [abs_one, one_mul, norm_sub_rev] at hCmp
  have hCmp' : ‖w.W (dilate (L n) f) (I n (v n)) - I n (S.displacement f (v n))‖ ≤ ε/2 := by
    simpa only [V, one_smul] using hCmp
  exact hCmp'.trans_lt (half_lt_self hε)

end QG.Scalar.Dynamics.Einstein
