import QG.Scalar.Integration.Calibration.ConjugatedEnergyPowers
import QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation
import QG.Scalar.Fields.Operators.Frequency

/-! Polynomial graph bounds at every integer order for ordinary displacement. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private freeEnergyFrequency_measurable free_energy_center_pair from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

private theorem weightAmp_budget {g : Amp} (hg : Amplitude g) {w W : Space3 → ℝ} {C : ℝ}
    (hm : Measurable w) (hW : Amplitude (weightAmp W g)) (hC : 0 ≤ C)
    (hDom : ∀ k, |w k| ≤ C * |W k|) :
    Amplitude (weightAmp w g) ∧ normAmp (weightAmp w g) ≤ C * normAmp (weightAmp W g) := by
  let F := (C : ℂ) • weightAmp W g
  have hF : Amplitude F := amplitude_smul _ hW
  have hNorm (k : Space3) (i : Component) : ‖weightAmp w g k i‖ ≤ ‖F k i‖ := by
    simp only [weightAmp, F, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hC, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hDom k) (norm_nonneg _)
  have hw : Amplitude (weightAmp w g) := by
    refine ⟨fun i => (hF.1 i).mono ?_ (Eventually.of_forall fun k => hNorm k i), ?_⟩
    · exact hm.complex_ofReal.aestronglyMeasurable.mul (hg.1 i).aestronglyMeasurable
    · filter_upwards [hg.2] with k hk using screen_smul (w k : ℂ) hk
  refine ⟨hw, (normAmp_le_of_component_le hw hF hNorm).trans_eq ?_⟩
  rw [← ampLp_norm hF, ampLp_smul _ hW, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC,
    ampLp_norm hW]

private theorem labelWeight_nonneg (m : ℕ) (k : Space3) : 0 ≤ labelWeight m k := by
  unfold labelWeight
  positivity

private theorem labelWeight_mono {n m : ℕ} (hn : n ≤ m) (k : Space3) :
    labelWeight n k ≤ labelWeight m k := by
  unfold labelWeight
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hn) (by positivity)

private theorem labelWeight_ge_one (m : ℕ) (k : Space3) : 1 ≤ labelWeight m k := by
  unfold labelWeight
  have h := one_le_pow₀ (show 1 ≤ 1 + ‖k‖ by simp) (n := m)
  exact one_le_mul_of_one_le_of_one_le h (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))

private theorem frequency_labelWeight_le {h : ℝ} (hh : 0 ≤ h) {j m : ℕ} (hj : j + 1 ≤ m)
    (k : Space3) : freeEnergyFrequency h k * labelWeight j k ≤ h * labelWeight m k := by
  rw [freeEnergyFrequency, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh
  calc
    _ ≤ (1 + ‖k‖) * labelWeight j k :=
      mul_le_mul_of_nonneg_right (by linarith) (labelWeight_nonneg j k)
    _ = labelWeight (j + 1) k := by simp only [labelWeight, pow_succ]; ring
    _ ≤ _ := labelWeight_mono hj k

private theorem ordinary_linearLabel_budget {h : ℝ} (hh : 0 ≤ h) {g : Amp} (hg : Amplitude g)
    {j m : ℕ} (hj : j + 1 ≤ m) (hw : Amplitude (weightAmp (labelWeight m) g)) :
    Amplitude (weightAmp (labelWeight j) (ordinaryFreeEnergyLinearLabel h g)) ∧
      normAmp (weightAmp (labelWeight j) (ordinaryFreeEnergyLinearLabel h g)) ≤
        h * normAmp (weightAmp (labelWeight m) g) := by
  have hEq : weightAmp (labelWeight j) (ordinaryFreeEnergyLinearLabel h g) =
      Complex.I • weightAmp (fun k => freeEnergyFrequency h k * labelWeight j k) g := by
    funext k i
    simp only [weightAmp, ordinaryFreeEnergyLinearLabel, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hb := weightAmp_budget (w := fun k => freeEnergyFrequency h k * labelWeight j k) hg
    ((freeEnergyFrequency_measurable h).mul (LabelBounds.measurable_labelWeight j)) hw hh fun k => by
      unfold freeEnergyFrequency
      rw [abs_of_nonneg (labelWeight_nonneg m k), abs_of_nonneg (mul_nonneg
        (mul_nonneg hh (norm_nonneg _)) (labelWeight_nonneg j k))]
      exact frequency_labelWeight_le hh hj k
  rw [hEq]
  have hv := amplitude_smul Complex.I hb.1
  refine ⟨hv, ?_⟩
  rw [← ampLp_norm hv, ampLp_smul _ hb.1, norm_smul, Complex.norm_I, one_mul, ampLp_norm hb.1]
  exact hb.2

private theorem center_budget {h : ℝ} (hh : 0 ≤ h) {g : Amp} (hg : Amplitude g)
    {m : ℕ} (hm : 0 < m) (hw : Amplitude (weightAmp (labelWeight m) g)) :
    let N := normAmp (weightAmp (labelWeight m) g)
    Amplitude (weightAmp (freeEnergyFrequency h) g) ∧
      ‖(ordinaryFreeEnergyCenter h g : ℂ)‖ ≤ h * N ^ 2 := by
  intro N
  have hC := weightAmp_budget hg (freeEnergyFrequency_measurable h) hw hh fun k => by
    unfold freeEnergyFrequency
    rw [abs_of_nonneg (labelWeight_nonneg m k), abs_of_nonneg (mul_nonneg hh (norm_nonneg _))]
    exact (le_mul_of_one_le_right (mul_nonneg hh (norm_nonneg k)) (labelWeight_ge_one 0 k)).trans
      (frequency_labelWeight_le hh hm k)
  have hgN : normAmp g ≤ N := by
    apply normAmp_le_of_component_le hg hw
    intro k i
    change ‖g k i‖ ≤ ‖(labelWeight m k : ℂ) * g k i‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (labelWeight_nonneg m k)]
    exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one m k)
  refine ⟨hC.1, ?_⟩
  rw [← free_energy_center_pair h g]
  exact (pair_bound hg hC.1).trans (by
    calc
      _ ≤ N * (h * N) := mul_le_mul hgN hC.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring)

private theorem power_graph_sum {A : Spectrum H} {m : ℕ} {u v y z : H.E}
    (hu : Graph (A.power m) u y) (hv : Graph (A.power m) v z) :
    Graph (A.power m) (u + v) (y + z) :=
  graphMem.mpr ((A.power m).graph.add_mem (graphMem.mp hu) (graphMem.mp hv))

/-- The ordinary factor preserves every original shifted free-energy graph,
with a coefficient of degree at most `2 * m` in the weighted amplitude. -/
theorem ordinaryDisplacement_powerPolynomial {h : ℝ} (hh : 0 < h) (S : Sectors H) (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight (m + 2)) g) → ∀ {v w : H.E},
      Graph ((S.fock h).energy.power m) v w →
      (S.fock h).energy.graphBound m (S.displacement g v)
        ((1 + D * normAmp (weightAmp (labelWeight (m + 2)) g) +
          h * normAmp (weightAmp (labelWeight (m + 2)) g) ^ 2) ^ m * ‖w‖) := by
  let E := (S.fock h).energy
  have hE := (S.energyScale hh).nonnegative
  choose C hC hReal using fun j => ordinary_linear_energy_graph S hh j
  let D := h * (1 + ∑ j ∈ Finset.range m, C j)
  have hD : 0 < D := mul_pos hh (by
    have hsum := Finset.sum_nonneg (s := Finset.range m) fun j _ => (hC j).le
    linarith)
  refine ⟨D, hD, ?_⟩
  intro g hg hw v w hv
  let N := normAmp (weightAmp (labelWeight (m + 2)) g)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hCenter := center_budget hh.le hg (by omega : 0 < m + 2) hw
  have hWeight : Amplitude (weightAmp (labelWeight 2) g) :=
    (weightAmp_budget hg (LabelBounds.measurable_labelWeight 2) hw zero_le_one fun k => by
      rw [abs_of_nonneg (labelWeight_nonneg 2 k), abs_of_nonneg (labelWeight_nonneg (m + 2) k), one_mul]
      exact labelWeight_mono (by omega) k).1
  have hLabel : Amplitude (ordinaryFreeEnergyLinearLabel h g) := amplitude_smul _ hCenter.1
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hLabel) (ordinary_continuous S hLabel)
  apply conjugatedEnergy_power_graph hE (S.displacement g)
    (K := 1 + D * N + h * N ^ 2) (by positivity) _ hv
  intro j hj a b hab
  have hA : Graph (E.power (1 : ℝ)) a
      (Removal.graphInverse E j b) := by
    have he := (Removal.graphInverse_iff hE (j + 1) _ _).mp hab
    rw [Nat.add_comm, Removal.graphInverse_add hE] at he
    simpa only [Nat.cast_one] using (Removal.graphInverse_iff hE 1 _ _).mpr he
  let p := Removal.graphInverse E j b
  have hP : Graph (E.power j) p b := (Removal.graphInverse_iff hE j _ _).mpr rfl
  obtain ⟨q, hQ, hqNorm⟩ := powerMono hE (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ j) hab
  have hLab := ordinary_linearLabel_budget hh.le hg (by omega : j + 1 + 1 ≤ m + 2) hw
  obtain ⟨T, U, _, _, hU, _, hT, hTU, _⟩ := hReal j hLabel hLab.1 hX
  let z := T p
  have hz : Graph X.operator a z := by
    have hae := (Removal.graphInverse_iff hE 1 _ _).mp (by simpa only [Nat.cast_one] using hA)
    rw [hae]
    exact hT p
  have hZ : Graph (E.power j) z (U b) := by
    apply (Removal.graphInverse_iff hE j _ _).mpr
    exact hTU b
  let γ : ℂ := (ordinaryFreeEnergyCenter h g : ℂ)
  let a' := p + z + γ • a
  let b' := b + U b + γ • q
  have hFirst : Graph (E.power 1) (S.displacement g a) (S.displacement g a') := by
    have hA₀ := (powerOne E a (p - a)).mp (by rwa [sub_add_cancel])
    have hConj := ordinaryFreeEnergy_conjugation hh S hg hCenter.1 hWeight hX hA₀ hz
    have he : S.displacement g a' = S.displacement g (p - a + z + γ • a) + S.displacement g a := by
      rw [← map_add]
      congr 1
      dsimp [a']
      abel
    rw [he]
    exact (powerOne E _ _).mpr hConj
  have hScaled : Graph (E.power j) (γ • a) (γ • q) :=
    graphMem.mpr ((E.power j).graph.smul_mem γ (graphMem.mp hQ))
  have hHigher : Graph (E.power j) a' b' :=
    power_graph_sum (power_graph_sum hP hZ) hScaled
  refine ⟨a', b', hFirst, hHigher, ?_⟩
  have hCU : C j * h ≤ D := by
    have hsum : C j ≤ ∑ k ∈ Finset.range m, C k :=
      Finset.single_le_sum (f := C) (fun k _ => (hC k).le) (Finset.mem_range.mpr hj)
    dsimp only [D]
    rw [mul_comm (C j) h]
    exact mul_le_mul_of_nonneg_left (by linarith) hh.le
  have hUN : ‖U b‖ ≤ D * N * ‖b‖ := by
    refine (U.le_opNorm b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      _ ≤ C j * (h * N) := hU.trans (mul_le_mul_of_nonneg_left hLab.2 (hC j).le)
      _ = (C j * h) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCU hN
  have hCenterNorm : ‖γ • q‖ ≤ h * N ^ 2 * ‖b‖ := by
    rw [norm_smul]
    exact mul_le_mul hCenter.2 hqNorm (norm_nonneg _) (by positivity)
  calc
    ‖b'‖ ≤ ‖b‖ + ‖U b‖ + ‖γ • q‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖b‖ + D * N * ‖b‖ + h * N ^ 2 * ‖b‖ := by gcongr
    _ = _ := by ring

end QG.Scalar.Integration
