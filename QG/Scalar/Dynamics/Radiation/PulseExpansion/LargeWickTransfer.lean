import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! The ordinary displacement derivative on an energy-capped Fock vector. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Boson.Removal QG.Scalar.Fields

set_option autoImplicit false

open private dm_zero_probability weightedMode weightedMode_norm one_mode_pair
  from QG.Boson.Removal.Linear
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

private def createKernel (g : Amp) (p : Modes 1 × Modes 0) : ℂ :=
  modeProd g p.1

private def annihilateKernel (g : Amp) (p : Modes 0 × Modes 1) : ℂ :=
  conj (modeProd g p.2)

private theorem explicit_linear_kernels {g : Amp} (hg : Amplitude g)
    (hw : Amplitude (weightAmp (labelWeight 1) g)) :
    (MemLp (createKernel g) 2 ((dm 1).prod (dm 0)) ∧
      MemLp (costly 1 (createKernel g)) 2 ((dm 1).prod (dm 0))) ∧
    (MemLp (annihilateKernel g) 2 ((dm 0).prod (dm 1)) ∧
      MemLp (costly 1 (annihilateKernel g)) 2 ((dm 0).prod (dm 1))) ∧
    ∀ {a b : Amp}, Amplitude a → Amplitude b →
      symbol (createKernel g) a b = pairAmp a g ∧
      symbol (annihilateKernel g) a b = pairAmp g b := by
  let _ := dm_zero_probability
  have hfst : MeasurePreserving (Prod.fst : Modes 1 × Modes 0 → Modes 1)
      ((dm 1).prod (dm 0)) (dm 1) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Modes 0 × Modes 1 → Modes 1)
      ((dm 0).prod (dm 1)) (dm 1) := measurePreserving_snd
  have hc : costly 1 (createKernel g) = weightedMode 1 g ∘ Prod.fst := by
    funext p
    simp [costly, createKernel, weightedMode, Removal.cost]
  have ha : costly 1 (annihilateKernel g) = (fun x => conj (weightedMode 1 g x)) ∘ Prod.snd := by
    funext p
    simp [costly, annihilateKernel, weightedMode, Removal.cost]
  have hLp := (weightedMode_norm 1 hg hw).1
  refine ⟨⟨(modeProd_memLp hg).comp_measurePreserving hfst, hc.symm ▸
    hLp.comp_measurePreserving hfst⟩, ⟨(modeProd_memLp hg).star.comp_measurePreserving hsnd,
    ha.symm ▸ hLp.star.comp_measurePreserving hsnd⟩, ?_⟩
  intro a b hA hB
  constructor
  · calc
      symbol (createKernel g) a b =
          ∫ p : Modes 1 × Modes 0, conj (modeProd a p.1) * modeProd g p.1
            ∂(dm 1).prod (dm 0) := by
        simp [symbol, createKernel, modeProd, mul_comm]
      _ = _ := by
        rw [integral_fun_fst (fun x : Modes 1 => conj (modeProd a x) * modeProd g x),
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact one_mode_pair hA hg
  · calc
      symbol (annihilateKernel g) a b =
          ∫ p : Modes 0 × Modes 1, conj (modeProd g p.2) * modeProd b p.2
            ∂(dm 0).prod (dm 1) := by
        simp [symbol, annihilateKernel, modeProd]
      _ = _ := by
        rw [integral_fun_snd (fun x : Modes 1 => conj (modeProd g x) * modeProd b x),
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact one_mode_pair hg hB

private theorem ordinary_graph_normal {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Amp} (hg : Amplitude g) (hw : Amplitude (weightAmp (labelWeight 1) g))
    {Y : Spectrum H} (hY : Stone Y (fun t => S.displacement (t • g))) :
    ∃ T : Op H, (∀ z, Graph Y.operator (graphInverse (S.fock h).energy 1 z) (T z)) ∧
      ∀ w z, ⟪w, T z⟫_ℂ =
        -Complex.I * normal S (createKernel g) w (graphInverse (S.fock h).energy 1 z) +
        Complex.I * normal S (annihilateKernel g) w (graphInverse (S.fock h).energy 1 z) := by
  let E := (S.fock h).energy
  let G := graphInverse E
  have hE := S.energyScale hh
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨_, _, hKernels⟩ := normal_bounds S hh hs G (graphInverse_self hE.nonnegative) hWaves 0
  obtain ⟨hCreate, hAnnihilate, hSymbol⟩ := explicit_linear_kernels hg hw
  obtain ⟨Tcreate, _, _, _, _, _, hTcreate, _, _⟩ :=
    hKernels (by decide : 1 + 0 ≤ 2) (createKernel g) hCreate.2
  obtain ⟨Tannihilate, _, _, _, _, _, hTannihilate, _, _⟩ :=
    hKernels (by decide : 0 + 1 ≤ 2) (annihilateKernel g) hAnnihilate.2
  obtain ⟨_, _, hPrice⟩ := ordinary_linear_energy_graph S hh 0
  obtain ⟨T, _, _, _, _, _, hT, _, _⟩ := hPrice hg hw hY
  have hExact : T = (-Complex.I) • Tcreate + Complex.I • Tannihilate := by
    apply coherent_ext hh hE.nonnegative (hE.core zero_le_one)
    intro a b z hz
    obtain ⟨y, hy, hPair⟩ := ordinary_graph S hg (config_valid b) hY
    have hEq := graphUnique (hT z) (hz.symm ▸ hy)
    change G 1 z = S.expVec (configuration b) at hz
    rw [hEq, hPair (config_valid a)]
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, hTcreate, hTannihilate, hz]
    rw [normal_coherent S hCreate.1 (config_valid a) (config_valid b),
      normal_coherent S hAnnihilate.1 (config_valid a) (config_valid b)]
    change _ = -Complex.I * (symbol (createKernel g) (configuration a) (configuration b) *
        Complex.exp (pairAmp (configuration a) (configuration b))) +
      Complex.I * (symbol (annihilateKernel g) (configuration a) (configuration b) *
        Complex.exp (pairAmp (configuration a) (configuration b)))
    obtain ⟨hp, hm⟩ := hSymbol (config_valid a) (config_valid b)
    rw [hp, hm]
    ring
  refine ⟨T, hT, fun w z => ?_⟩
  rw [hExact]
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, hTcreate, hTannihilate]
  rfl

private theorem raw_energy_support {H : Hilbert} {h : ℝ} (S : Sectors H)
    {A : Set ℝ} (hA : MeasurableSet A) {v : H.E} {d n : ℕ} :
    ∀ᵐ p ∂(dm d).prod (dm n), (freeTotal h (join p.1 p.2).1).1 ∉ A →
      raw (S.wave (d + n) ((S.fock h).energy.P A v)) p.1 p.2 = 0 := by
  have hw := Sectors.energy_bounded_wave S (h := h) (indBB hA) (d + n) v
  rw [boundedInd _ hA] at hw
  filter_upwards [ae_join (d := d) (n := n) hw] with p hp hOutside
  rw [raw, hp]
  simp [ind, hOutside]

private theorem joined_energy {h : ℝ} {d n : ℕ} (a : Modes d) (x : Modes n) :
    (freeTotal h (join a x).1).1 = (freeTotal h a.1).1 + (freeTotal h x.1).1 := by
  simp only [freeTotal_time, join, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem normal_zero_above_energy {H : Hilbert} {h D b : ℝ} (S : Sectors H)
    {d e : ℕ} (K : Modes d × Modes e → ℂ)
    (hK : ∀ᵐ p ∂(dm d).prod (dm e), K p ≠ 0 →
      (freeTotal h p.1.1).1 ≤ (freeTotal h p.2.1).1 + b)
    {v : H.E} (hv : (S.fock h).energy.P (Iic D) v = v) (w : H.E) :
    normal S K ((S.fock h).energy.P (Ioi (D + b)) w) v = 0 := by
  unfold normal
  refine (tsum_congr fun n => ?_).trans (tsum_zero : (∑' _ : ℕ, (0 : ℂ)) = 0)
  rw [← integral_zero]
  apply integral_congr_ae
  have hLeft := (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
    (raw_energy_support (h := h) S (measurableSet_Ioi (a := D + b)) (v := w) (d := d) (n := n))
  have hRight := (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
    (raw_energy_support (h := h) S (measurableSet_Iic (a := D)) (v := v) (d := e) (n := n))
  rw [hv] at hRight
  filter_upwards [hLeft, hRight, Measure.quasiMeasurePreserving_fst.ae hK] with p hl hr hk
  by_cases hzero : K p.1 = 0
  · simp [entry, hzero]
  by_cases hCap : (freeTotal h (join p.1.2 p.2).1).1 ∈ Iic D
  · have hOutside : (freeTotal h (join p.1.1 p.2).1).1 ∉ Ioi (D + b) := by
      rw [mem_Ioi, not_lt, joined_energy]
      rw [mem_Iic, joined_energy] at hCap
      linarith [hk hzero]
    simp [entry, hl hOutside]
  · simp [entry, hr hCap]

private theorem mode_bound_of_support {h b : ℝ} {g : Amp}
    (hBand : ∀ᵐ k ∂volume, g k ≠ 0 → h * ‖k‖ ≤ b) :
    ∀ᵐ a ∂dm 1, modeProd g a ≠ 0 → (freeTotal h a.1).1 ≤ b := by
  have hm := (volume_preserving_piUnique (fun _ : Fin 1 => Space3)).quasiMeasurePreserving.ae hBand
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with a ha hn
  simp only [freeTotal_time, Fin.sum_univ_one]
  apply ha
  intro hz
  change g (a.1 0) = 0 at hz
  simp [modeProd, hz] at hn

/-- A weighted displacement generator raises the ordinary energy cap by at most
    the one-mode energy bound on its label. The same output gives the derivative
    of the real displacement line on the capped vector. -/
theorem ordinaryStone_energy_transfer_of_weight {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Amp} (hg : Amplitude g) (hw : Amplitude (weightAmp (labelWeight 1) g)) {Y : Spectrum H}
    (hY : Stone Y (fun t => S.displacement (t • g))) {D b : ℝ}
    (hBand : ∀ᵐ k ∂volume, g k ≠ 0 → h * ‖k‖ ≤ b) {v : H.E}
    (hv : (S.fock h).energy.P (Iic D) v = v) :
    ∃ y, Graph Y.operator v y ∧ (S.fock h).energy.P (Iic (D + b)) y = y ∧
      HasDerivAt (fun t : ℝ => S.displacement (t • g) v) (Complex.I • y) 0 := by
  let E := (S.fock h).energy
  have hE := (S.energyScale hh).nonnegative
  have hWide : E.P (Iic (max D 0)) v = v := by
    conv_lhs => rw [← hv]
    change (E.P (Iic (max D 0)) * E.P (Iic D)) v = v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iic.mpr (le_max_left _ _))]
    exact hv
  obtain ⟨z, hz, _⟩ := reached_wait_capped_power E hE (le_max_right D 0)
    (by norm_num : (0 : ℝ) ≤ 1) hWide
  have hInv : v = graphInverse E 1 z :=
    (graphInverse_iff hE 1 v z).mp (by simpa only [Nat.cast_one] using hz)
  obtain ⟨T, hT, hPair⟩ := ordinary_graph_normal S hh hg hw hY
  let y := T z
  have hy : Graph Y.operator v y := hInv.symm ▸ hT z
  have hMode := mode_bound_of_support hBand
  have hc : ∀ᵐ p ∂(dm 1).prod (dm 0), createKernel g p ≠ 0 →
      (freeTotal h p.1.1).1 ≤ (freeTotal h p.2.1).1 + b := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hMode] with p hp hn
    simpa only [freeTotal_time, Fin.sum_univ_zero, zero_add] using hp hn
  have ha : ∀ᵐ p ∂(dm 0).prod (dm 1), annihilateKernel g p ≠ 0 →
      (freeTotal h p.1.1).1 ≤ (freeTotal h p.2.1).1 + b := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hMode] with p hp hn
    have hp₀ : 0 ≤ (freeTotal h p.2.1).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg hh.le (norm_nonneg _)
    have hb := hp (fun he => hn (by simp [annihilateKernel, he]))
    rw [freeTotal_time (n := 0), Fin.sum_univ_zero]
    linarith
  have hHigh : E.P (Ioi (D + b)) y = 0 := by
    apply ext_inner_left ℂ
    intro w
    let P := E.P (Ioi (D + b))
    have hAdj : P.adjoint = P := (E.symm _ measurableSet_Ioi).adjoint_eq
    have hMove := ContinuousLinearMap.adjoint_inner_left P y w
    rw [hAdj] at hMove
    change ⟪w, P y⟫_ℂ = ⟪w, (0 : H.E)⟫_ℂ
    rw [inner_zero_right, ← hMove, hPair, ← hInv]
    rw [normal_zero_above_energy S _ hc hv w, normal_zero_above_energy S _ ha hv w]
    simp
  have hCompl := outer_projection_compl E (measurableSet_Iic (a := D + b)) y
  rw [compl_Iic] at hCompl
  refine ⟨y, hy, ?_, (hY.2 v y).mpr hy⟩
  simpa [hHigh] using hCompl

/-- The energy transfer and derivative for an annular displacement label. -/
theorem ordinaryStone_energy_transfer {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Amp} (hg : Annular g) {Y : Spectrum H}
    (hY : Stone Y (fun t => S.displacement (t • g))) {D b : ℝ}
    (hBand : ∀ᵐ k ∂volume, g k ≠ 0 → h * ‖k‖ ≤ b) {v : H.E}
    (hv : (S.fock h).energy.P (Iic D) v = v) :
    ∃ y, Graph Y.operator v y ∧ (S.fock h).energy.P (Iic (D + b)) y = y ∧
      HasDerivAt (fun t : ℝ => S.displacement (t • g) v) (Complex.I • y) 0 :=
  ordinaryStone_energy_transfer_of_weight S hh hg.1 (response_annular_label_weight hg 1) hY hBand hv

end QG.Scalar.Dynamics.Radiation
