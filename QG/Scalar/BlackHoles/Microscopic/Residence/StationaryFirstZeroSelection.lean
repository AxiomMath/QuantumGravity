import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceSelection

/-! The continuous supplementary selection test for the installed
first-zero cutoff, with independent lower and initial Haar budgets. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexOrder ENNReal Matrix Topology

namespace QG.Scalar.Microscopic.StationaryFirstZeroSelection

open StationaryFirstZeroEffect StationaryFirstZeroTrace
open private installed sourceEdgeMatrix prefixZeroInstrument rootRecord rootRecord_wave
  rootRecord_norm_sq trace_gram bodyBasis load_bodyBasis prefixCoefficient
  identityData_mix recordWave load Q_load installTuple_mix replaceRoot
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private vacuum_past from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstArrival
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private U from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {d : Mesh s} (A : Allocation d) {F : Barrier} {initial : ℕ}
  (root : UpperLevel (d := d) initial) (G : StationaryContactData d) (B : ExteriorFallbackMargins d)

private abbrev Full := MixerTuple (LevelDimension (d := d) (initial := initial))
private abbrev Lower := MixerTuple (LowerDimension root)
private abbrev Basis := Fin (dimension d root.val)

private def pureBody {n : ℕ} (j : Fin n) : Matrix (Fin n) PUnit.{1} ℂ :=
  fun i _ => bodyBasis j i

private theorem born_of_pure {ι : Type} [Fintype ι] {r n : ℕ}
    (C : Matrix ι (Fin r) ℂ) (K : Matrix (Fin r) (Fin n) ℂ) (j : Fin n) :
    (Matrix.trace ((Cᴴ * C) * (K * (pureBody j * (pureBody j)ᴴ) * Kᴴ))).re =
      ∑ i, ‖(C *ᵥ (K *ᵥ bodyBasis j)) i‖ ^ 2 := by
  let V := pureBody j
  have hh : K * (V * Vᴴ) * Kᴴ = (K * V) * (K * V)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hh]
  let W := K * V
  have ht : Matrix.trace ((Cᴴ * C) * (W * Wᴴ)) = Matrix.trace ((C * W)ᴴ * (C * W)) := by
    calc
      _ = Matrix.trace (((Cᴴ * C) * W) * Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Wᴴ * ((Cᴴ * C) * W)) := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.conjTranspose_mul C W]; simp only [Matrix.mul_assoc]
  change (Matrix.trace ((Cᴴ * C) * (W * Wᴴ))).re = _
  rw [ht, trace_gram, Finset.univ_unique, Finset.sum_singleton]
  rfl

private theorem coefficient_of_matchingMixers (G' : StationaryContactData d)
    (z : Full (d := d) (initial := initial))
    (hmix : ∀ m : UpperLevel (d := d) initial, G'.mix m.val = (z m).val)
    (v : Basis root → ℂ) (n : ℕ) (p : (upperTree A root).Node n) :
    prefixCoefficient A root (F := F) G' B v n p =
      ((upperTree A root).path n p).amplitude (sourceEdgeMatrix A (F := F) G B) z *ᵥ v := by
  induction n with
  | zero => change v = 1 *ᵥ v; rw [Matrix.one_mulVec]
  | succ n ih =>
    rcases p with ⟨p, a⟩
    let m := (upperTree A root).level n p
    let M := wordColumn A (installed (F := F) A (identityData (initial := initial) G) B) m.val a.val
    let W := ((upperTree A root).path n p).amplitude (sourceEdgeMatrix A (F := F) G B) z
    change wordColumn A (installed (F := F) A G' B) m.val a.val *ᵥ
      prefixCoefficient A root (F := F) G' B v n p = (M * (z m).val * W) *ᵥ v
    rw [installed_wordColumn_right A G' B (identityData (initial := initial) G)
      m.val m.property.2.1 (identityData_mix G m) a.val a.property.1,
      hmix m, ih p, Matrix.mulVec_mulVec]

private theorem effect_diagonal_eq_prefix (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (N : ℕ) (j : Basis root) (z : Full (d := d) (initial := initial)) (G' : StationaryContactData d)
    (hmix : ∀ m : UpperLevel (d := d) initial, G'.mix m.val = (z m).val) :
    (effect x H G' A F B root.val N j j).re =
      (upperTree A root).firstZeroMass (sourceEdgeMatrix A (F := F) G B)
        (pureBody j * (pureBody j)ᴴ) (prefixZeroInstrument A (F := F) G B) (fun _ _ => True) N z := by
  let T := upperTree A root
  let Z := prefixZeroInstrument A (F := F) (initial := initial) G B
  let W := sourceEdgeMatrix A (F := F) (initial := initial) G B
  let u := rootRecord x H G'
  let Q := (1 - StationaryFirstArrival.terminalProjection (d := d) x H : Op (visitHilbert d x.H))
  have hq : Q (visitBody d x.H root.val j x.o) =
      load x root.val (bodyBasis j) (recordWave x H G'.spacing_pos u) := by
    rw [show recordWave x H G'.spacing_pos u = x.o from rootRecord_wave x H G']
    rw [← load_bodyBasis x root.val j x.o, Q_load x H _ _ (vacuum_past x H (d := d)),
      ite_eq_right root.property.2.2]
  rw [effect_diagonal]
  change (∑ n ∈ Finset.range N,
      ‖StationaryUpperResidence.firstZero x H G' A F B (Q (visitBody d x.H root.val j x.o)) n‖ ^ 2) =
    T.firstZeroMass W (pureBody j * (pureBody j)ᴴ) Z (fun _ _ => True) N z
  rw [hq]
  unfold StrictHaarTree.firstZeroMass
  simp only [ite_true]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [firstZero_prefix_born x H A root G' B hsep]
  simp only [u, rootRecord_norm_sq, mul_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  let m := T.level n p
  let C := wordColumn A (installed (F := F) A G' B) m.val (vacuumWord A m.val)
  let K := (T.path n p).amplitude W z
  have hm := installed_vacuumEffect_conjugate A (F := F) G' B (identityData (initial := initial) G)
    m.val m.property.2.1 (identityData_mix G m)
  change Cᴴ * C = (G'.mix m.val)ᴴ * (Z m).effect PUnit.unit * G'.mix m.val at hm
  rw [hmix m] at hm
  rw [coefficient_of_matchingMixers A root G B G' z hmix]
  change (∑ i, ‖(C *ᵥ (K *ᵥ bodyBasis j)) i‖ ^ 2) =
    (Matrix.trace ((z m).valᴴ * (Z m).effect PUnit.unit * (z m).val *
      (K * (pureBody j * (pureBody j)ᴴ) * Kᴴ))).re
  rw [← hm, born_of_pure]

private theorem effect_diagonal_continuous
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) (N : ℕ) (j : Basis root) :
    Continuous (fun z : Full (d := d) (initial := initial) =>
      (effect x H (installTuple G z) A F B root.val N j j).re) := by
  let T := upperTree A root
  let Z := prefixZeroInstrument A (F := F) (initial := initial) G B
  let W := sourceEdgeMatrix A (F := F) (initial := initial) G B
  let ρ := pureBody j * (pureBody j)ᴴ
  rw [funext (fun z => effect_diagonal_eq_prefix x H A root (F := F) G B hsep N j z
    (installTuple G z) (installTuple_mix G z))]
  change Continuous (T.firstZeroMass W ρ Z (fun _ _ => True) N)
  unfold StrictHaarTree.firstZeroMass
  simp only [ite_true]
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun p _ => ?_
  exact (Z (T.level n p)).continuous_wordMass_apply (T.continuous_incoming W ρ n p)
    (continuous_apply (T.level n p)) PUnit.unit

private theorem basis_nonempty : (Finset.univ : Finset (Basis root)).Nonempty :=
  ⟨⟨0, dimension_pos d root.val⟩, Finset.mem_univ _⟩

/-- The largest squared first-zero mass among the original body basis
vectors, at the exact integer-level residence cutoff. -/
def residenceError (z : Full (d := d) (initial := initial)) : ℝ :=
  Finset.univ.sup' (basis_nonempty root) fun j =>
    (effect x H (installTuple G z) A F B root.val (root.val + 1) j j).re

/-- The scalar error can enter the existing open strict selection menu. -/
theorem residenceError_continuous
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) :
    Continuous (residenceError x H A root (F := F) G B) := by
  exact Continuous.finset_sup'_apply (basis_nonempty root) fun i _ =>
    effect_diagonal_continuous x H A root G B hsep (root.val + 1) i

/-- Testing the scalar against a tolerance tests exactly the original
basis diagonals. -/
theorem residenceError_bad_iff (z : Full (d := d) (initial := initial)) (t : ℝ) :
    t < residenceError x H A root (F := F) G B z ↔
      ∃ i : Basis root, t < (effect x H (installTuple G z) A F B root.val (root.val + 1) i i).re := by
  simp [residenceError, Finset.lt_sup'_iff]

/-- A passing scalar test supplies the canonical physical cutoff. -/
theorem terminalCutoff_of_residenceError (z : Full (d := d) (initial := initial)) {p : ℝ}
    (hslots : Real.sqrt ((root.val + 1 : ℕ) + 1) ≤ r s.1 ^ p)
    (hpass : residenceError x H A root (F := F) G B z ≤ stationaryResidenceThreshold (r s.1)) :
    StationaryTerminalCutoff x H (U x H (installTuple G z) A F B) root.val (root.val + 1) p := by
  apply StationaryUpperResidence.terminalCutoff_of_firstZero x H (installTuple G z) A F B root.val hslots
  intro i
  rw [← effect_diagonal]
  exact (Finset.le_sup' (fun j => (effect x H (installTuple G z) A F B root.val (root.val + 1) j j).re)
    (Finset.mem_univ i)).trans hpass

private theorem extendLower_continuous : Continuous (extendLower root) := by
  apply continuous_pi
  intro m
  by_cases hm : m ≠ root
  · simpa only [extendLower, dite_eq_left hm] using
      (continuous_apply (⟨m, hm⟩ : LowerLevel root) :
        Continuous (fun w : Lower root => w ⟨m, hm⟩))
  · simpa only [extendLower, dite_eq_right hm] using
      (continuous_const : Continuous (fun _ : Lower root => (1 : LevelMixer (LevelDimension m))))

/-- The conditional effect fixes the lower mixers and sets the
initial mixer to the identity. -/
def lowerEffect (w : Lower root) : Matrix (Basis root) (Basis root) ℂ :=
  effect x H (installTuple G (extendLower root w)) A F B root.val (root.val + 1)

/-- The scalar trace test that determines the good lower mixer tuples. -/
def lowerTrace (w : Lower root) : ℝ :=
  (lowerEffect x H A root (F := F) G B w).trace.re / (dimension d root.val : ℝ)

private theorem lowerTrace_continuous
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) :
    Continuous (lowerTrace x H A root (F := F) G B) := by
  unfold lowerTrace lowerEffect Matrix.trace
  simp only [Matrix.diag_apply, Complex.re_sum]
  exact (continuous_finsetSum _ fun i _ =>
    (effect_diagonal_continuous x H A root (F := F) G B hsep (root.val + 1) i).comp
      (extendLower_continuous root)).div_const _

private theorem haarBasisDiagonal_continuous {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    Continuous (fun u => haarBasisDiagonal M u i) := by
  unfold haarBasisDiagonal
  simp only [Matrix.star_eq_conjTranspose]
  have h : Continuous (fun u : LevelMixer n => u.valᴴ * M * u.val) :=
    (continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val
  exact Complex.continuous_re.comp ((continuous_apply i).comp ((continuous_apply i).comp h))

/-- The full-tuple effect uses the original initial mixer by
conjugation of the conditional lower-mixer effect. -/
theorem installTuple_effect_conjugate (z : Full (d := d) (initial := initial)) :
    effect x H (installTuple G z) A F B root.val (root.val + 1) =
      (z root).valᴴ * lowerEffect x H A root (F := F) G B (fun m => z m.val) * (z root).val := by
  rw [ordinary_effect_conjugate x H (installTuple G z) A F B root.val (root.val + 1) root.property.2.1,
    installTuple_mix G z root, ← replaceRoot root G z]
  rfl

/-- The full Haar failure mass is at most the sum of the supplied
lower-trace budget and the uniform conditional basis budget. -/
theorem residenceError_bad_le
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {t : ℝ} {traceBudget basisBudget : ℝ≥0∞}
    (htrace : mixerTupleHaar (LowerDimension root)
      {w | t / 8 < lowerTrace x H A root (F := F) G B w} ≤ traceBudget)
    (hconditional : ∀ M : Matrix (Basis root) (Basis root) ℂ,
      M.PosSemidef → (1 - M).PosSemidef →
      M.trace.re / (dimension d root.val : ℝ) ≤ t / 8 →
      levelMixerHaar (dimension d root.val) {u | ∃ i, t < haarBasisDiagonal M u i} ≤ basisBudget) :
    mixerTupleHaar (LevelDimension (d := d) (initial := initial))
      {z | t < residenceError x H A root (F := F) G B z} ≤ traceBudget + basisBudget := by
  let μ := mixerTupleHaar (LevelDimension (d := d) (initial := initial))
  let ν := mixerTupleHaar (LowerDimension root)
  let RootOnly := {m : UpperLevel (d := d) initial // ¬ m ≠ root}
  let Tail := MixerTuple (fun m : RootOnly => LevelDimension m.val)
  let η := mixerTupleHaar (fun m : RootOnly => LevelDimension m.val)
  let p : RootOnly := ⟨root, not_not_intro rfl⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun m : UpperLevel (d := d) initial => LevelMixer (LevelDimension m)) (· ≠ root)
  have he : MeasurePreserving e μ (ν.prod η) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun m : UpperLevel (d := d) initial => levelMixerHaar (LevelDimension m)) (· ≠ root)
  have hp : MeasurePreserving (Function.eval p) η (levelMixerHaar (dimension d root.val)) :=
    measurePreserving_eval (fun m : RootOnly => levelMixerHaar (LevelDimension m.val)) p
  let S : Set (Full (d := d) (initial := initial)) :=
    {z | t < residenceError x H A root (F := F) G B z}
  let D : Set (Lower root × Tail) := e.symm ⁻¹' S
  let T : Set (Lower root) := {w | t / 8 < lowerTrace x H A root (F := F) G B w}
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (lowerTrace_continuous x H A root G B hsep).measurable
  have hD : MeasurableSet D := (measurableSet_lt measurable_const
    (residenceError_continuous x H A root G B hsep).measurable).preimage e.symm.measurable
  have hpre : e ⁻¹' D = S := by
    ext z
    change e.symm (e z) ∈ S ↔ z ∈ S
    rw [e.symm_apply_apply]
  have hgood (w : Lower root) (hw : w ∉ T) : η (Prod.mk w ⁻¹' D) ≤ basisBudget := by
    let M := lowerEffect x H A root (F := F) G B w
    let P : Set (LevelMixer (dimension d root.val)) := {u | ∃ i, t < haarBasisDiagonal M u i}
    have hP : MeasurableSet P := by
      have hset : P = ⋃ i : Basis root, {u | t < haarBasisDiagonal M u i} := by
        ext u
        simp [P]
      rw [hset]
      exact MeasurableSet.iUnion fun i =>
        measurableSet_lt measurable_const (haarBasisDiagonal_continuous M i).measurable
    have hsub : Prod.mk w ⁻¹' D ⊆ (Function.eval p) ⁻¹' P := by
      intro v hv
      let z := e.symm (w, v)
      have hfull : t < residenceError x H A root (F := F) G B z := hv
      obtain ⟨i, hi⟩ := (residenceError_bad_iff x H A root G B z t).mp hfull
      have hsplit := e.apply_symm_apply (w, v)
      have hlo : (fun m : LowerLevel root => z m.val) = w := congrArg Prod.fst hsplit
      have hroot : z root = v p := congrArg (fun y : Lower root × Tail => y.2 p) hsplit
      rw [installTuple_effect_conjugate x H A root G B z, hlo, hroot] at hi
      exact ⟨i, hi⟩
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hp.measurable hP, hp.map_eq]
    exact hconditional M (effect_pos x H (installTuple G (extendLower root w)) A F B _ _)
      (effect_le_one x H (installTuple G (extendLower root w)) A F B _ _) (le_of_not_gt hw)
  change μ S ≤ _
  rw [← hpre, ← Measure.map_apply he.measurable hD, he.map_eq, Measure.prod_apply hD]
  calc
    _ ≤ ∫⁻ w, T.indicator (1 : Lower root → ℝ≥0∞) w + basisBudget ∂ν := by
      apply lintegral_mono
      intro w
      change η (Prod.mk w ⁻¹' D) ≤ T.indicator (1 : Lower root → ℝ≥0∞) w + basisBudget
      by_cases hw : w ∈ T
      · rw [Set.indicator_of_mem hw]
        have hη : η (Prod.mk w ⁻¹' D) ≤ 1 := by
          simpa only [measure_univ] using (measure_mono (μ := η) (Set.subset_univ (Prod.mk w ⁻¹' D)))
        exact hη.trans le_self_add
      · rw [Set.indicator_of_notMem hw, zero_add]
        exact hgood w hw
    _ = ν T + basisBudget := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hT, lintegral_const,
        measure_univ, mul_one]
    _ ≤ traceBudget + basisBudget := add_le_add htrace le_rfl

/-- The numerical conditional budget can be supplied directly as the
explicit original-dimension Haar tail. -/
theorem residenceError_bad_le_of_dimension
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {t : ℝ} (ht : t ∈ Icc 0 1) {traceBudget basisBudget : ℝ≥0∞}
    (htrace : mixerTupleHaar (LowerDimension root)
      {w | t / 8 < lowerTrace x H A root (F := F) G B w} ≤ traceBudget)
    (hsize : (dimension d root.val : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) ≤ basisBudget) :
    mixerTupleHaar (LevelDimension (d := d) (initial := initial))
      {z | t < residenceError x H A root (F := F) G B z} ≤ traceBudget + basisBudget := by
  apply residenceError_bad_le x H A root G B hsep htrace
  intro M hM hI hsmall
  exact (haarBasisDiagonal_all_tail_of_normalizedTrace (dimension_pos d root.val) M hM hI ht hsmall).trans hsize

/-- The cutoff consumer applies to any installation with the same
selected mixers on the finite upper levels. -/
theorem terminalCutoff_of_matchingMixers (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (z : Full (d := d) (initial := initial)) (G' : StationaryContactData d)
    (hmix : ∀ m : UpperLevel (d := d) initial, G'.mix m.val = (z m).val) {p : ℝ}
    (hslots : Real.sqrt ((root.val + 1 : ℕ) + 1) ≤ r s.1 ^ p)
    (hpass : residenceError x H A root (F := F) G B z ≤ stationaryResidenceThreshold (r s.1)) :
    StationaryTerminalCutoff x H (U x H G' A F B) root.val (root.val + 1) p := by
  apply StationaryUpperResidence.terminalCutoff_of_firstZero x H G' A F B root.val hslots
  intro i
  rw [← effect_diagonal, effect_diagonal_eq_prefix x H A root G B hsep _ i z G' hmix,
    ← effect_diagonal_eq_prefix x H A root G B hsep _ i z (installTuple G z) (installTuple_mix G z)]
  exact (Finset.le_sup' (fun j => (effect x H (installTuple G z) A F B root.val (root.val + 1) j j).re)
    (Finset.mem_univ i)).trans hpass

section Menu

variable (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)

private abbrev MenuDimensions (j : J) := dimension d j.val

/-- Restrict the original menu tuple to its ordinary upper coordinates,
with every basis dimension definitionally the original one. -/
def restrictMenuTuple (z : MixerTuple (MenuDimensions (d := d) J)) :
    Full (d := d) (initial := initial) :=
  fun m => z ⟨m.val, hJ m⟩

theorem restrictMenuTuple_continuous :
    Continuous (restrictMenuTuple J hJ) := by
  apply continuous_pi
  intro m
  change Continuous (fun z : MixerTuple (MenuDimensions (d := d) J) => z ⟨m.val, hJ m⟩)
  exact continuous_apply (⟨m.val, hJ m⟩ : J)

/-- The common menu may include additional levels; its coordinate
restriction retains product Haar on the upper levels. -/
theorem restrictMenuTuple_measurePreserving :
    MeasurePreserving (restrictMenuTuple J hJ) (mixerTupleHaar (MenuDimensions (d := d) J))
      (mixerTupleHaar (LevelDimension (d := d) (initial := initial))) := by
  let P (j : J) :=
    j.val ≤ initial ∧ (main d j.val ∨ lowRange d j.val) ∧ ¬ (j.val = 0 ∨ boundary d j.val)
  let dims := MenuDimensions (d := d) J
  let f : Subtype P ≃ UpperLevel (d := d) initial :=
    ⟨fun j => ⟨j.val.val, j.property⟩, fun m => ⟨⟨m.val, hJ m⟩, m.property⟩, fun _ => rfl, fun _ => rfl⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun j => LevelMixer (dims j)) P
  let e' := MeasurableEquiv.piCongrLeft (fun m => LevelMixer (LevelDimension m)) f
  let ν := mixerTupleHaar (fun j : Subtype P => dims j.val)
  let η := mixerTupleHaar (fun j : {j // ¬ P j} => dims j.val)
  have he : MeasurePreserving e (mixerTupleHaar dims) (ν.prod η) :=
    measurePreserving_piEquivPiSubtypeProd (fun j => levelMixerHaar (dims j)) P
  have hp : MeasurePreserving Prod.fst (ν.prod η) ν := measurePreserving_fst
  have he' : MeasurePreserving e' ν (mixerTupleHaar (LevelDimension (d := d) (initial := initial))) :=
    measurePreserving_piCongrLeft (fun m => levelMixerHaar (LevelDimension m)) f
  have hrestrict (z : MixerTuple (MenuDimensions (d := d) J)) :
      restrictMenuTuple J hJ z = e' (e z).1 := by
    funext m
    have heq := Equiv.piCongrLeft_apply_apply (fun m => LevelMixer (LevelDimension m)) f
      (e z).1 (f.symm m)
    exact heq.symm
  rw [funext hrestrict]
  exact he'.comp (hp.comp he)

/-- The residence error pulled back to the existing strict menu tuple. -/
def menuError (z : MixerTuple (MenuDimensions (d := d) J)) : ℝ :=
  residenceError x H A root (F := F) G B (restrictMenuTuple J hJ z)

theorem menuError_continuous
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) :
    Continuous (menuError x H A root (F := F) G B J hJ) :=
  (residenceError_continuous x H A root G B hsep).comp (restrictMenuTuple_continuous J hJ)

/-- The supplemental menu test uses the same bad-event mass as the
upper-level Haar experiment. -/
theorem menuError_bad_eq (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) (t : ℝ) :
    mixerTupleHaar (MenuDimensions (d := d) J) {z | t < menuError x H A root (F := F) G B J hJ z} =
    mixerTupleHaar (LevelDimension (d := d) (initial := initial))
      {z | t < residenceError x H A root (F := F) G B z} := by
  let P := {z | t < residenceError x H A root (F := F) G B z}
  have hp : MeasurableSet P :=
    measurableSet_lt measurable_const (residenceError_continuous x H A root G B hsep).measurable
  have hm := restrictMenuTuple_measurePreserving J hJ
  change mixerTupleHaar (MenuDimensions (d := d) J) ((restrictMenuTuple J hJ) ⁻¹' P) = _
  rw [← Measure.map_apply hm.measurable hp, hm.map_eq]

/-- The numerical budgets give the bad-event bound in the shape
required by the supplemental strict menu. -/
theorem menuError_bad_le_of_dimension
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {t : ℝ} (ht : t ∈ Icc 0 1) {traceBudget basisBudget : ℝ≥0∞}
    (htrace : mixerTupleHaar (LowerDimension root)
      {w | t / 8 < lowerTrace x H A root (F := F) G B w} ≤ traceBudget)
    (hsize : (dimension d root.val : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) ≤ basisBudget) :
    mixerTupleHaar (MenuDimensions (d := d) J)
      {z | t < menuError x H A root (F := F) G B J hJ z} ≤ traceBudget + basisBudget := by
  rw [menuError_bad_eq x H A root G B J hJ hsep]
  exact residenceError_bad_le_of_dimension x H A root G B hsep ht htrace hsize

/-- A passing supplemental test yields the cutoff for the original
installation of that menu tuple. -/
theorem terminalCutoff_of_menuError (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (z : MixerTuple (MenuDimensions (d := d) J)) (G' : StationaryContactData d)
    (hmix : ∀ j : J, G'.mix j.val = (z j).val) {p : ℝ}
    (hslots : Real.sqrt ((root.val + 1 : ℕ) + 1) ≤ r s.1 ^ p)
    (hpass : menuError x H A root (F := F) G B J hJ z < stationaryResidenceThreshold (r s.1)) :
    StationaryTerminalCutoff x H (U x H G' A F B) root.val (root.val + 1) p :=
  terminalCutoff_of_matchingMixers x H A root G B hsep (restrictMenuTuple J hJ z) G'
    (fun m => hmix ⟨m.val, hJ m⟩) hslots hpass.le

end Menu

end QG.Scalar.Microscopic.StationaryFirstZeroSelection
