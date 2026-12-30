import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.HaarLogicalResidence

/-! The fixed logical entrance columns enter the same continuous
stationary Haar menu as the original ordinary prefix instrument. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexOrder ENNReal Matrix Topology

namespace QG.Scalar.Microscopic.StationaryFirstZeroSelection

open StationaryFirstZeroEffect StationaryFirstZeroTrace
open private installed sourceEdgeMatrix prefixZeroInstrument rootRecord rootRecord_wave
  rootRecord_norm_sq trace_gram recordWave load installTuple_mix identityData_mix
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private coefficient_of_matchingMixers lowerTrace_continuous
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroSelection
open private haarLogicalEffect_eq_energy from QG.Scalar.BlackHoles.Microscopic.Residence.HaarLogicalResidence
open private residenceEnergy_continuous residenceAction_apply from QG.Scalar.BlackHoles.Microscopic.Residence.HaarBasisResidence
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private ordinary_loss_form from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {d : Mesh s} (A : Allocation d) {F : Barrier} {initial : ℕ}
  (root : UpperLevel (d := d) initial) (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

private abbrev Logical := EuclideanSpace ℂ (Fin (dimension d root.val))
private abbrev Tuple := MixerTuple (LevelDimension (d := d) (initial := initial))

private def pureLogical {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) PUnit.{1} ℂ :=
  fun i _ => v i

private theorem born_of_logical {ι : Type} [Fintype ι] {l n : ℕ}
    (C : Matrix ι (Fin l) ℂ) (K : Matrix (Fin l) (Fin n) ℂ) (v : Fin n → ℂ) :
    (Matrix.trace ((Cᴴ * C) * (K * (pureLogical v * (pureLogical v)ᴴ) * Kᴴ))).re =
      ∑ i, ‖(C *ᵥ (K *ᵥ v)) i‖ ^ 2 := by
  let V := pureLogical v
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

/-- The pure logical input uses the same original prefix tree and
zero outcome as the basis and normalized trace tests. -/
theorem logicalQuadratic_eq_prefix
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (N : ℕ) (v : Fin (dimension d root.val) → ℂ) (z : Tuple (d := d) (initial := initial))
    (G' : StationaryContactData d)
    (hmix : ∀ m : UpperLevel (d := d) initial, G'.mix m.val = (z m).val) :
    (dotProduct (star v) (effect x H G' A F E root.val N *ᵥ v)).re =
      (upperTree A root).firstZeroMass (sourceEdgeMatrix A (F := F) G E)
        (pureLogical v * (pureLogical v)ᴴ) (prefixZeroInstrument A (F := F) G E) (fun _ _ => True) N z := by
  let T := upperTree A root
  let Z := prefixZeroInstrument A (F := F) (initial := initial) G E
  let W := sourceEdgeMatrix A (F := F) (initial := initial) G E
  let u := rootRecord x H G'
  rw [ordinary_loss_form (x := x) (H := H) (F := F) G' A E root]
  simp_rw [← rootRecord_wave x H G', firstZero_prefix_born x H A root G' E hsep]
  simp only [rootRecord_norm_sq, mul_one]
  unfold StrictHaarTree.firstZeroMass
  simp only [ite_true]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => ?_
  let m := T.level n p
  let C := wordColumn A (installed (F := F) A G' E) m.val (vacuumWord A m.val)
  let K := (T.path n p).amplitude W z
  have hm := installed_vacuumEffect_conjugate A (F := F) G' E (identityData (initial := initial) G)
    m.val m.property.2.1 (identityData_mix G m)
  change Cᴴ * C = (G'.mix m.val)ᴴ * (Z m).effect PUnit.unit * G'.mix m.val at hm
  rw [hmix m] at hm
  rw [coefficient_of_matchingMixers A root G E G' z hmix]
  change (∑ i, ‖(C *ᵥ (K *ᵥ v)) i‖ ^ 2) =
    (Matrix.trace ((z m).valᴴ * (Z m).effect PUnit.unit * (z m).val *
      (K * (pureLogical v * (pureLogical v)ᴴ) * Kᴴ))).re
  rw [← hm, born_of_logical]

private theorem logicalQuadratic_continuous
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) (N : ℕ)
    (v : Fin (dimension d root.val) → ℂ) :
    Continuous (fun z : Tuple (d := d) (initial := initial) =>
      (dotProduct (star v) (effect x H (installTuple G z) A F E root.val N *ᵥ v)).re) := by
  let T := upperTree A root
  let Z := prefixZeroInstrument A (F := F) (initial := initial) G E
  let W := sourceEdgeMatrix A (F := F) (initial := initial) G E
  let ρ := pureLogical v * (pureLogical v)ᴴ
  rw [funext (fun z => logicalQuadratic_eq_prefix x H A root (F := F) G E hsep N v z
    (installTuple G z) (installTuple_mix G z))]
  change Continuous (T.firstZeroMass W ρ Z (fun _ _ => True) N)
  unfold StrictHaarTree.firstZeroMass
  simp only [ite_true]
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun p _ => ?_
  exact (Z (T.level n p)).continuous_wordMass_apply (T.continuous_incoming W ρ n p)
    (continuous_apply (T.level n p)) PUnit.unit

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The maximum loss in a fixed nonempty menu of actual input directions. -/
def logicalResidenceError (v : ι → Logical root) (z : Tuple (d := d) (initial := initial)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j =>
    let u := WithLp.ofLp (v j)
    (dotProduct (star u) (effect x H (installTuple G z) A F E root.val (root.val + 1) *ᵥ u)).re

/-- The fixed logical menu is continuous in the original mixer tuple. -/
theorem logicalResidenceError_continuous
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) (v : ι → Logical root) :
    Continuous (logicalResidenceError x H A root (F := F) G E v) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ =>
    logicalQuadratic_continuous x H A root G E hsep (root.val + 1) (WithLp.ofLp (v j))

private theorem haarLogicalEffect_continuous {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) : Continuous (fun u => haarLogicalEffect M u v) := by
  simp_rw [haarLogicalEffect_eq_energy, residenceAction_apply]
  apply (residenceEnergy_continuous M).comp
  have h : Continuous (fun u : LevelMixer n => u.val *ᵥ WithLp.ofLp v) := by
    fun_prop
  exact (PiLp.continuous_toLp 2 _).comp h

/-- The logical failure budget uses the same lower-mixer trace
event as the microscopic basis test. Conditional on those lower
mixers, the prefactor counts only the prescribed input directions. -/
theorem logicalResidenceError_bad_le
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (v : ι → Logical root) (hv : ∀ j, ‖v j‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) {traceBudget : ℝ≥0∞}
    (htrace : mixerTupleHaar (LowerDimension root)
      {w | t / 8 < lowerTrace x H A root (F := F) G E w} ≤ traceBudget) :
    mixerTupleHaar (LevelDimension (d := d) (initial := initial))
      {z | t < logicalResidenceError x H A root (F := F) G E v z} ≤
        traceBudget + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) := by
  let μ := mixerTupleHaar (LevelDimension (d := d) (initial := initial))
  let ν := mixerTupleHaar (LowerDimension root)
  let RootOnly := {m : UpperLevel (d := d) initial // ¬ m ≠ root}
  let Tail := MixerTuple (fun m : RootOnly => LevelDimension m.val)
  let η := mixerTupleHaar (fun m : RootOnly => LevelDimension m.val)
  let p : RootOnly := ⟨root, not_not_intro rfl⟩
  let C := (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8))
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun m : UpperLevel (d := d) initial => LevelMixer (LevelDimension m)) (· ≠ root)
  have he : MeasurePreserving e μ (ν.prod η) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun m : UpperLevel (d := d) initial => levelMixerHaar (LevelDimension m)) (· ≠ root)
  have hp : MeasurePreserving (Function.eval p) η (levelMixerHaar (dimension d root.val)) :=
    measurePreserving_eval (fun m : RootOnly => levelMixerHaar (LevelDimension m.val)) p
  let S : Set (Tuple (d := d) (initial := initial)) :=
    {z | t < logicalResidenceError x H A root (F := F) G E v z}
  let D : Set (MixerTuple (LowerDimension root) × Tail) := e.symm ⁻¹' S
  let T : Set (MixerTuple (LowerDimension root)) :=
    {w | t / 8 < lowerTrace x H A root (F := F) G E w}
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (lowerTrace_continuous x H A root G E hsep).measurable
  have hD : MeasurableSet D := (measurableSet_lt measurable_const
    (logicalResidenceError_continuous x H A root G E hsep v).measurable).preimage e.symm.measurable
  have hpre : e ⁻¹' D = S := by
    ext z
    change e.symm (e z) ∈ S ↔ z ∈ S
    rw [e.symm_apply_apply]
  have hgood (w : MixerTuple (LowerDimension root)) (hw : w ∉ T) : η (Prod.mk w ⁻¹' D) ≤ C := by
    let M := lowerEffect x H A root (F := F) G E w
    let P : Set (LevelMixer (dimension d root.val)) := {u | ∃ j, t < haarLogicalEffect M u (v j)}
    have hP : MeasurableSet P := by
      have hset : P = ⋃ j : ι, {u | t < haarLogicalEffect M u (v j)} := by ext u; simp [P]
      rw [hset]
      exact MeasurableSet.iUnion fun j =>
        measurableSet_lt measurable_const (haarLogicalEffect_continuous M (v j)).measurable
    have hsub : Prod.mk w ⁻¹' D ⊆ (Function.eval p) ⁻¹' P := by
      intro u hu
      let z := e.symm (w, u)
      have hfull : t < logicalResidenceError x H A root (F := F) G E v z := hu
      unfold logicalResidenceError at hfull
      rw [Finset.lt_sup'_iff] at hfull
      obtain ⟨j, _, hj⟩ := hfull
      have hsplit := e.apply_symm_apply (w, u)
      have hlo : (fun m : LowerLevel root => z m.val) = w := congrArg Prod.fst hsplit
      have hroot : z root = u p := congrArg (fun y : MixerTuple (LowerDimension root) × Tail => y.2 p) hsplit
      rw [installTuple_effect_conjugate x H A root G E z, hlo, hroot] at hj
      exact ⟨j, hj⟩
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hp.measurable hP, hp.map_eq]
    exact haarLogicalEffect_all_tail_of_normalizedTrace (dimension_pos d root.val) M
      (effect_pos x H (installTuple G (extendLower root w)) A F E _ _)
      (effect_le_one x H (installTuple G (extendLower root w)) A F E _ _) v hv ht (le_of_not_gt hw)
  change μ S ≤ _
  rw [← hpre, ← Measure.map_apply he.measurable hD, he.map_eq, Measure.prod_apply hD]
  calc
    _ ≤ ∫⁻ w, T.indicator (1 : MixerTuple (LowerDimension root) → ℝ≥0∞) w + C ∂ν := by
      apply lintegral_mono
      intro w
      change η (Prod.mk w ⁻¹' D) ≤ T.indicator (1 : MixerTuple (LowerDimension root) → ℝ≥0∞) w + C
      by_cases hw : w ∈ T
      · rw [Set.indicator_of_mem hw]
        have hη : η (Prod.mk w ⁻¹' D) ≤ 1 := by
          simpa only [measure_univ] using (measure_mono (μ := η) (Set.subset_univ (Prod.mk w ⁻¹' D)))
        exact hη.trans le_self_add
      · rw [Set.indicator_of_notMem hw, zero_add]
        exact hgood w hw
    _ = ν T + C := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hT, lintegral_const,
        measure_univ, mul_one]
    _ ≤ _ := add_le_add htrace le_rfl


section Menu

variable (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)

private abbrev MenuDim (j : J) := dimension d j.val

/-- The coherent entrance test on the same tuples as the clock menu. -/
def logicalMenuError (v : ι → Logical root) (z : MixerTuple (MenuDim (d := d) J)) : ℝ :=
  logicalResidenceError x H A root (F := F) G E v (restrictMenuTuple J hJ z)

theorem logicalMenuError_continuous
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) (v : ι → Logical root) :
    Continuous (logicalMenuError x H A root (F := F) G E J hJ v) :=
  (logicalResidenceError_continuous x H A root G E hsep v).comp
    (restrictMenuTuple_continuous J hJ)

/-- The same lower trace budget and coherent row count pay for the
extra test on the full clock menu. -/
theorem logicalMenuError_bad_le
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (v : ι → Logical root) (hv : ∀ j, ‖v j‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) {traceBudget rowBudget : ℝ≥0∞}
    (htrace : mixerTupleHaar (LowerDimension root)
      {w | t / 8 < lowerTrace x H A root (F := F) G E w} ≤ traceBudget)
    (hsize : (Fintype.card ι : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) ≤ rowBudget) :
    mixerTupleHaar (MenuDim (d := d) J)
      {z | t < logicalMenuError x H A root (F := F) G E J hJ v z} ≤ traceBudget + rowBudget := by
  let P := {z | t < logicalResidenceError x H A root (F := F) G E v z}
  have hp : MeasurableSet P :=
    measurableSet_lt measurable_const
      (logicalResidenceError_continuous x H A root G E hsep v).measurable
  have hm := restrictMenuTuple_measurePreserving J hJ
  change mixerTupleHaar (MenuDim (d := d) J) ((restrictMenuTuple J hJ) ⁻¹' P) ≤ _
  rw [← Measure.map_apply hm.measurable hp, hm.map_eq]
  exact (logicalResidenceError_bad_le x H A root G E hsep v hv ht htrace).trans
    (add_le_add_right hsize _)

/-- A passing test bounds every input row on the installation with
the exact same mixers at the original physical levels. -/
theorem logicalEffect_le_of_menuError
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (v : ι → Logical root) (z : MixerTuple (MenuDim (d := d) J))
    (G' : StationaryContactData d) (hmix : ∀ j : J, G'.mix j.val = (z j).val) {t : ℝ}
    (hpass : logicalMenuError x H A root (F := F) G E J hJ v z ≤ t)
    (j : ι) :
    let u := WithLp.ofLp (v j)
    (dotProduct (star u) (effect x H G' A F E root.val (root.val + 1) *ᵥ u)).re ≤ t := by
  let z' := restrictMenuTuple J hJ z
  let u := WithLp.ofLp (v j)
  change (dotProduct (star u) (effect x H G' A F E root.val (root.val + 1) *ᵥ u)).re ≤ t
  rw [logicalQuadratic_eq_prefix x H A root G E hsep _ u z' G' (fun m => hmix ⟨m.val, hJ m⟩),
    ← logicalQuadratic_eq_prefix x H A root G E hsep _ u z' (installTuple G z') (installTuple_mix G z')]
  exact (Finset.le_sup'
    (fun j =>
      let u := WithLp.ofLp (v j)
      (dotProduct (star u) (effect x H (installTuple G z') A F E root.val (root.val + 1) *ᵥ u)).re)
    (Finset.mem_univ j)).trans hpass

end Menu

end QG.Scalar.Microscopic.StationaryFirstZeroSelection
