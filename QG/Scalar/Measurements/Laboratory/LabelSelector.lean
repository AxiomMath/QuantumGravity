import QG.Scalar.Laboratory.Controls.LabFrameInsertion
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! The ordinary Fock selector for the forty labelled scalar shells. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Scattering
open private QG.Scalar.Laboratory.multiplier_of_perm from QG.Scalar.Laboratory.Controls.LabFrameInsertion
open private QG.Scalar.Laboratory.labelSectors from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

variable {c : Constants} {j n : ℕ}

private theorem multiplier_measurable (c : Constants) (j : ℕ) (a : Spins n) :
    MeasurableSet {k : Shell n | multiplier c j k a} := by
  have hFreq (i : Fin n) : Measurable (fun k : Shell n => c.length * ‖k i‖) :=
    measurable_const.mul (measurable_pi_apply i).norm
  have hMom : Measurable (fun k : Shell n => ‖(freeTotal c.hbar k).2‖) := by
    have hTerm (i : Fin n) : Measurable (fun k : Shell n => c.hbar • k i) :=
      (measurable_pi_apply i).const_smul c.hbar
    simp only [QG.Boson.freeTotal_space]
    exact (Finset.measurable_sum _ fun i _ => hTerm i).norm
  simp only [multiplier, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun b => ?_
  have hHigh : MeasurableSet {k : Shell n | highSupport c j (k ∘ b)} := by
    simp only [highSupport, Function.comp_apply, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt ((hFreq (b i)).sub_const (bandSlot j i)).abs measurable_const
  have hLow : MeasurableSet {k : Shell n | ∀ i, i ∉ Set.range b → c.length * ‖k i‖ < 1} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ Set.range b
    · simp [hi]
    · simpa [hi] using
        measurableSet_lt (hFreq i) (measurable_const : Measurable (fun _ : Shell n => (1 : ℝ)))
  have hLowSum : Measurable (fun k : Shell n => ∑ i, if i ∉ Set.range b then c.length * ‖k i‖ else 0) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hi : i ∈ Set.range b
    · simp [hi]
    · simpa [hi] using hFreq i
  exact hHigh.inter ((MeasurableSet.const _).inter (hLow.inter
    ((measurableSet_le hLowSum measurable_const).inter
      ((MeasurableSet.const _).inter (measurableSet_le hMom measurable_const)))))

private theorem multiplier_perm (σ : Equiv.Perm (Fin n)) (k : Shell n) (a : Spins n) :
    multiplier c j (k ∘ σ) (a ∘ σ) ↔ multiplier c j k a := by
  refine ⟨QG.Scalar.Laboratory.multiplier_of_perm σ, fun h => QG.Scalar.Laboratory.multiplier_of_perm σ.symm ?_⟩
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h

private theorem multiplier_spin_congr (k : Shell n) {a b : Spins n}
    (h : ∀ i, a i = sc ↔ b i = sc) :
    multiplier c j k a ↔ multiplier c j k b := by
  unfold multiplier
  simp only [h]

private theorem multiplier_update_tt (k : Shell n) (a : Spins n) (i : Fin n)
    (l m : Axis) :
    multiplier c j k (Function.update a i (tt l m)) ↔
      multiplier c j k (Function.update a i (tt 0 0)) := by
  apply multiplier_spin_congr
  intro s
  by_cases h : s = i
  · subst s
    simp [tt, sc]
  · simp [Function.update_of_ne h]

private def selectSector (c : Constants) (j : ℕ) (f : Sector n) : Sector n :=
  fun k a => if multiplier c j k a then f k a else 0

private theorem selectSector_valid {f : Sector n} (hf : SymmetricSector f) :
    SymmetricSector (selectSector c j f) := by
  refine ⟨fun a => ?_, fun σ => ?_, ?_⟩
  · exact (hf.1 a).indicator (multiplier_measurable c j a).nullMeasurableSet
  · filter_upwards [hf.2.1 σ] with k hk a
    simp only [selectSector, multiplier_perm, hk a]
  · filter_upwards [hf.2.2] with k hk a i
    have h := hk a i
    unfold Screen at h ⊢
    simp only [selectSector, multiplier_update_tt]
    by_cases h0 : multiplier c j k (Function.update a i (tt 0 0))
    · simpa only [ite_eq_left h0] using h
    · simp [h0]

private theorem selectSector_bound {f : Sector n} (hf : SymmetricSector f) :
    (sectorInner (selectSector c j f) (selectSector c j f)).re ≤
      (1 : ℝ) ^ 2 * (sectorInner f f).re := by
  have hInt {g : Sector n} (hg : SymmetricSector g) :
      Integrable (fun k => ∑ a, ‖g k a‖ ^ 2) volume :=
    integrable_finsetSum _ fun a _ => (hg.1 a).integrable_norm_pow (by decide)
  simp only [one_pow, one_mul, sectorInner_diag_re]
  refine integral_mono (hInt (selectSector_valid hf)) (hInt hf) fun k => ?_
  exact Finset.sum_le_sum fun a _ => by
    by_cases h : multiplier c j k a <;> simp [selectSector, h]

private theorem selectSector_wave_add (x : Realized c) (j n : ℕ) (v w : x.H.E) :
    selectSector c j (x.F.wave n (v + w)) =ᵐ[volume]
      selectSector c j (x.F.wave n v) + selectSector c j (x.F.wave n w) := by
  have hwave : x.F.wave n (v + w) =ᵐ[volume] x.F.wave n v + x.F.wave n w :=
    (QG.Scalar.Laboratory.labelSectors x).wave_add n v w
  filter_upwards [hwave] with k hk
  funext a
  by_cases h : multiplier c j k a <;> simp [selectSector, hk, h]

private theorem selectSector_wave_smul (x : Realized c) (j n : ℕ) (z : ℂ) (v : x.H.E) :
    selectSector c j (x.F.wave n (z • v)) =ᵐ[volume] z • selectSector c j (x.F.wave n v) := by
  have hwave : x.F.wave n (z • v) =ᵐ[volume] z • x.F.wave n v :=
    (QG.Scalar.Laboratory.labelSectors x).wave_smul n z v
  filter_upwards [hwave] with k hk
  funext a
  by_cases h : multiplier c j k a <;> simp [selectSector, hk, h]

/-- The momentum and spin mask is realized by a bounded operator on the actual Fock space. -/
theorem exists_labelSelector (x : Realized c) (j : ℕ) :
    ∃ U : Op x.H, ∀ m v, ∀ᵐ k ∂volume, ∀ a,
      x.F.wave m (U v) k a = if ScalarModel.Lab.multiplier c j k a then x.F.wave m v k a else 0 := by
  let f (m : ℕ) (v : x.H.E) := selectSector c j (x.F.wave m v)
  have hValid (m : ℕ) (v : x.H.E) : SymmetricSector (f m v) :=
    selectSector_valid (x.F.valid m v)
  have hBound (m : ℕ) (v : x.H.E) :
      (sectorInner (f m v) (f m v)).re ≤ (1 : ℝ) ^ 2 * (sectorInner (x.F.wave m v) (x.F.wave m v)).re :=
    selectSector_bound (x.F.valid m v)
  refine ⟨assembleFockOperator x.F f hValid hBound (selectSector_wave_add x j)
    (selectSector_wave_smul x j) zero_le_one, fun m v => ?_⟩
  exact (assembleFockOperator_wave x.F f hValid hBound (selectSector_wave_add x j)
    (selectSector_wave_smul x j) zero_le_one m v).mono fun _ hk a => congrFun hk a

end QG.Scalar.Measurements.Laboratory
