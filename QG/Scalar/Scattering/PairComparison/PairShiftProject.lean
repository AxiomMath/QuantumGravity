import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Canonical.HardShift
import QG.ScalarModel.CollisionLaw

/-! The Bose-symmetric tensor-count projection used before taking a scalar pair slice. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Canonical Canonical.HardShift

open private fieldSectorCoordinates from QG.Scalar.Scattering.Transport.FieldSectorPhase

variable {c : Constants} {n : ℕ}

private def spinTensorCount {m : ℕ} (s : Spins m) : ℕ :=
  ∑ j, if s j = sc then 0 else 1

private theorem spinTensorCount_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Spins m) :
    spinTensorCount (s ∘ σ) = spinTensorCount s :=
  Equiv.sum_comp σ (fun j => if s j = sc then 0 else 1)

private theorem spinTensorCount_update {m : ℕ} (s : Spins m) (j : Fin m) (a d : Axis) :
    spinTensorCount (Function.update s j (tt a d)) =
      spinTensorCount (Function.update s j (tt 0 0)) := by
  unfold spinTensorCount
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [tt, sc]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

private def spinTensorMask {m : ℕ} (count : ℕ) (f : Sector m) : Sector m :=
  fun q s => if spinTensorCount s = count then f q s else 0

private theorem spinTensorMask_valid {m : ℕ} (count : ℕ) {f : Sector m}
    (hf : SymmetricSector f) : SymmetricSector (spinTensorMask count f) := by
  refine ⟨fun s => ?_, fun σ => ?_, ?_⟩
  · by_cases hs : spinTensorCount s = count
    · simpa only [spinTensorMask, ite_eq_left hs] using hf.1 s
    · simpa only [spinTensorMask, ite_eq_right hs] using
        (MemLp.zero' : MemLp (0 : Shell m → ℂ) 2 volume)
  · filter_upwards [hf.2.1 σ] with q hq s
    simp only [spinTensorMask, spinTensorCount_perm, hq s]
  · filter_upwards [hf.2.2] with q hq s j
    by_cases hs : spinTensorCount (Function.update s j (tt 0 0)) = count
    · simpa only [Screen, spinTensorMask, spinTensorCount_update, ite_eq_left hs] using hq s j
    · simp [Screen, spinTensorMask, spinTensorCount_update, hs]

private def pairShiftSpinBlock (b : Spins n) (s : Spins (2+n)) :
    Fields.SpinWave (2+n) →L[ℂ] Fields.SpinWave (2+n) :=
  if spinTensorCount s = spinTensorCount b then 1 else 0

/-- Keep occupation `2 + n` and the tensor count of the fixed spectator spin. -/
def pairShiftProject (x : Realized c) (b : Spins n) : Op x.H :=
  Fields.shellBlock (fieldSectorCoordinates x) (pairShiftSpinBlock b)

private theorem pairShiftProject_wave (x : Realized c) (b : Spins n) (v : x.H.E) :
    (x.F.wave (2+n) (pairShiftProject x b v) =ᵐ[volume]
      spinTensorMask (spinTensorCount b) (x.F.wave (2+n) v)) ∧
      ∀ m, m ≠ 2+n → x.F.wave m (pairShiftProject x b v) =ᵐ[volume] 0 := by
  refine Fields.shellBlock_action (fieldSectorCoordinates x) (pairShiftSpinBlock b) v
    (spinTensorMask_valid _ (x.F.valid (2+n) v)) ?_
  intro s
  by_cases hs : spinTensorCount s = spinTensorCount b
  · simp only [pairShiftSpinBlock, spinTensorMask, ite_eq_left hs, one_apply_eq_self]
    exact Fields.spinCoord_ae (fieldSectorCoordinates x) v s
  · simp only [pairShiftSpinBlock, spinTensorMask, ite_eq_right hs, zero_apply]
    exact Lp.coeFn_zero ℂ 2 volume

theorem pairShiftProject_star (x : Realized c) (b : Spins n) :
    IsStarProjection (pairShiftProject x b) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change pairShiftProject x b (pairShiftProject x b v) = pairShiftProject x b v
    apply wave_extensionality x.F
    intro m
    by_cases hm : m = 2+n
    · subst m
      filter_upwards [(pairShiftProject_wave x b (pairShiftProject x b v)).1,
        (pairShiftProject_wave x b v).1] with q hleft hright
      rw [hleft]
      funext s
      have hs := congrFun hright s
      simp only [spinTensorMask] at hs ⊢
      rw [hs]
      split_ifs <;> rfl
    · exact ((pairShiftProject_wave x b _).2 m hm).trans
        ((pairShiftProject_wave x b _).2 m hm).symm
  · apply ContinuousLinearMap.IsPositive.isSelfAdjoint
    refine Fields.shellBlock_positive _ _ fun s => ?_
    unfold pairShiftSpinBlock
    split_ifs
    · exact ContinuousLinearMap.isPositive_one
    · exact ContinuousLinearMap.isPositive_zero

private theorem pairShiftProject_commute (x : Realized c) (b : Spins n) (A : Op x.H)
    (hA : ∀ m, ∃ a : Shell m → ℂ, ∀ v,
      x.F.wave m (A v) =ᵐ[volume] fun q => a q • x.F.wave m v q) (v : x.H.E) :
    pairShiftProject x b (A v) = A (pairShiftProject x b v) := by
  apply wave_extensionality x.F
  intro m
  obtain ⟨a, ha⟩ := hA m
  by_cases hm : m = 2+n
  · subst m
    filter_upwards [(pairShiftProject_wave x b (A v)).1,
      (pairShiftProject_wave x b v).1, ha v, ha (pairShiftProject x b v)]
      with q hleft hproject hphase hright
    rw [hleft, hright, hproject]
    funext s
    simp only [spinTensorMask, Pi.smul_apply]
    rw [show x.F.wave (2+n) (A v) q = a q • x.F.wave (2+n) v q from hphase]
    split_ifs <;> simp
  · filter_upwards [(pairShiftProject_wave x b (A v)).2 m hm,
      (pairShiftProject_wave x b v).2 m hm, ha (pairShiftProject x b v)]
      with q hleft hproject hright
    simp only [hleft, hright, hproject, Pi.zero_apply, smul_zero]

theorem pairShiftProject_free (x : Realized c) (b : Spins n) (t : ℝ) (v : x.H.E) :
    pairShiftProject x b (x.F.free t v) = x.F.free t (pairShiftProject x b v) := by
  apply pairShiftProject_commute x b (x.F.free t : Op x.H)
  intro m
  exact ⟨fun q => forward c.hbar t (freeTotal c.hbar q).1,
    fun w => fock_energy_bounded_wave x.F (forwardBB c.hbar t) m w⟩

theorem pairShiftProject_count (x : Realized c) (b : Spins n) (v : x.H.E) :
    x.F.number.P {((2+n : ℕ) : ℝ)} (pairShiftProject x b v) = pairShiftProject x b v := by
  apply wave_extensionality x.F
  intro m
  have hc := x.F.count {((2+n : ℕ) : ℝ)} (measurableSet_singleton _) m (pairShiftProject x b v)
  by_cases hm : m = 2+n
  · subst m
    filter_upwards [hc] with q hq
    simpa only [Set.mem_singleton_iff, ite_true] using hq
  · have hz : (m : ℝ) ≠ ((2+n : ℕ) : ℝ) := by exact_mod_cast hm
    filter_upwards [hc, (pairShiftProject_wave x b v).2 m hm] with q hq hzero
    simp only [hq, hzero, Set.mem_singleton_iff, ite_eq_right hz, Pi.zero_apply]

theorem pairShiftProject_cut (x : Realized c) (b : Spins n) (B : ℝ) (N : ℕ) (v : x.H.E) :
    pairShiftProject x b (LowerClock.cut x B N v) =
      LowerClock.cut x B N (pairShiftProject x b v) := by
  apply pairShiftProject_commute
  intro m
  refine ⟨fun q => if m ∈ Finset.Icc 2 N ∧ (freeTotal c.hbar q).1 ∈
    LowerClock.energySlice c B m then 1 else 0, fun w => ?_⟩
  filter_upwards [LowerClock.cut_wave x B N m w] with q hq
  rw [hq]
  split_ifs <;> simp

theorem pairShiftProject_field (x : Realized c) (b : Spins n) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (pairShiftProject x b) := by
  apply FieldAction.families
  intro k e v
  have heq : (fun t => pairShiftProject x b (e.family x v t)) =
      e.family x (pairShiftProject x b v) := by
    funext t
    apply pairShiftProject_commute x b (fieldSectorPhase x e.measurable t)
    intro m
    by_cases hm : m = k
    · subst m
      exact ⟨fun q => cis (-(t / c.hbar) * e.value q),
        fun w => (fieldSectorPhase_wave x e.measurable e.symm t w).1⟩
    · refine ⟨fun _ => 0, fun w => ?_⟩
      filter_upwards [e.other x w t hm] with q hq
      exact hq.trans (zero_smul ℂ _).symm
  rw [heq]
  exact fieldClose_base out (e.mem x (pairShiftProject x b v))

private theorem spinTensorCount_append {m : ℕ} (s : Spins m) (b : Spins n) :
    spinTensorCount (Fin.append s b) = spinTensorCount s + spinTensorCount b := by
  simp only [spinTensorCount, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem spinTensorCount_eq_zero {m : ℕ} (s : Spins m) :
    spinTensorCount s = 0 ↔ allScalar s := by
  classical
  rw [spinTensorCount, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [allScalar]

/-- At any fixed spectator spin, only the all-scalar active pair survives. -/
theorem pairShiftProject_spectator (x : Realized c) (b : Spins n) (v : x.H.E) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := 2) x (pairShiftProject x b v) k b =ᵐ[sectorMeasure 2]
      fun q s => if allScalar s then spectator x v k b q s else 0 := by
  let wave (w : x.H.E) := x.F.wave (2+n) w
  have hp : ∀ᵐ z : Shell 2 × Shell n ∂(volume : Measure (Shell 2)).prod volume,
      wave (pairShiftProject x b v) (Fin.append z.1 z.2) =
        spinTensorMask (spinTensorCount b) (wave v) (Fin.append z.1 z.2) :=
    (fin_append_volume_preserving (V := Space3) 2 n).quasiMeasurePreserving.ae
      (pairShiftProject_wave x b v).1
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell 2 → Shell 2 × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell 2)).prod volume) :=
    Measure.measurePreserving_swap
  filter_upwards [Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hp)] with k hk
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2))
    (inv_ne_zero c.quantum.ne')).ae hk] with q hq
  funext s
  change (jac c q : ℂ) * wave (pairShiftProject x b v) (Fin.append (c.hbar⁻¹ • q) k)
      (Fin.append s b) = if allScalar s then
        (jac c q : ℂ) * wave v (Fin.append (c.hbar⁻¹ • q) k) (Fin.append s b) else 0
  rw [show wave (pairShiftProject x b v) (Fin.append (c.hbar⁻¹ • q) k) =
    spinTensorMask (spinTensorCount b) (wave v) (Fin.append (c.hbar⁻¹ • q) k) from hq]
  simp only [spinTensorMask, spinTensorCount_append, Nat.add_eq_right, spinTensorCount_eq_zero]
  split_ifs <;> simp

end QG.Scalar.Scattering
