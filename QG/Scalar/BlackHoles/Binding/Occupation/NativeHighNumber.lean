import QG.Canonical.BlackHoles.Exterior
import QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
import QG.Scalar.Fields.Occupation.Rounding
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Soft reserve occupations in the kernel of the native clock projection. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Binding.NativeHighNumber

open private occupationList from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F) (D : Body.Reserve B.H)

private theorem exists_soft_reserve {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ∃ k, (M : ℝ) * D.δ k < b := by
  have hDecay (k : ℕ) : D.δ k ≤ D.δ 0 * (1 / 4 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        D.δ (k + 1) ≤ D.δ k / 4 := (D.small k).2.le
        _ ≤ (D.δ 0 * (1 / 4 : ℝ) ^ k) / 4 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = D.δ 0 * (1 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hLimit : Tendsto (fun k : ℕ => ((M : ℝ) * D.δ 0) * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul
        ((M : ℝ) * D.δ 0)
  obtain ⟨k, hk⟩ := (hLimit.eventually_lt_const hb).exists
  refine ⟨k, lt_of_le_of_lt ?_ hk⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hDecay k) (Nat.cast_nonneg M)

private def mode (k : ℕ) : Unit → Amp := fun _ => ReservedRegister.reservedMode D c k 0 0

private theorem mode_amplitude (k : ℕ) (i : Unit) : Amplitude (mode B D k i) :=
  ReservedRegister.reservedMode_amplitude D c k 0 0

private theorem mode_pair (k : ℕ) (i j : Unit) :
    pairAmp (mode B D k i) (mode B D k j) = if i = j then 1 else 0 := by
  have h : i = j := Subsingleton.elim _ _
  simpa only [mode, ite_eq_left h, ite_eq_left rfl] using ReservedRegister.reservedMode_orthonormal D c k 0 0 0

private def occupation (k M : ℕ) : x.H.E :=
  QG.Scalar.Microscopic.visitOccupationVector (QG.Scalar.Microscopic.visitSectors x) (mode B D k) (mode_amplitude B D k)
    (mode_pair B D k) (Finsupp.single () M)

private theorem occupation_inner_self (k M : ℕ) :
    ⟪occupation B D k M, occupation B D k M⟫_ℂ = 1 := by
  rw [occupation, QG.Scalar.Microscopic.visitOccupationVector_inner, ite_eq_left rfl]

private theorem occupation_support (k M d : ℕ) :
    ∀ᵐ p : Shell d ∂volume, ∀ σ, x.F.wave d (occupation B D k M) p σ ≠ 0 →
      d = M ∧ ∀ i, frequency c (p i) < D.δ k := by
  let a : Unit →₀ ℕ := Finsupp.single () M
  have hDegree : (occupationList a).length = M := by
    simp [a, occupationList, Finsupp.toMultiset_single]
  refine QG.Scalar.Microscopic.visitOccupationVector_support (QG.Scalar.Microscopic.visitSectors x) (mode B D k)
    (mode_amplitude B D k) (mode_pair B D k) a
    (fun l p _ => l = M ∧ ∀ i, frequency c (p i) < D.δ k) ?_ d
  intro p σ π h
  refine ⟨hDegree, fun i => ?_⟩
  have hi : ReservedRegister.reservedMode D c k 0 0 (p i) (σ i) ≠ 0 := by
    simpa only [mode, Equiv.apply_symm_apply] using h (π.symm i)
  exact ((D.profiles k 0).2.1 (ReservedRegister.reservedMode_support D c k 0 0 _ _ hi).1).2

private theorem inner_eq_zero_of_disjoint_waves {u v : x.H.E}
    (h : ∀ d, ∀ᵐ p : Shell d ∂volume, ∀ σ,
      x.F.wave d u p σ ≠ 0 → x.F.wave d v p σ ≠ 0 → False) :
    ⟪u, v⟫_ℂ = 0 := by
  apply (x.F.inner u v).unique
  refine (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0).congr_fun fun d => ?_
  unfold sectorInner
  apply integral_eq_zero_of_ae
  filter_upwards [h d] with p hp
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hu : x.F.wave d u p σ = 0
  · simp [hu]
  · have hv : x.F.wave d v p σ = 0 := not_not.mp (hp σ hu)
    simp [hv]

private theorem occupation_clock_zero (k M : ℕ)
    (hk : (M : ℝ) * D.δ k < B.clock.data.guard.base) :
    B.clock.data.P (occupation B D k M) = 0 := by
  apply ext_inner_left ℂ
  intro u
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
    B.clock.data.projected.1.adjoint_eq]
  apply inner_eq_zero_of_disjoint_waves
  intro d
  filter_upwards [B.clock.data.projected.2.2.2.2 u d, B.clock.data.guard.region.2.2 u d,
    occupation_support B D k M d] with p hP hGuard hOcc σ hu hv
  obtain ⟨hd, hLeg⟩ := hOcc σ hv
  have hA : Guard.A c p < B.clock.data.guard.base := by
    calc
      Guard.A c p ≤ ∑ _i : Fin d, D.δ k := by
        unfold Guard.A sumEnergy
        apply Finset.sum_le_sum
        intro i _
        have hf : 0 ≤ frequency c (p i) := by unfold frequency Constants.length; positivity
        exact (Fields.rounded_bounds hf).2.1.trans (hLeg i).le
      _ = (M : ℝ) * D.δ k := by simp [hd, nsmul_eq_mul]
      _ < B.clock.data.guard.base := hk
  have hSharp : ¬ Guard.sharp c B.clock.s B.clock.data.guard.base J p :=
    fun h => (not_le_of_gt hA) h.1
  apply hu
  rw [hP, hGuard, ite_eq_right hSharp, ite_self]
  rfl

private theorem occupation_number_fixed (k M : ℕ) :
    x.F.number.P {(M : ℝ)} (occupation B D k M) = occupation B D k M := by
  apply Scattering.wave_extensionality x.F
  intro d
  filter_upwards [x.F.count {(M : ℝ)} (measurableSet_singleton _) d (occupation B D k M),
    occupation_support B D k M d] with p hCount hOcc
  rw [hCount]
  by_cases hd : d = M
  · simp [hd]
  · rw [ite_eq_right (show (d : ℝ) ∉ ({(M : ℝ)} : Set ℝ) by simpa using hd)]
    funext σ
    exact (not_not.mp (fun h => hd (hOcc σ h).1)).symm

/-- Arbitrarily high consecutive number eigenvectors lie in the native clock kernel. -/
theorem nativeHighNumber (D : Body.Reserve B.H) :
    ∀ N : ℕ, ∃ e : ℕ → x.H.E, Orthonormal ℂ e ∧
      ∀ n, B.clock.data.P (e n) = 0 ∧
        x.F.number.P {((N + n + 1 : ℕ) : ℝ)} (e n) = e n := by
  have hBase : 0 < B.clock.data.guard.base :=
    lt_of_lt_of_le (by unfold r; positivity) B.clock.data.guard.high.2.1
  intro N
  let k (n : ℕ) := (exists_soft_reserve B D hBase (N + n + 1)).choose
  let e (n : ℕ) := occupation B D (k n) (N + n + 1)
  refine ⟨e, ?_, fun n => ⟨?_, occupation_number_fixed B D (k n) (N + n + 1)⟩⟩
  · apply orthonormal_iff_ite.mpr
    intro n m
    by_cases h : n = m
    · subst m
      rw [ite_eq_left rfl]
      exact occupation_inner_self B D (k n) (N + n + 1)
    · rw [ite_eq_right h]
      apply inner_eq_zero_of_disjoint_waves
      intro d
      filter_upwards [occupation_support B D (k n) (N + n + 1) d,
        occupation_support B D (k m) (N + m + 1) d] with p hn hm σ hv hu
      have hdn := (hn σ hv).1
      have hdm := (hm σ hu).1
      exact h (by omega)
  · exact occupation_clock_zero B D (k n) (N + n + 1)
      (exists_soft_reserve B D hBase (N + n + 1)).choose_spec

end QG.Scalar.Binding.NativeHighNumber
