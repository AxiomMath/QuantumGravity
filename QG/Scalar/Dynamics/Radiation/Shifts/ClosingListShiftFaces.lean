import QG.Scalar.Dynamics.Radiation.Shifts.ShiftRows

/-! Exact retained extraction and ordinary lowering from the multiplier supports. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation
namespace ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private seed_add_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep

variable {c : Constants} (R : ShiftRows c)

def Selected (R : ShiftRows c) (i : ResponseRetainedRow) {n : ℕ}
    (k : Shell n) (σ : Spins n) : Prop :=
  (responseRetainedObservable c R.C R.R₀ R.patch).value k σ ∈
    responseRetainedEvent R.top R.order i

def Face (R : ShiftRows c) (B : ℝ) (j n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  let D := (freeTotal c.hbar k).1
  r j ≤ B*(1+D) ∧ ((R.low n k σ ∧ D ≤ B*r j) ∨
    ∃ i, R.Selected i k σ ∧ r j ≤ B*r i.2.1 ∧ r i.2.1 ≤ B*r j)

def Faces (R : ShiftRows c) (X : Unitary completedHilbert completedHilbert) : Prop :=
  ∃ B ≥ (1:ℝ), ∃ F : ℕ → Op completedHilbert,
    (∀ v w, HasSum (fun j => ⟪F j v,w⟫_ℂ) ⟪X v - v,w⟫_ℂ) ∧
    (∀ j v, Supported (base c) v (fun n k σ => ¬ R.Face B j n k σ) → F j v = 0) ∧
    (∀ j v, Supported (base c) (F j v) (R.Face B j))

theorem selected_test {i : ResponseRetainedRow} {n : ℕ} {k : Shell n} {σ : Spins n}
    (h : R.Selected i k σ) : R.top < (freeTotal c.hbar k).1 ∧
      responseRetainedTest c R.C R.R₀ R.patch i k σ :=
  responseRetainedEvent_test R.top R.order i h

private theorem selected_unique {i j : ResponseRetainedRow} {n : ℕ} {k : Shell n}
    {σ : Spins n} (hi : R.Selected i k σ) (hj : R.Selected j k σ) : i = j := by
  by_contra h
  exact Set.disjoint_left.mp (responseRetainedEvent_apart R.top R.order h) hi hj

theorem priced_iff_supported {A : ℝ} {v : completedHilbert.E} :
    R.Priced A v ↔ Supported (base c) v (fun _ k σ => ∀ i, R.Selected i k σ → r i.2.1 ≤ A) := by
  let obs := responseRetainedObservable c R.C R.R₀ R.patch
  have hZero (i : ResponseRetainedRow) : R.col v i = 0 ↔
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, R.Selected i k σ → completedSectors.wave n v k σ = 0 :=
    obs.event_zero_iff completedSectors (responseRetainedEvent_measurable R.top R.order i) v
  constructor
  · intro h n
    have hRow (i : ResponseRetainedRow) : ∀ᵐ k ∂volume, ∀ σ, R.Selected i k σ →
        completedSectors.wave n v k σ ≠ 0 → r i.2.1 ≤ A := by
      by_cases hcap : r i.2.1 ≤ A
      · exact Eventually.of_forall fun _ _ _ _ => hcap
      · have hz : R.col v i = 0 := not_ne_iff.mp fun hn => hcap (h i hn)
        filter_upwards [(hZero i).mp hz n] with k hk σ hs hn
        exact (hn (hk σ hs)).elim
    filter_upwards [ae_all_iff.mpr hRow] with k hk σ hσ i hi
    exact hk i σ hi hσ
  · intro h i hi
    by_contra hcap
    apply hi
    apply (hZero i).mpr
    intro n
    filter_upwards [h n] with k hk σ hs
    exact not_ne_iff.mp fun hn => hcap (hk σ hn i hs)

variable {R}

private theorem face_energy_read {I : Set ℝ} (hI : MeasurableSet I)
    (v : completedHilbert.E) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ, (base c).F.wave n ((base c).F.energy.P I v) k σ =
      if (freeTotal c.hbar k).1 ∈ I then (base c).F.wave n v k σ else 0 := by
  filter_upwards [shell_impulse_total_mask (x := base c) hI v n] with k hk σ
  rw [hk, shell_impulse_physical_energy c k]
  split_ifs <;> rfl

/-- The full difference is split by the ordinary cap after all its
components have been summed. The two norm estimates are independent of
the decomposition of that difference. -/
theorem change_of_support {X : Unitary completedHilbert completedHilbert}
    {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ {A : ℝ}, 1 ≤ A → ∀ v, ShiftCap c A v ∨ R.Clear A v →
      Supported (base c) (X v - v) (fun _ k σ => (freeTotal c.hbar k).1 ≤ K*A ∨
        ∃ i, R.Selected i k σ ∧ r i.2.1 ≤ K*A)) : R.Change X := by
  refine ⟨K,hK,?_⟩
  intro A hA v hv
  let w := X v - v
  have hwSupport := h hA v hv
  let E := (base c).F.energy
  let u := E.P (Iic (K*A)) w
  let z := E.P (Ioi (K*A)) w
  have hzSupport : Supported (base c) z (fun _ k σ =>
      ∃ i, R.Selected i k σ ∧ r i.2.1 ≤ K*A) := by
    intro n
    filter_upwards [face_energy_read (c := c) (measurableSet_Ioi (a := K*A)) w n,
      hwSupport n] with k hRead hSupport σ hNZ
    by_cases hHigh : K*A < (freeTotal c.hbar k).1
    · have hOrig : (base c).F.wave n w k σ ≠ 0 := by
        rwa [show (base c).F.wave n z k σ = (base c).F.wave n w k σ from
          (hRead σ).trans (ite_eq_left hHigh)] at hNZ
      exact (hSupport σ hOrig).resolve_left (not_le.mpr hHigh)
    · exact (hNZ ((hRead σ).trans (ite_eq_right hHigh))).elim
  have hzPrice : R.Priced (K*A) z := (R.priced_iff_supported).mpr (by
    intro n
    filter_upwards [hzSupport n] with k hk σ hNZ i hi
    obtain ⟨l, hl, hp⟩ := hk σ hNZ
    rwa [R.selected_unique hi hl])
  have hzTop : E.P (Ioi R.top) z = z := by
    apply wave_extensionality (base c).F
    intro n
    filter_upwards [face_energy_read (c := c) (measurableSet_Ioi (a := R.top)) z n,
      hzSupport n] with k hRead hk
    funext σ
    rw [hRead]
    split_ifs with hAbove
    · rfl
    · symm
      by_contra hNZ
      obtain ⟨i, hi, _⟩ := hk σ hNZ
      exact hAbove (R.selected_test hi).1
  have hzSum := (responseRetained_coverage_iff (x := base c) completedSectors R.C R.R₀
    R.patch R.top R.order rfl z).mpr (by
    intro n
    filter_upwards [hzSupport n] with k hk σ _ hFail
    by_contra hNZ
    obtain ⟨i, hi, _⟩ := hk σ hNZ
    exact hFail i (R.selected_test hi).2)
  change HasSum (R.col z) (E.P (Ioi R.top) z) at hzSum
  rw [hzTop] at hzSum
  have hSplit := outer_projection_compl E (measurableSet_Iic (a := K*A)) w
  rw [compl_Iic] at hSplit
  have hu : ShiftCap c (K*A) u := by
    change (E.P (Iic (K*A)) * E.P (Iic (K*A))) w = u
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hwNorm : ‖w‖ ≤ 2*‖v‖ := by
    dsimp only [w]
    simpa only [X.norm_map, two_mul] using norm_sub_le (X v) v
  refine ⟨u, z, hSplit.symm, hu, R.retained_of_sum hzPrice hzSum, ?_, ?_⟩
  · exact ((fromSpectral E).contract measurableSet_Iic w).trans hwNorm
  · exact ((fromSpectral E).contract measurableSet_Ioi w).trans hwNorm

theorem Faces.change {X : Unitary completedHilbert completedHilbert}
    (h : R.Faces X) : R.Change X := by
  obtain ⟨B, hB, F, hSum, hKill, hFaces⟩ := h
  have hB₀ := zero_le_one.trans hB
  let K := 2*B^2
  have hK : 1 ≤ K := (one_le_pow₀ hB).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine change_of_support hK ?_
  intro A hA v hv
  have hA₀ := zero_le_one.trans hA
  let w := X v - v
  have hLoc (j : ℕ) (hj : 2*B*A < r j) : F j v = 0 := by
    apply hKill
    rcases hv with hCap | hClear
    · intro n
      have hRead := face_energy_read (c := c) (measurableSet_Iic (a := A)) v n
      unfold ShiftCap at hCap
      rw [hCap] at hRead
      filter_upwards [hRead] with k hk σ hNZ hFace
      have hE : (freeTotal c.hbar k).1 ≤ A := by
        by_contra hE
        exact hNZ ((hk σ).trans (ite_eq_right hE))
      have hInput : B*(1+(freeTotal c.hbar k).1) ≤ 2*B*A :=
        (mul_le_mul_of_nonneg_left (show 1+(freeTotal c.hbar k).1 ≤ 2*A by linarith)
          hB₀).trans_eq (by ring)
      exact (not_lt_of_ge (hFace.1.trans hInput)) hj
    · have hPriced := (R.priced_iff_supported).mp hClear.2
      intro n
      filter_upwards [hClear.1 n, hPriced n] with k hLow hPrice σ hNZ hFace
      rcases hFace.2 with h | ⟨i, hi, hjI, _⟩
      · exact hLow σ hNZ h.1
      · have hInput := (mul_le_mul_of_nonneg_left (hPrice σ hNZ i hi) hB₀).trans
          (le_mul_of_one_le_left (mul_nonneg hB₀ hA₀) (by norm_num : (1:ℝ) ≤ 2))
        exact (not_lt_of_ge (hjI.trans (hInput.trans_eq (by ring)))) hj
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2*B*A) (by norm_num : (1:ℝ) < 2)
  have hw : ∑ j ∈ Finset.range J, F j v = w := by
    apply ext_inner_right ℂ
    intro u
    rw [sum_inner]
    refine (hasSum_sum_of_ne_finset_zero (fun j hj => ?_)).unique (hSum v u)
    have hj' : 2*B*A < r j := hJ.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_lt
      (fun h => hj (Finset.mem_range.mpr h))))
    rw [hLoc j hj', inner_zero_left]
  have hwSupport : Supported (base c) w (fun _ k σ => (freeTotal c.hbar k).1 ≤ K*A ∨
      ∃ i, R.Selected i k σ ∧ r i.2.1 ≤ K*A) := by
    have hEach (j : ℕ) : Supported (base c) (F j v) (fun _ k σ =>
        (freeTotal c.hbar k).1 ≤ K*A ∨ ∃ i, R.Selected i k σ ∧ r i.2.1 ≤ K*A) := by
      by_cases hj : 2*B*A < r j
      · rw [hLoc j hj]
        intro n
        filter_upwards [wave_zero completedSectors n] with k hk σ hNZ
        exact (hNZ (congrFun hk σ)).elim
      · have hj' := le_of_not_gt hj
        have hOut : B*r j ≤ K*A :=
          (mul_le_mul_of_nonneg_left hj' hB₀).trans_eq (by dsimp only [K]; ring)
        intro n
        filter_upwards [hFaces j v n] with k hk σ hNZ
        rcases (hk σ hNZ).2 with ⟨_, hEnergy⟩ | ⟨i, hi, _, hPrice⟩
        · exact Or.inl (hEnergy.trans hOut)
        · exact Or.inr ⟨i, hi, hPrice.trans hOut⟩
    rw [← hw]
    generalize Finset.range J = I
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      intro n
      filter_upwards [wave_zero completedSectors n] with k hk σ hNZ
      exact (hNZ (congrFun hk σ)).elim
    | @insert i I hmem ih =>
      rw [Finset.sum_insert hmem]
      exact seed_add_support (hEach i) ih
  exact hwSupport

end ShiftRows
end QG.Scalar.Dynamics.Radiation
