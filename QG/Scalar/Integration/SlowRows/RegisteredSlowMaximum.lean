import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

/-! The occupied slow blocks at a fixed dyadic maximum leg energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Scattering
open Canonical.CellRegion
open Canonical.RadialDelay (Windows energy legEnergy)
open Scattering.RadialRegistration (base)
open private carrier_perm realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private delayEnergy_perm from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private occupiedProjection_wave from QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The slow event on each ordered occupation, with the upper edge of
the maximum-leg interval excluded. -/
def slowMaximum (c : Constants) (W : Windows) (Ec : ℝ) (j n : ℕ) : Set (Shell n) :=
  {k | carrier c W Ec k ∧
    (∃ i, (r j)⁻¹ ≤ legEnergy c (k i)) ∧
    (∀ i, legEnergy c (k i) < 2 / r j) ∧
    (n : ℝ) ≤ r j ^ (2 + 1/32 : ℝ) ∧
    energy c k ∈ Icc (r j * Real.exp (-(Real.log (r j) ^ (5/8 : ℝ))))
      (r j * Real.exp (Real.log (r j) ^ (5/8 : ℝ)))}

theorem slowMaximum_measurable (c : Constants) (W : Windows) (Ec : ℝ) (j n : ℕ) :
    MeasurableSet (slowMaximum c W Ec j n) := by
  have hleg (i : Fin n) : Measurable (fun k : Shell n => legEnergy c (k i)) :=
    (legEnergy_measurable c).comp (measurable_pi_apply i)
  have hlo : MeasurableSet {k : Shell n | ∃ i, (r j)⁻¹ ≤ legEnergy c (k i)} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (hleg i))
  have hhi : MeasurableSet {k : Shell n | ∀ i, legEnergy c (k i) < 2 / r j} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt (hleg i) measurable_const)
  exact (carrier_measurable c W Ec n).inter
    (hlo.inter (hhi.inter ((MeasurableSet.const _).inter
      (energy_measurable c n measurableSet_Icc))))

theorem slowMaximum_perm (c : Constants) (W : Windows) (Ec : ℝ) (j n : ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ slowMaximum c W Ec j n ↔ k ∈ slowMaximum c W Ec j n := by
  have hlo : (∃ i, (r j)⁻¹ ≤ legEnergy c ((k ∘ σ) i)) ↔
      ∃ i, (r j)⁻¹ ≤ legEnergy c (k i) := by
    refine ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, ?_⟩⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  have hhi : (∀ i, legEnergy c ((k ∘ σ) i) < 2 / r j) ↔
      ∀ i, legEnergy c (k i) < 2 / r j := by
    refine ⟨fun h i => ?_, fun h i => h (σ i)⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
  simp only [slowMaximum, mem_ofPred_eq, carrier_perm, delayEnergy_perm, hlo, hhi]

private theorem slowMaximum_disjoint_of_lt (c : Constants) (W : Windows) (Ec : ℝ)
    {j k : ℕ} (hjk : j < k) (n : ℕ) :
    Disjoint (slowMaximum c W Ec j n) (slowMaximum c W Ec k n) := by
  have hR : 2 * r j ≤ r k := by
    calc
      _ = r (j + 1) := by simp only [r, pow_succ, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hjk)
  have hj : 0 < r j := by unfold r; positivity
  have hk : 0 < r k := by unfold r; positivity
  have hgap : 2 / r k ≤ (r j)⁻¹ := by
    rw [← one_div]
    exact (div_le_div_iff₀ hk hj).2 (by simpa only [one_mul] using hR)
  apply Set.disjoint_left.mpr
  intro q hqj hqk
  obtain ⟨i, hi⟩ := hqj.2.1
  exact (not_lt_of_ge (hgap.trans hi)) (hqk.2.2.1 i)

theorem slowMaximum_disjoint (c : Constants) (W : Windows) (Ec : ℝ)
    {j k : ℕ} (hjk : j ≠ k) (n : ℕ) :
    Disjoint (slowMaximum c W Ec j n) (slowMaximum c W Ec k n) := by
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · exact slowMaximum_disjoint_of_lt c W Ec hjk n
  · exact (slowMaximum_disjoint_of_lt c W Ec hkj n).symm

/-- The physical projection onto the exact slow event at dyadic index j. -/
def slowProjection (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ) : Op completedHilbert :=
  shellSetProjection (base c) (slowMaximum c W Ec j) (slowMaximum_measurable c W Ec j)
    (slowMaximum_perm c W Ec j)

theorem slowProjection_project (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ) :
    Body.project (slowProjection c W Ec j) :=
  shellSetProjection_projection (base c) _ _ _

theorem slowProjection_wave (c : Constants) (W : Windows) (Ec : ℝ) (j n : ℕ)
    (v : completedHilbert.E) :
    (base c).F.wave n (slowProjection c W Ec j v) =ᵐ[volume]
      fun q => if q ∈ slowMaximum c W Ec j n then (base c).F.wave n v q else 0 :=
  shellSetProjection_wave (base c) _ _ _ n v

private theorem slowProjection_mul_of_subset (c : Constants) (W : Windows) (Ec : ℝ)
    (j : ℕ) (P : Op completedHilbert) (S : ∀ n, Set (Shell n))
    (hP : ∀ n (v : completedHilbert.E), ∀ᵐ q ∂volume,
      (base c).F.wave n (P v) q = if q ∈ S n then (base c).F.wave n v q else 0)
    (hS : ∀ n, slowMaximum c W Ec j n ⊆ S n) :
    P * slowProjection c W Ec j = slowProjection c W Ec j := by
  apply ContinuousLinearMap.ext
  intro v
  let U := slowProjection c W Ec j
  change P (U v) = U v
  apply wave_extensionality (base c).F
  intro n
  filter_upwards [hP n (U v), slowProjection_wave c W Ec j n v] with q hp hq
  rw [hp, hq]
  by_cases h : q ∈ slowMaximum c W Ec j n
  · simp only [hS n h, ite_true]
  · simp only [h, ite_false, ite_self]

theorem slowProjection_occupied (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ) :
    occupiedProjection c W Ec * slowProjection c W Ec j = slowProjection c W Ec j :=
  slowProjection_mul_of_subset c W Ec j _ (fun n => {q : Shell n | carrier c W Ec q})
    (occupiedProjection_wave c W Ec) (fun _ _ hq => hq.1)

theorem slowProjection_number (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ) :
    let N : Op completedHilbert := (base c).F.number.P (Iic (r j ^ (2 + 1/32 : ℝ)))
    N * slowProjection c W Ec j = slowProjection c W Ec j := by
  intro N
  let I := Iic (r j ^ (2 + 1/32 : ℝ))
  exact slowProjection_mul_of_subset c W Ec j N (fun n => {q : Shell n | (n : ℝ) ∈ I})
    ((base c).F.count I measurableSet_Iic) (fun _ _ hq => hq.2.2.2.1)

theorem slowProjection_energy (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ)
    (hEdge : r j ^ (31/32 : ℝ) ≤ r j * Real.exp (-(Real.log (r j) ^ (5/8 : ℝ)))) :
    let E : Op completedHilbert := (base c).F.energy.P (Ici (c.mass * r j ^ (31/32 : ℝ)))
    E * slowProjection c W Ec j = slowProjection c W Ec j := by
  intro E
  let I := Ici (c.mass * r j ^ (31/32 : ℝ))
  refine slowProjection_mul_of_subset c W Ec j E (fun n => {q : Shell n |
    (freeTotal c.hbar q).1 ∈ I}) ?_ ?_
  · intro n v
    have h := (base c).F.particles (Prod.fst ⁻¹' I) (measurable_fst measurableSet_Ici) n v
    rw [← (base c).F.totalEnergy I measurableSet_Ici] at h
    exact h
  · intro n q hq
    have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    have h : r j ^ (31/32 : ℝ) ≤ (freeTotal c.hbar q).1 / c.mass :=
      hEdge.trans hq.2.2.2.2.1
    change c.mass * r j ^ (31/32 : ℝ) ≤ (freeTotal c.hbar q).1
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp h

theorem slowProjection_orthogonal (c : Constants) (W : Windows) (Ec : ℝ)
    {j k : ℕ} (hjk : j ≠ k) :
    slowProjection c W Ec j * slowProjection c W Ec k = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let U := slowProjection c W Ec k
  change slowProjection c W Ec j (U v) = 0
  apply wave_extensionality (base c).F
  intro n
  have hZero : (base c).F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [realizedSectors, zero_smul] using
      (realizedSectors (base c)).wave_smul n 0 (0 : (base c).H.E)
  filter_upwards [slowProjection_wave c W Ec j n (U v),
    slowProjection_wave c W Ec k n v, hZero] with q hj hk hzero
  change (base c).F.wave n (slowProjection c W Ec j (U v)) q = (base c).F.wave n 0 q
  rw [hj, hk, hzero]
  by_cases h : q ∈ slowMaximum c W Ec j n
  · have hn : q ∉ slowMaximum c W Ec k n :=
      fun hq => Set.disjoint_left.mp (slowMaximum_disjoint c W Ec hjk n) h hq
    simp only [h, hn, ite_true, ite_false, Pi.zero_apply]
  · simp only [h, ite_false, Pi.zero_apply]


end QG.Scalar.Integration.RegisteredSplitting
