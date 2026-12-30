import QG.Scalar.Fields.Newton.Profiles.NewtonColourLocalMiddle

/-! An explicit finite prefix for the middle colour difference. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_count middle_energy middle_project)
open Scattering.RadialRegistration (base)
open private radialDyad_pos radialDyad_one_le radialDyad_tendsto
  from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private theorem broad_middle_sum_prefix (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (j k : ℕ) (S : ℕ → Op completedHilbert) (K A : ℕ → ℕ → Op completedHilbert)
    (common : ℕ → ℕ → Prop) (localKeep : ℕ → Prop)
    [∀ t, DecidablePred (common t)] [DecidablePred localKeep] :
    let M := middle c visible stage j
    let I := Finset.Icc (j - 7) (j + 4)
    let P (t : ℕ) := outerVisibleCarrierProjection completedSectors c visible t stage
    let Q : Op completedHilbert := (base c).F.energy.P (Iic (c.mass * (16 * r j)))
    let N (m : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
    let a (i : ℕ) := if localKeep i then S i else 0
    let b (t i : ℕ) := if common t i then S i else 0
    (∀ m, HasSum (fun i => if localKeep i then S i * N m else 0) (Q * A m j * Q)) →
    (∀ t ∈ I, ∀ m, HasSum (fun i => if common t i then S i * N m else 0) (Q * K m t * Q)) →
    (∀ i ≥ k, (∀ t ∈ I, common t i ↔ localKeep i) ∧
      M * S i * M = M * (∑ t ∈ I, P t * S i * P t) * M) →
    ∀ m (v : completedHilbert.E), finiteCount (base c) m v →
      middleRow c visible stage K A j m v =
        (M * ((∑ i ∈ Finset.range k, a i) -
          ∑ t ∈ I, P t * (∑ i ∈ Finset.range k, b t i) * P t) * M) v := by
  intro M I P Q N a b hRaw hCommon hLate m v hv
  let F (i : ℕ) := a i - ∑ t ∈ I, P t * b t i * P t
  have hQM : Q * M = M := ContinuousLinearMap.ext (middle_energy c visible stage j)
  have hMQ : M * Q = M := by
    have hM : IsSelfAdjoint M := (middle_project c visible stage j).1
    have hQ : IsSelfAdjoint Q := (base c).F.energy.symm _ measurableSet_Iic
    simpa only [star_mul, hM.star_eq, hQ.star_eq] using congrArg star hQM
  have hRawSandwich : M * (Q * A m j * Q) * M = M * A m j * M := by
    calc
      _ = (M * Q) * A m j * (Q * M) := by simp only [mul_assoc]
      _ = _ := by rw [hMQ, hQM]
  have hRawSum : HasSum (fun i => M * a i * (N m * M)) (M * A m j * M) := by
    have h := ((hRaw m).mul_left M).mul_right M
    rw [hRawSandwich] at h
    simpa only [a, ite_mul, zero_mul, mul_assoc] using h
  have hCommonSum (t : ℕ) (ht : t ∈ I) :
      HasSum (fun i => M * (P t * b t i * P t) * (N m * M))
        (M * (P t * K m t * P t) * M) := by
    have hPQ : P t * Q = Q * P t :=
      (visible_energy_cut c visible t stage measurableSet_Iic).eq
    have hLeft : (M * P t) * Q = M * P t := by
      rw [mul_assoc, hPQ, ← mul_assoc, hMQ]
    have hRight : Q * (P t * M) = P t * M := by
      rw [← mul_assoc, ← hPQ, mul_assoc, hQM]
    have hSandwich : (M * P t) * (Q * K m t * Q) * (P t * M) =
        M * (P t * K m t * P t) * M := by
      calc
        _ = ((M * P t) * Q) * K m t * (Q * (P t * M)) := by simp only [mul_assoc]
        _ = _ := by
          rw [hLeft, hRight]
          simp only [mul_assoc]
    have hNP : N m * P t = P t * N m := (visible_number_cut c visible t stage m).eq.symm
    have h := ((hCommon t ht m).mul_left (M * P t)).mul_right (P t * M)
    rw [hSandwich] at h
    refine h.congr_fun fun i => ?_
    have hTerm : (if common t i then S i * N m else 0) = b t i * N m := by
      simp only [b, ite_mul, zero_mul]
    rw [hTerm]
    simp only [mul_assoc, show N m * (P t * M) = P t * (N m * M) by
      rw [← mul_assoc, hNP, mul_assoc]]
  have hAll : HasSum (fun i => M * F i * (N m * M)) (middleRow c visible stage K A j m) := by
    simpa only [F, middleRow, visibleSum, M, P, I, Finset.mul_sum, Finset.sum_mul,
      mul_sub, sub_mul] using hRawSum.sub (hasSum_sum hCommonSum)
  have hCount : N m (M v) = M v := middle_count c visible stage j hv
  have hPoint : HasSum (fun i => (M * F i * M) v) (middleRow c visible stage K A j m v) := by
    have h := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum hAll
    refine h.congr_fun fun i => ?_
    simp only [ContinuousLinearMap.apply_apply, mul_apply_eq_comp, hCount]
  have hZero (i : ℕ) (hi : k ≤ i) : M * F i * M = 0 := by
    obtain ⟨hKeep, hDiagonal⟩ := hLate i hi
    have hSame (t : ℕ) (ht : t ∈ I) : b t i = a i := by simp only [a, b, hKeep t ht]
    have hSum : (∑ t ∈ I, P t * b t i * P t) = ∑ t ∈ I, P t * a i * P t :=
      Finset.sum_congr rfl fun t ht => by rw [hSame t ht]
    dsimp only [F]
    rw [hSum]
    by_cases h : localKeep i
    · simp only [a, ite_eq_left h, mul_sub, sub_mul, hDiagonal, sub_self]
    · simp only [a, ite_eq_right h, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  have hFinite : middleRow c visible stage K A j m v = ∑ i ∈ Finset.range k, (M * F i * M) v :=
    hPoint.unique (hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [hZero i (by simpa only [Finset.mem_range, not_lt] using hi), zero_apply])
  have hPrefix : (∑ i ∈ Finset.range k, M * F i * M) =
      M * ((∑ i ∈ Finset.range k, a i) -
        ∑ t ∈ I, P t * (∑ i ∈ Finset.range k, b t i) * P t) * M := by
    simp only [F, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.range k) (t := I)]
  rw [hFinite, ← sum_apply, hPrefix]

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert}

private theorem broad_middle_diagonal_at (hU : NewtonColourWindows C R ρ w U)
    (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) (hFirst : visible + 7 ≤ j)
    (hSelect : ∀ v : completedHilbert.E,
      let z := middle c visible stage j v
      ∑ t ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible t stage z = z)
    {D : ℝ} (hD : 0 ≤ D) (i : ℕ)
    (hi : c.length * 6 * r (j + 4) ^ 4 < r (w.d + i)) :
    let M := middle c visible stage j
    let I := Finset.Icc (j - 7) (j + 4)
    let P (t : ℕ) := outerVisibleCarrierProjection completedSectors c visible t stage
    let S := w.datedShell completedSectors (U D)
    M * S i * M = M * (∑ t ∈ I, P t * S i * P t) * M := by
  intro M I P S
  let s := r (w.d + i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hs : 0 < s := radialDyad_pos (w.d + i)
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hUpper : c.length * (6 / s) < (r (j + 4) ^ 4)⁻¹ := by
    rw [← mul_div_assoc, inv_eq_one_div,
      div_lt_div_iff₀ hs (pow_pos (radialDyad_pos (j + 4)) 4), one_mul]
    exact hi
  apply newton_colour_diagonal c visible stage j (S i) hFirst hSelect
  intro t ht
  have hPow : r t ^ 4 ≤ r (j + 4) ^ 4 :=
    pow_le_pow_left₀ (radialDyad_pos t).le
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp ht).2) 4
  have hCut : (r (j + 4) ^ 4)⁻¹ ≤ (r t ^ 4)⁻¹ := inv_anti₀ (pow_pos (radialDyad_pos t) 4) hPow
  exact newton_colour_spectator_energy C c R ρ hs hℓ (w.I i) (w.meets i) completedSectors
    (w.cap i) (w.F i) D (w.C₁ / s) (w.C₂ / s ^ 2) (U D i) (hU D hD i)
    (r t ^ 4)⁻¹ (fun _ hk => (mul_le_mul_of_nonneg_left hk.2 (Real.sqrt_nonneg _)).trans_lt
      (hUpper.trans_le hCut)) measurableSet_Ici

/-- For sufficiently large dyads, the first `21*j` shells give the entire
middle difference simultaneously on every finite count sector. -/
theorem broad_middle_finite (hU : NewtonColourWindows C R ρ w U)
    (visible : ℕ) (stage : ℕ → ℕ) (b : Bool) (K A : ℕ → ℕ → Op completedHilbert)
    (hK : ∀ t ≥ visible, NewtonColourAt w U (fun _ => 1) (newtonHiddenKeep w.d b t)
      (fun n => K n t)) :
    ∀ᶠ j : ℕ in atTop, visible + 7 ≤ j →
      (∀ v : completedHilbert.E,
        let z := middle c visible stage j v
        ∑ t ∈ Finset.Icc (j - 7) (j + 4),
          outerVisibleCarrierProjection completedSectors c visible t stage z = z) →
      NewtonColourAt w U (fun _ => 1) (newtonRawKeep w.d b j) (fun n => A n j) →
      let M := middle c visible stage j
      let I := Finset.Icc (j - 7) (j + 4)
      let P (t : ℕ) := outerVisibleCarrierProjection completedSectors c visible t stage
      let S := w.datedShell completedSectors (U (c.mass * (16 * r j)))
      ∀ m (v : completedHilbert.E), finiteCount (base c) m v →
        middleRow c visible stage K A j m v =
          (M * ((∑ i ∈ Finset.range (21*j), if newtonRawKeep w.d b j i then S i else 0) -
            ∑ t ∈ I, P t * (∑ i ∈ Finset.range (21*j),
              if newtonHiddenKeep w.d b t i then S i else 0) * P t) * M) v := by
  filter_upwards [eventually_ge_atTop (13 : ℕ),
    radialDyad_tendsto.eventually_gt_atTop (c.length * 6 * (2 : ℝ) ^ 16)] with j hj hjScale
  intro hFirst hSelect hA M I P S
  have hD : 0 ≤ c.mass * (16 * r j) := mul_nonneg (mass_pos c).le (by positivity [radialDyad_pos j])
  refine broad_middle_sum_prefix c visible stage j (21*j) S K A (newtonHiddenKeep w.d b)
    (newtonRawKeep w.d b j) (hA.identity_sum hD) ?_ ?_
  · intro t ht
    have := (Finset.mem_Icc.mp ht).1
    exact (hK t (by omega)).identity_sum hD
  · intro i hi
    have hUpper : c.length * 6 * r (j + 4) ^ 4 < r (w.d + i) := calc
      _ = (c.length * 6 * (2 : ℝ) ^ 16) * (r j)^4 := by unfold r; rw [pow_add, mul_pow]; ring
      _ < r j * (r j)^4 := mul_lt_mul_of_pos_right hjScale (pow_pos (radialDyad_pos j) 4)
      _ = (r j)^5 := by ring
      _ ≤ _ := by unfold r; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨?_, broad_middle_diagonal_at hU visible stage j hFirst hSelect hD i hUpper⟩
    have hRaw : r j ^ (2/3 : ℝ) ≤ r (w.d+i) := calc
      _ ≤ r j := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (radialDyad_one_le j) (by norm_num : (2/3 : ℝ) ≤ 1)
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    intro t ht
    have htUpper := (Finset.mem_Icc.mp ht).2
    have hHidden : r t ^ 16 < r (w.d+i) := by
      unfold r
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    exact ⟨fun h => ⟨h.1, hRaw⟩, fun h => ⟨h.1, hHidden⟩⟩

end QG.Scalar.Dynamics.Radiation
