import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedRead
import QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
import QG.Scalar.BlackHoles.Records.Memory.EntropyIso

/-! Finite accessible output tests of restricted privacy. -/

noncomputable section
open scoped Classical ENNReal InnerProductSpace ComplexOrder

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression
open private coordinates_exists from QG.Scalar.BlackHoles.Binding.Receipts.TrainJointRead
open private idleEntry idleEntry_sum from QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
open private reduced_right_of_product from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedRead

set_option autoImplicit false

private theorem unitBlock_coord {H : Hilbert} {ι : Type} (i k j : ι) (P : Op H)
    (v : Idle H ι) :
    unitBlock k j P v i = if i = k then P (v j) else 0 := by
  rw [unitBlock, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    idleAxisAdjoint, idleAxis, lp.singleContinuousLinearMap_apply, lp.single_apply]
  by_cases h : i = k <;> simp [h]

private theorem accessible_matrixBound {K O : Hilbert} (E : Channel K O)
    {n : ℕ} (T : Op (joint O (Fin n))) (hT : ‖T‖ ≤ 1) :
    matrixBound (fun i j => E.pull (idleEntry T i j)) := by
  let A := fun i j => E.pull (idleEntry T i j)
  let B : Op (joint K (Fin n)) := ∑ i, ∑ j, unitBlock i j (A i j)
  have hB : B = (extendChannel (Fin n) E).pull T := by
    conv_rhs => rw [← idleEntry_sum T]
    simp only [B, A, map_sum, extendChannel, extendedBlock]
  intro v
  let z : Idle K (Fin n) := ⟨v, Memℓp.all _⟩
  have hrow (i : Fin n) : B z i = ∑ j, A i j (v j) := by
    rw [← idleAxisAdjoint (H := K) i (B z)]
    simp only [B, sum_apply, map_sum]
    calc
      _ = ∑ k, ∑ j, if i = k then A k j (v j) else 0 := by
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          rw [idleAxisAdjoint (H := K), unitBlock_coord (H := K)]
          by_cases h : i = k <;> simp [h, z]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hNorm : ‖B z‖ ≤ ‖z‖ := by
    have he : ‖B‖ ≤ 1 := hB.symm ▸ (pullNorm (extendChannel (Fin n) E).toOperation T).trans hT
    exact (B.le_opNorm z).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg z))
  change (∑ i, ‖∑ j, A i j (v j)‖ ^ 2) ≤ ∑ i, ‖z i‖ ^ 2
  simp_rw [← hrow]
  simpa only [tsum_fintype] using
    ((idleSquare (B z)).tsum_eq.trans_le
      ((pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (idleSquare z).tsum_eq.symm))

private theorem coordinate_block_pull {H R X : Hilbert} {ι : Type} [Countable ι]
    (J : Split H R X) (b : HilbertBasis ι ℂ R.E) (U : Unitary X (joint H ι))
    (hU : ∀ x y, U (J.pair x y) = tensorVector b x y) (i j : ι) (P : Op H) :
    (inclusionChannel U.toLinearIsometry).pull (unitBlock i j P) =
      J.left.pull P * J.right.pull (outer (b i) (b j)) := by
  apply onTotal (pairTotal J)
  rintro ⟨x, y⟩
  apply eqByTotal (pairTotal J)
  rintro ⟨z, w⟩
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero, sandwichEntry,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    hU, mul_apply_eq_comp, J.second, J.first, J.inner]
  rw [unitBlockEntry (K := H)]
  change ⟪⟪b i,w⟫_ℂ • z, P (⟪b j,y⟫_ℂ • x)⟫_ℂ =
    ⟪z,P x⟫_ℂ * ⟪w,outer (b i) (b j) y⟫_ℂ
  rw [outer, InnerProductSpace.rankOne_apply, map_smul, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_conj_symm]
  ring

private theorem idle_read_difference {O : Hilbert} {n : ℕ} (σ ν : State (joint O (Fin n)))
    (T : Op (joint O (Fin n))) :
    σ.read T - ν.read T =
      ∑ i, ∑ j, (block σ i j (idleEntry T i j) - block ν i j (idleEntry T i j)) := by
  conv_lhs => rw [← idleEntry_sum T]
  change readFunctional (H := joint O (Fin n)) σ _ -
    readFunctional (H := joint O (Fin n)) ν _ = _
  simp only [map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change σ.read (unitBlock i j (idleEntry T i j)) -
      ν.read (unitBlock i j (idleEntry T i j)) = _
    exact congrArg₂ (· - ·) (readBlock (H := O) σ i j _) (readBlock (H := O) ν i j _)

private theorem block_difference {H : Hilbert} {n : ℕ} (ρ : State (joint H (Fin n)))
    (i j : Fin n) (P Q : Op H) : block ρ i j (P - Q) = block ρ i j P - block ρ i j Q := by
  simp only [← readBlock]
  change readFunctional (H := joint H (Fin n)) ρ (unitBlock i j (P - Q)) =
    readFunctional (H := joint H (Fin n)) ρ (unitBlock i j P) -
      readFunctional (H := joint H (Fin n)) ρ (unitBlock i j Q)
  rw [unitBlock, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, map_sub]
  rfl

/-- The same prepared output works for all finite references. The joint
comparison uses the actual reference marginal of the received state. -/
theorem station_restricted_predual {H K O : Hilbert} {M : Algebra K} {t : ℝ}
    (Φ : Channel H K) (E : Channel K O) (hE : Accessible M E.pull)
    (h : RestrictedPrivacy Φ.pull M t) :
    ∃ a : State O, ∀ {R X Y : Hilbert} [FiniteDimensional ℂ R.E]
      (J : Split H R X) (J' : Split O R Y) (ω : State X), ∃ (σ : State Y) (r : State R) (ν : State Y),
        Reduced (extract J J' (postChannel Φ E)).pull ω σ ∧
        Reduced J'.right.pull σ r ∧ productState J' a r ν ∧ predual σ ν ≤ t := by
  obtain ⟨_, blank, hblank⟩ := h
  let a := pushed E blank
  refine ⟨a, ?_⟩
  intro R X Y _ J J' ω
  let r := pushed J.right ω
  let C := postChannel Φ E
  let D := extract J J' C
  let σ := pushed D ω
  have hσ := pushed_reduced D ω
  obtain ⟨ν, hν⟩ := independentState J' a r
  refine ⟨σ, r, ν, hσ, reduced_right_of_product J J' C D (extract_action J J' C)
    hσ (pushed_reduced J.right ω), hν, ?_⟩
  let n := Module.finrank ℂ R.E
  let b : HilbertBasis (Fin n) ℂ R.E := (stdOrthonormalBasis ℂ R.E).toHilbertBasis
  obtain ⟨U, hU⟩ := coordinates_exists J b
  obtain ⟨V, hV⟩ := coordinates_exists J' b
  let C₁ := inclusionChannel U.toLinearIsometry
  let C₂ := inclusionChannel V.toLinearIsometry
  let ρ := pushed C₁ ω
  let σ₁ := pushed C₂ σ
  let ν₁ := pushed C₂ ν
  obtain ⟨τ, hτ⟩ := marginalExists ρ
  have hBlockσ (i j : Fin n) (P : Op O) :
      block σ₁ i j P = block ρ i j (Φ.pull (E.pull P)) := by
    rw [← readBlock (H := O), ← readBlock (H := H)]
    change (pushed C₂ σ).read (unitBlock i j P) =
      (pushed C₁ ω).read (unitBlock i j (Φ.pull (E.pull P)))
    rw [pushed_reduced C₂ σ, pushed_reduced C₁ ω]
    change σ.read ((inclusionChannel V.toLinearIsometry).pull (unitBlock i j P)) =
      ω.read ((inclusionChannel U.toLinearIsometry).pull (unitBlock i j (Φ.pull (E.pull P))))
    rw [coordinate_block_pull J b U hU, coordinate_block_pull J' b V hV, hσ]
    exact congrArg ω.read ((extract_action J J' C).2.2.2 P (outer (b i) (b j)))
  have hBlockν (i j : Fin n) (P : Op O) :
      block ν₁ i j P = block ρ i j (blank.read (E.pull P) • 1) := by
    rw [← readBlock (H := O), ← readBlock (H := H)]
    change (pushed C₂ ν).read (unitBlock i j P) =
      (pushed C₁ ω).read (unitBlock i j (blank.read (E.pull P) • 1))
    rw [pushed_reduced C₂ ν, pushed_reduced C₁ ω]
    change ν.read ((inclusionChannel V.toLinearIsometry).pull (unitBlock i j P)) =
      ω.read ((inclusionChannel U.toLinearIsometry).pull
        (unitBlock i j (blank.read (E.pull P) • 1)))
    rw [coordinate_block_pull J b U hU, coordinate_block_pull J' b V hV, hν, map_smul,
      J.left.total, smul_mul_assoc, one_mul, readScale]
    exact congrArg₂ (· * ·) (pushed_reduced E blank P)
      (pushed_reduced J.right ω (outer (b i) (b j)))
  have hDist : predual σ₁ ν₁ ≤ t := by
    apply csSup_le (Set.nonempty_of_mem (zeroReading σ₁ ν₁))
    rintro _ ⟨T, _, hT, rfl⟩
    rw [idle_read_difference]
    simp only [hBlockσ, hBlockν, ← block_difference]
    exact hblank n ρ τ (Set.mem_univ τ) hτ _ (fun i j => hE (idleEntry T i j))
      (accessible_matrixBound E T hT)
  have hIso (T : Op (joint O (Fin n))) : C₂.pull T = isometry V.toLinearIsometry T := by
    simp only [C₂, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
    rfl
  have hEq := predual_isometry V.toLinearIsometry
    (show Reduced (isometry V.toLinearIsometry) σ σ₁ from fun T => by
      rw [pushed_reduced, hIso])
    (show Reduced (isometry V.toLinearIsometry) ν ν₁ from fun T => by
      rw [pushed_reduced, hIso])
  exact hEq ▸ hDist

end QG.Scalar.Measurements.Stations
