import QG.Canonical.BlackHoles.Capture
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Recognition.Preparation

/-! Complete rail-commutant privacy from a single fixed remainder in the
physical number split, with the same error constant at every idle size. -/

noncomputable section
open scoped Classical InnerProductSpace BigOperators
open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open QG.Canonical.NumberRails

namespace QG.Scalar.Binding.CapturePrivacy

private theorem numberBasis_inner (p q : Pattern) :
    ⟪basis p, basis q⟫_ℂ = if p = q then 1 else 0 := by
  unfold basis
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : p = q
  · subst q
    simp
  · simp [h]

/-- The isometric encoding into the two occupied rail vectors. -/
def encodeIso : Iso Qubit Number :=
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let M := b.toBasis.constr ℂ (basis ∘ occupied)
  M.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    have h : M ∘ b.toBasis = basis ∘ occupied :=
      funext (fun i => b.toBasis.constr_basis ℂ _ i)
    rw [h]
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪basis (occupied i),basis (occupied j)⟫_ℂ = _
    rw [numberBasis_inner]
    exact if_congr occupied_injective.eq_iff rfl rfl)

theorem encodeIso_ket (i : Fin 2) : encodeIso (ket i) = basis (occupied i) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.constr_basis ℂ _ i

theorem encodeIso_apply (z : Qubit.E) : encodeIso z = encode z := by
  calc
    encodeIso z = encodeIso (∑ i : Fin 2, ⟪ket i,z⟫_ℂ • ket i) :=
      congrArg encodeIso ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr' z).symm
    _ = encode z := by
      simp only [map_sum, map_smul, encode]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [encodeIso_ket i]

variable {H K : Hilbert}

/-- Put the encoded qubit in the number factor and tensor with the fixed remainder. -/
def fixedColumn (J : Split Number K H) (r : K.E) (hr : ‖r‖ = 1) : Iso Qubit H where
  toLinearMap := (pairWith J r).toLinearMap.comp encodeIso.toLinearMap
  norm_map' z := by
    change ‖J.pair (encodeIso z) r‖ = ‖z‖
    rw [pairNorm, encodeIso.norm_map, hr, mul_one]

theorem fixedColumn_apply (J : Split Number K H) (r : K.E) (hr : ‖r‖ = 1) (z : Qubit.E) :
    fixedColumn J r hr z = J.pair (encode z) r := by
  change J.pair (encodeIso z) r = _
  rw [encodeIso_apply]

/-- The reference state for all restricted tests, from the same fixed remainder. -/
def fixedState (J : Split Number K H) (r : K.E) (hr : ‖r‖ = 1) : State H :=
  Density.pure (fixedColumn J r hr (ket (0 : Fin 2))) (by
    rw [(fixedColumn J r hr).norm_map]
    exact (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one 0)

/-- Under the exact fixed-remainder column, the rail commutant has scalar compression. -/
theorem scalar_compression (J : Split Number K H) (r : K.E) (hr : ‖r‖ = 1)
    {T : Op H} (hT : T ∈ commutant (Set.range J.left.pull)) :
    isometry (fixedColumn J r hr) T = (fixedState J r hr).read T • (1 : Op Qubit) := by
  let e : Number.E := basis (occupied 0)
  have he : ‖e‖ = 1 := by
    change ‖basis (occupied 0)‖ = 1
    rw [← encodeIso_ket, encodeIso.norm_map]
    exact (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one 0
  let S := sandwich (pairWith (swapLegs J) e) T
  have hS : J.right.pull S = T :=
    left_of_commute (swapLegs J) e he T (fun X => hT _ (Set.mem_range_self X))
  let V := fixedColumn J r hr
  have hentry (u v : Qubit.E) : ⟪V u,T (V v)⟫_ℂ = ⟪u,v⟫_ℂ * ⟪r,S r⟫_ℂ := by
    change ⟪J.pair (encodeIso u) r,T (J.pair (encodeIso v) r)⟫_ℂ = _
    rw [← hS, J.second, J.inner, encodeIso.inner_map_map]
  have hread : (fixedState J r hr).read T = ⟪r,S r⟫_ℂ := by
    rw [fixedState, pureRead, hentry, ket_inner, ite_eq_left rfl, one_mul]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,sandwich V.toContinuousLinearMap T v⟫_ℂ =
    ⟪u,((fixedState J r hr).read T • (1 : Op Qubit)) v⟫_ℂ
  rw [sandwichEntry]
  change ⟪V u,T (V v)⟫_ℂ = _
  rw [hentry, smul_apply, one_apply_eq_self, inner_smul_right, hread, mul_comm]

private def blockMatrix {n : ℕ} (A : Fin n → Fin n → Op H) : Op (joint H (Fin n)) :=
  ∑ i, ∑ j, unitBlock i j (A i j)

private theorem unitBlock_apply_coord {ι : Type} (i k j : ι) (T : Op H) (v : Idle H ι) :
    unitBlock k j T v i = if i = k then T (v j) else 0 := by
  rw [unitBlock, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    idleAxisAdjoint, idleAxis, lp.singleContinuousLinearMap_apply, lp.single_apply]
  by_cases h : i = k <;> simp [h]

private theorem blockMatrix_bound {n : ℕ} (A : Fin n → Fin n → Op H) (h : matrixBound A) :
    ‖blockMatrix A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have hrow (i : Fin n) : blockMatrix A v i = ∑ j, A i j (v j) := by
    have heval : blockMatrix A v = ∑ k, ∑ j, unitBlock k j (A k j) v := by
      simp only [blockMatrix, sum_apply]
    calc
      blockMatrix A v i = (idleAxis H i).adjoint (blockMatrix A v) :=
        (idleAxisAdjoint i _).symm
      _ = ∑ k, ∑ j, (idleAxis H i).adjoint (unitBlock k j (A k j) v) := by
        rw [heval]
        simp only [map_sum]
      _ = ∑ k, ∑ j, if i = k then A k j (v j) else 0 := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [idleAxisAdjoint, unitBlock_apply_coord]
        by_cases hik : i = k <;> simp [hik]
      _ = ∑ j, A i j (v j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          exact ite_eq_right (Ne.symm hki)
        · simp
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (idleSquare (blockMatrix A v)).tsum_eq, ← (idleSquare v).tsum_eq, tsum_fintype, tsum_fintype]
  simpa only [hrow] using h (fun i => v i)

private theorem block_sub {n : ℕ} (ρ : Density (Idle H (Fin n))) (i j : Fin n) (S T : Op H) :
    block ρ i j (S - T) = block ρ i j S - block ρ i j T := by
  simp only [← readBlock]
  change readFunctional (H := joint H (Fin n)) ρ (unitBlock i j (S - T)) =
    readFunctional (H := joint H (Fin n)) ρ (unitBlock i j S) -
      readFunctional (H := joint H (Fin n)) ρ (unitBlock i j T)
  unfold unitBlock
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, map_sub]

private theorem inclusion_pull (U : Iso K H) (T : Op H) :
    (inclusionChannel U).pull T = isometry U T := by
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  rfl

private theorem read_blockMatrix {n : ℕ} (U : Iso K H) (ρ : Density (Idle K (Fin n)))
    (A : Fin n → Fin n → Op H) :
    (includeDensity U ρ).read (blockMatrix A) = ∑ i, ∑ j, block ρ i j (isometry U (A i j)) := by
  change readFunctional (H := joint H (Fin n)) (includeDensity U ρ) (∑ i, ∑ j, unitBlock i j (A i j))
    = _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← inclusion_pull]
  exact (readBlock (includeDensity U ρ) i j (A i j)).trans
    ((appliesIffIncluded U ρ (includeDensity U ρ)).mpr (includeBlocks U ρ) i j (A i j))

/-- A common column error bounds the privacy test on every finite idle and every joint density. -/
theorem privacy_of_split (J : Split Number K H) (U : Iso Qubit H) (r : K.E)
    (hr : ‖r‖ = 1) {δ : ℝ}
    (h : ‖U.toContinuousLinearMap - (fixedColumn J r hr).toContinuousLinearMap‖ ≤ δ) :
    RestrictedPrivacy (isometry U) (commutant (Set.range J.left.pull)) (2 * δ) := by
  let V := fixedColumn J r hr
  refine ⟨⟨inclusionChannel U, fun T => (inclusion_pull U T).symm⟩, fixedState J r hr, ?_⟩
  intro n ρ τ _ _ A hA hB
  have hscalar (i j : Fin n) := scalar_compression J r hr (hA i j)
  simp only [← hscalar, block_sub, Finset.sum_sub_distrib, ← read_blockMatrix]
  rw [pushReading U ρ, pushReading V ρ]
  exact (idleOutput U.norm_toContinuousLinearMap_le V.norm_toContinuousLinearMap_le ρ
    (blockMatrix_bound A hB)).trans (mul_le_mul_of_nonneg_left h zero_le_two)

section Physical

variable {c : Constants} {x : Realized c} {w : Field x} {T : OscFrame w (Fin 5)}
  {rails : Fin 2 ↪ Fin 5} (D : Physical T rails) (U : Iso Qubit x.H) {δ : ℝ}

private theorem close_column (r : D.remainder.E) (hr : ‖r‖ = 1)
    (h : ∀ z, ‖z‖ ≤ 1 → ‖U z - D.split.pair (encode z) r‖ ≤ δ) :
    ‖U.toContinuousLinearMap - (fixedColumn D.split r hr).toContinuousLinearMap‖ ≤ δ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm ((norm_nonneg _).trans (h 0 (by simp))) ?_
  intro z hz
  change ‖U z - fixedColumn D.split r hr z‖ ≤ δ
  rw [fixedColumn_apply]
  exact h z hz.le

/-- Restricted privacy in the actual oscillator rail algebra. -/
theorem physical_privacy (h : D.close U δ) :
    RestrictedPrivacy (isometry U) (commutant (T.axes (Set.range rails))) (2 * δ) := by
  obtain ⟨r, hr, h⟩ := h
  rw [← D.algebra]
  exact privacy_of_split D.split U r hr (close_column D U r hr h)

private theorem exact_readout (r : D.remainder.E) (hr : ‖r‖ = 1) (X : Op Qubit) :
    isometry (fixedColumn D.split r hr) (D.read X) = X := by
  apply op_ext_ket
  intro i j
  let V := fixedColumn D.split r hr
  change ⟪ket i,sandwich V.toContinuousLinearMap (D.read X) (ket j)⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪D.split.pair (encodeIso (ket i)) r,D.split.left.pull (D.readout.channel.pull X)
    (D.split.pair (encodeIso (ket j)) r)⟫_ℂ = _
  rw [encodeIso_ket, encodeIso_ket, D.split.first, D.split.inner, D.readout.on_rails,
    inner_self_eq_norm_sq_to_K, hr]
  simp

/-- The physical number decoder has complete error at most twice the column error. -/
theorem decoder_error (h : D.close U δ) :
    ErrorLE (isometry U ∘ D.read) (identityOp Qubit) (2 * δ) := by
  obtain ⟨r, hr, h⟩ := h
  let V := fixedColumn D.split r hr
  let read := postChannel D.split.left D.readout.channel
  refine ⟨process read U, process read V, fun X => ⟨rfl, ?_⟩, ?_⟩
  · exact (exact_readout D r hr X).symm
  · exact (processedDistance read U V Set.univ).trans
      (mul_le_mul_of_nonneg_left (close_column D U r hr h) zero_le_two)

end Physical

section Capture

open QG.ScalarModel.Null
variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {F : BH.Barrier}
  {f : Factors x} {B : QG.Canonical.BH.System w f J F} {i : Bool} {R κ : ℝ}
  {L : QG.Canonical.BH.Strip B} (A : QG.Canonical.BH.Columns L i R κ) {δ dE : ℝ}

/-- Assemble capture from the launch energy estimate and the physical fixed-remainder estimate. -/
theorem capture
    (energy : ∀ v, ‖v‖ = 1 →
      |BH.measuredEnergy x (A.bit 0 v) - BH.measuredEnergy x (QG.Canonical.BH.input B i R)| ≤ dE)
    (close : A.number.close A.trapped δ) : QG.Canonical.BH.Capture A δ dE :=
  ⟨energy, close, physical_privacy A.number A.trapped close⟩

end Capture

end QG.Scalar.Binding.CapturePrivacy
