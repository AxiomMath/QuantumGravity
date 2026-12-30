import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReliableAlphabet
import QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter
import QG.Scalar.BlackHoles.Records.Memory.Reference
import QG.Scalar.BlackHoles.Binding.Pressure.FillingCount
import QG.Canonical.BlackHoles.ExchangeAdmission

/-! The compact row and its exact native decoder in `sp:V:residue`. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression
open QG.Scalar.Binding
open private coordinateSplit from QG.Scalar.BlackHoles.Records.Memory.Reference
open private sandwich_adjoint_iso from QG.Scalar.BlackHoles.Records.Memory.Inverse
open private pureMean from QG.Canonical.BlackHoles.ExchangeAdmission
open private faceExteriorAlgebra_eq from QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter

variable {H : Hilbert} {n : ℕ}

private def compactRowLeg (S : Fin n → Op H)
    (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0) (i : Fin n) :
    Iso H H :=
  (S i).toLinearMap.isometryOfInner fun v w => by
    change ⟪S i v, S i w⟫_ℂ = ⟪v, w⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪v, ((S i).adjoint * S i) w⟫_ℂ = _
    rw [hS, ite_eq_left rfl, one_apply_eq_self]

private theorem compactRow_orthogonal (S : Fin n → Op H)
    (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0) :
    OrthogonalFamily ℂ (fun _ : Fin n => H.E) (compactRowLeg S hS) := by
  intro i j hij v w
  change ⟪S i v, S j w⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪v, ((S i).adjoint * S j) w⟫_ℂ = _
  rw [hS, ite_eq_right hij, zero_apply, inner_zero_right]

/-- The row of compactly supported isometries acts on the full original
reference and a finite occupation register. -/
def oneDateCompactOccupationRow (S : Fin n → Op H)
    (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0) :
    Iso (joint H (Fin n)) H :=
  (compactRow_orthogonal S hS).linearIsometry

private theorem compactRow_axis (S : Fin n → Op H)
    (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0) (i : Fin n) :
    (oneDateCompactOccupationRow S hS).toContinuousLinearMap.comp (idleAxis H i) = S i := by
  ext v
  change oneDateCompactOccupationRow S hS (idleAxis H i v) = S i v
  have hSingle : idleAxis H i v = (lp.single 2 i v : Idle H (Fin n)) := by
    apply lp.ext
    funext j
    by_cases h : j = i <;> simp [idleAxis, lp.single_apply, h]
  rw [hSingle]
  exact (compactRow_orthogonal S hS).linearIsometry_apply_single (i := i) v

private def compactRegisterSplit {I : Type} [Countable I] (b : HilbertBasis I ℂ H.E) :
    Split H (Dits n) (joint H (Fin n)) :=
  coordinateSplit b (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis

private theorem compactRegisterSplit_pair {I : Type} [Countable I]
    (b : HilbertBasis I ℂ H.E) (v : H.E) (i : Fin n) :
    (compactRegisterSplit b).pair v (ket i) = idleAxis H i v := by
  apply lp.ext
  funext j
  change ⟪(EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis j, ket i⟫_ℂ • v =
    (idleAxis H i v : Idle H (Fin n)) j
  rw [OrthonormalBasis.coe_toHilbertBasis]
  rw [show (EuclideanSpace.basisFun (Fin n) ℂ) j = ket j from rfl, ket_inner]
  by_cases h : j = i <;> simp [idleAxis, lp.single_apply, h]

private theorem compactRegisterSplit_mu {I : Type} [Countable I]
    (b : HilbertBasis I ℂ H.E) (i j : Fin n) :
    (compactRegisterSplit b).right.pull (mu i j) = unitBlock i j (1 : Op H) := by
  have h (k : Fin n) : pairWith (compactRegisterSplit b) (ket k) = idleAxis H k :=
    ContinuousLinearMap.ext fun v => compactRegisterSplit_pair b v k
  rw [mu, right_outer, h, h]
  apply ContinuousLinearMap.ext
  intro v
  change idleAxis H i ((idleAxis H j).adjoint v) =
    idleAxis H i ((1 : Op H) ((idleAxis H j).adjoint v))
  rw [one_apply_eq_self]

private def compactStockInsert (o : H.E) (ho : ‖o‖ = 1) :
    Iso (Dits n) (joint H (Fin n)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis
  let L : (Dits n).E →ₗ[ℂ] (joint H (Fin n)).E :=
    { toFun := tensorVector b o
      map_add' := fun v w => lp.ext (funext fun i => by
        change ⟪b i, v + w⟫_ℂ • o = ⟪b i, v⟫_ℂ • o + ⟪b i, w⟫_ℂ • o
        rw [inner_add_right, add_smul])
      map_smul' := fun a v => lp.ext (funext fun i => by
        change ⟪b i, a • v⟫_ℂ • o = a • (⟪b i, v⟫_ℂ • o)
        rw [inner_smul_right, mul_smul]) }
  refine L.isometryOfInner fun v w => ?_
  change ⟪tensorVector b o v, tensorVector b o w⟫_ℂ = _
  rw [tensorInner, inner_self_eq_norm_sq_to_K, ho]
  simp

/-- The original reference is inserted on every letter before applying the
same row, so the price premise can be checked on every superposition. -/
def oneDateCompactOccupationCode (S : Fin n → Op H)
    (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (o : H.E) (ho : ‖o‖ = 1) : Iso (Dits n) H :=
  (oneDateCompactOccupationRow S hS).comp (compactStockInsert o ho)

theorem oneDateCompactOccupationCode_ket (S : Fin n → Op H)
    (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (o : H.E) (ho : ‖o‖ = 1) (i : Fin n) :
    oneDateCompactOccupationCode S hS o ho (ket i) = S i o := by
  change oneDateCompactOccupationRow S hS (compactStockInsert o ho (ket i)) = _
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ H.E
  let _ := Registration.countableBasisIndex b
  change oneDateCompactOccupationRow S hS ((compactRegisterSplit b).pair o (ket i)) = _
  rw [compactRegisterSplit_pair]
  exact DFunLike.congr_fun (compactRow_axis S hS i) o

private theorem compactRow_unitBlock (S : Fin n → Op H)
    (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0) (i j : Fin n) :
    includeOp (oneDateCompactOccupationRow S hS) (unitBlock i j (1 : Op H)) =
      S i * (S j).adjoint := by
  simp only [includeOp, unitBlock, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [← ContinuousLinearMap.comp_assoc, compactRow_axis]
  rw [ContinuousLinearMap.comp_assoc]
  rw [show (idleAxis H j).adjoint.comp (oneDateCompactOccupationRow S hS).toContinuousLinearMap.adjoint =
    (S j).adjoint by rw [← ContinuousLinearMap.adjoint_comp, compactRow_axis]]
  rfl

private theorem compactRow_right_mem {I : Type} [Countable I] (b : HilbertBasis I ℂ H.E)
    (S : Fin n → Op H) (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (M : StarSubalgebra ℂ (Op H)) (hM : ∀ i, S i ∈ M) (T : Op (Dits n)) :
    includeOp (oneDateCompactOccupationRow S hS) ((compactRegisterSplit b).right.pull T) ∈ M := by
  have hExpand : (compactRegisterSplit b).right.pull T =
      ∑ i, ∑ j, ⟪ket i, T (ket j)⟫_ℂ • unitBlock i j (1 : Op H) := by
    conv_lhs => rw [expand_mu T]
    simp only [map_sum, map_smul, compactRegisterSplit_mu]
  rw [hExpand, ← sandwich_adjoint_iso]
  simp only [map_sum, map_smul]
  apply M.sum_mem
  intro i _
  apply M.sum_mem
  intro j _
  apply M.smul_mem
  rw [sandwich_adjoint_iso, compactRow_unitBlock]
  exact M.mul_mem (hM i) (M.star_mem' (hM j))

/-- Apply the adjoint row and send its complement to the prescribed flag
state before reading the register. The result is a normal channel. -/
def oneDateCompactOccupationDecoder {I : Type} [Countable I] (b : HilbertBasis I ℂ H.E)
    (S : Fin n → Op H) (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (flag : State (joint H (Fin n))) : Channel H (Dits n) :=
  postChannel (inverseChannel (oneDateCompactOccupationRow S hS) flag) (compactRegisterSplit b).right

theorem oneDateCompactOccupationDecoder_accessible {I : Type} [Countable I]
    (b : HilbertBasis I ℂ H.E)
    (S : Fin n → Op H) (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (M : StarSubalgebra ℂ (Op H)) (hM : ∀ i, S i ∈ M) (flag : State (joint H (Fin n))) :
    Accessible (M : Set (Op H)) (oneDateCompactOccupationDecoder b S hS flag).pull := by
  intro T
  rw [oneDateCompactOccupationDecoder, postChannel_pull, inverseChannel_pull]
  have hProj : projector (oneDateCompactOccupationRow S hS) ∈ M := by
    have h := compactRow_right_mem b S hS M hM 1
    rw [(compactRegisterSplit b).right.total] at h
    simpa only [includeOp, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, projector] using h
  exact M.add_mem (compactRow_right_mem b S hS M hM T)
    (M.smul_mem (M.sub_mem M.one_mem hProj) _)

private theorem compactInclusion_pull {K : Hilbert} (V : Iso K H) (T : Op H) :
    (inclusionChannel V).pull T = isometry V T := by
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  rfl

theorem oneDateCompactOccupationDecoder_exact {I : Type} [Countable I]
    (b : HilbertBasis I ℂ H.E)
    (S : Fin n → Op H) (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (o : H.E) (ho : ‖o‖ = 1) (flag : State (joint H (Fin n))) (T : Op (Dits n)) :
    (inclusionChannel (oneDateCompactOccupationCode S hS o ho)).pull
      ((oneDateCompactOccupationDecoder b S hS flag).pull T) = T := by
  let W := oneDateCompactOccupationRow S hS
  let V := compactStockInsert (n := n) o ho
  let J := compactRegisterSplit (n := n) b
  change (inclusionChannel (W.comp V)).pull ((postChannel (inverseChannel W flag) J.right).pull T) = T
  rw [postChannel_pull, compactInclusion_pull]
  apply ContinuousLinearMap.ext
  intro v
  have h (w : (Dits n).E) : V w = J.pair o w := rfl
  have he : J.right.pull T (V v) = V (T v) := by rw [h, J.second, ← h]
  unfold isometry oneKraus
  rw [show (W.comp V).toContinuousLinearMap =
    W.toContinuousLinearMap.comp V.toContinuousLinearMap from rfl, ContinuousLinearMap.adjoint_comp]
  change V.toContinuousLinearMap.adjoint
    (W.toContinuousLinearMap.adjoint ((inverseChannel W flag).pull (J.right.pull T) (W (V v)))) = T v
  rw [inverseChannel_on_range, adjointIso, he, adjointIso]

/-- A uniform bound on the norm of the true-energy column on every
superposition implies the same whole mean bound for every normal input. -/
theorem oneDateCompactOccupationMean {K : Hilbert} (V : Iso K H) (A : Spectrum H)
    (hA : A.nonnegative) {U : ℝ} (hU : 0 ≤ U)
    (hGraph : ∀ v : K.E, ∃ w, Graph A.operator (V v) w ∧ ‖w‖ ≤ U * ‖v‖)
    (ρ : State K) : MeanBound (pushed (inclusionChannel V) ρ) A U := by
  let τ : State H := ⟨V ∘ ρ.vec, by simpa only [Function.comp_apply, V.norm_map] using ρ.trace_one⟩
  have hRead (T : Op H) : (pushed (inclusionChannel V) ρ).read T = τ.read T := by
    rw [pushed_reduced, compactInclusion_pull]
    exact (sandwichSum ρ V.toContinuousLinearMap T).tsum_eq.symm
  refine ⟨?_, hU⟩
  rw [trueMean, sameLaw A hRead, stateLaw, lintegral_sum_measure]
  calc
    _ ≤ ∑' j, ENNReal.ofReal (U * ‖ρ.vec j‖ ^ 2) := ENNReal.tsum_le_tsum fun j => by
      obtain ⟨w, hw, hNorm⟩ := hGraph (ρ.vec j)
      change (∫⁻ e, ENNReal.ofReal e ∂A.law (V (ρ.vec j))) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal (QG.Spectral.firstMoment hw) (positiveAE hA _),
        ← QG.Spectral.operatorPair hw]
      apply ENNReal.ofReal_le_ofReal
      calc
        (⟪V (ρ.vec j), w⟫_ℂ).re ≤ ‖⟪V (ρ.vec j), w⟫_ℂ‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖V (ρ.vec j)‖ * ‖w‖ := norm_inner_le_norm _ _
        _ ≤ U * ‖ρ.vec j‖ ^ 2 := by
          rw [V.norm_map, pow_two, ← mul_assoc, mul_comm U ‖ρ.vec j‖, mul_assoc]
          exact mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
    _ = ENNReal.ofReal U := by
      simp only [ENNReal.ofReal_mul hU, ENNReal.tsum_mul_left]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg ‖ρ.vec j‖) ρ.trace_one.summable,
        ρ.trace_one.tsum_eq, ENNReal.ofReal_one, mul_one]

private def compactDecoderFlag (o : H.E) (ho : ‖o‖ = 1) (hn : 0 < n) :
    State (joint H (Fin n)) :=
  Density.pure (compactStockInsert o ho (ket ⟨0, hn⟩))
    ((compactStockInsert o ho).norm_map _ |>.trans
      ((EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one ⟨0, hn⟩))

/-- The physical zero-cost branch is the same original field vacuum that
the compact occupation row uses as its reference. -/
theorem oneDatePhysicalVacuumMean {c : Constants} (x : Realized c) :
    MeanBound (Density.pure x.o (Cutoffs.vacuumNorm x.D)) x.D.energy 0 := by
  have he : (Density.pure x.o (Cutoffs.vacuumNorm x.D)).mean x.D.energy = 0 := by
    rw [pureMean, ← ofReal_integral_eq_lintegral_ofReal (QG.Spectral.firstMoment x.D.zero)
      (positiveAE x.D.positive x.o), ← QG.Spectral.operatorPair x.D.zero]
    simp
  exact ⟨by simp [he], le_rfl⟩

/-- The compact row supplies a reliable paid alphabet through the original
accessible read. The true-energy price is uniform on its entire span. -/
theorem oneDateCompactOccupationPaid {c : Constants} (x : Realized c)
    {I : Type} [Countable I] (b : HilbertBasis I ℂ x.H.E)
    {M : Algebra x.H} (native : StarSubalgebra ℂ (Op x.H)) (hM : (native : Set (Op x.H)) ⊆ M)
    (S : Fin n → Op x.H) (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (hNative : ∀ i, S i ∈ native) (hn : 0 < n)
    {U m ε : ℝ} (hU : 0 ≤ U) (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    (hGraph : ∀ v : (Dits n).E, ∃ w,
      Graph x.D.energy.operator (oneDateCompactOccupationCode S hS x.o (Cutoffs.vacuumNorm x.D) v) w ∧
        ‖w‖ ≤ U * ‖v‖)
    (hBudget : (1 - ε / 2) * U ≤ m * c.mass) (qu every : Bool) :
    QG.ScalarModel.Comm.paid x M qu every m ε (Real.log n) := by
  let V := oneDateCompactOccupationCode S hS x.o (Cutoffs.vacuumNorm x.D)
  let flag := compactDecoderFlag x.o (Cutoffs.vacuumNorm x.D) hn
  let D := oneDateCompactOccupationDecoder b S hS flag
  exact oneDateEncoderMix_paid x (inclusionChannel V) D
    (fun T => hM (oneDateCompactOccupationDecoder_accessible b S hS native hNative flag T))
    (oneDateCompactOccupationDecoder_exact b S hS x.o (Cutoffs.vacuumNorm x.D) flag)
    (Density.pure x.o (Cutoffs.vacuumNorm x.D)) (oneDatePhysicalVacuumMean x) hε hn
    (oneDateCompactOccupationMean V x.D.energy x.D.positive hU hGraph) hBudget qu every

private def generatedStarAlgebra (A : Algebra H) : StarSubalgebra ℂ (Op H) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ A : Set (Op H))

private theorem generatedStarAlgebra_coe (A : Algebra H) :
    (generatedStarAlgebra A : Set (Op H)) = generated A := by
  let Q := StarSubalgebra.centralizer ℂ A
  have hStar : (fun T : Op H => T.adjoint) '' (Q : Set (Op H)) ⊆ Q := by
    rintro _ ⟨T, hT, rfl⟩
    exact Q.star_mem' hT
  change (StarSubalgebra.centralizer ℂ (Q : Set (Op H)) : Set (Op H)) = _
  rw [faceExteriorAlgebra_eq, Set.union_eq_left.mpr hStar]
  change commutant (StarSubalgebra.centralizer ℂ A : Set (Op H)) = _
  rw [faceExteriorAlgebra_eq]
  rfl

/-- At the full flat equator the inside inclusion makes the compact row's
exact decoder accessible in the original native read algebra. -/
theorem oneDateCompactEquatorPaid {c : Constants} (x : Realized c) {M : Algebra x.H}
    (B : ℝ) (hInside : QG.ScalarModel.BH.inside x B ⊆ M)
    (S : Fin n → Op x.H) (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (hNative : ∀ i, S i ∈ QG.ScalarModel.BH.inside x B) (hn : 0 < n)
    {U m ε : ℝ} (hU : 0 ≤ U) (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    (hGraph : ∀ v : (Dits n).E, ∃ w,
      Graph x.D.energy.operator (oneDateCompactOccupationCode S hS x.o (Cutoffs.vacuumNorm x.D) v) w ∧
        ‖w‖ ≤ U * ‖v‖)
    (hBudget : (1 - ε / 2) * U ≤ m * c.mass) (qu every : Bool) :
    QG.ScalarModel.Comm.paid x M qu every m ε (Real.log n) := by
  let A : Algebra x.H := {T | ∃ z,
    SliceSupport z.1 (Metric.ball 0 (c.length * B)) ∧
    SliceSupport z.2 (Metric.ball 0 (c.length * B)) ∧ T = unitaryOp (x.kick z)}
  let native := generatedStarAlgebra A
  have hEq : (native : Set (Op x.H)) = BH.inside x B := generatedStarAlgebra_coe A
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ x.H.E
  let _ := Registration.countableBasisIndex b
  apply oneDateCompactOccupationPaid x b native (hEq.symm ▸ hInside) S hS
    _ hn hU hε hGraph hBudget qu every
  intro i
  show S i ∈ (native : Set (Op x.H))
  rw [hEq]
  exact hNative i

/-- The retained finite labels come from the original grouped occupation
price sublevel. The binomial count and subsequent narrowing loss remain
explicit, and the same retained cardinality sizes the actual channel. -/
theorem oneDateGroupedOccupationPaid {c : Constants} (x : Realized c)
    {I J : Type} [Countable I] [Fintype J] {Mode : J → Type} [∀ j, Fintype (Mode j)]
    (b : HilbertBasis I ℂ x.H.E)
    {M : Algebra x.H} (native : StarSubalgebra ℂ (Op x.H)) (hM : (native : Set (Op x.H)) ⊆ M)
    (pop : J → ℕ) (chosen : Finset ((Σ j, Mode j) → ℕ))
    (hChosen : chosen ⊆ groupedFillingOccupations pop)
    (price : (Σ j, Mode j) → ℝ) (upper : J → ℝ) (W : ℝ)
    (hPrice : ∀ i, 0 < price i) (hUpper : ∀ j i, price ⟨j, i⟩ ≤ upper j)
    (hCap : ∑ j, upper j * (pop j : ℝ) ≤ W)
    {target loss : ℝ}
    (hCount : target + loss ≤ Real.log ((∏ j, (Fintype.card (Mode j) + pop j - 1).choose (pop j) : ℕ) : ℝ))
    (hRetain : Real.log (groupedFillingOccupations (Mode := Mode) pop).card ≤ Real.log chosen.card + loss)
    (S : Fin chosen.card → Op x.H) (hS : ∀ i j, (S i).adjoint * S j = if i = j then 1 else 0)
    (hNative : ∀ i, S i ∈ native) (hn : 0 < chosen.card)
    {U m ε : ℝ} (hU : 0 ≤ U) (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    (hGraph : ∀ v : (Dits chosen.card).E, ∃ w,
      Graph x.D.energy.operator (oneDateCompactOccupationCode S hS x.o (Cutoffs.vacuumNorm x.D) v) w ∧
        ‖w‖ ≤ U * ‖v‖)
    (hBudget : (1 - ε / 2) * U ≤ m * c.mass) (qu every : Bool) :
    chosen ⊆ affordableOccupations price W ∧ target ≤ Real.log chosen.card ∧
      QG.ScalarModel.Comm.paid x M qu every m ε (Real.log chosen.card) := by
  refine ⟨hChosen.trans (groupedFilling_subset_affordable hPrice hUpper hCap), ?_,
    oneDateCompactOccupationPaid x b native hM S hS hNative hn hU hε hGraph hBudget qu every⟩
  rw [groupedFilling_card pop] at hRetain
  exact (add_le_add_iff_right loss).mp (hCount.trans hRetain)

end QG.Scalar.Laboratory
