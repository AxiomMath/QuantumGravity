import QG.Scalar.BlackHoles.Records.Memory.JoinDigitPriceChart
import QG.Scalar.BlackHoles.Records.Memory.JoinSpectralCarrier
import QG.Scalar.BlackHoles.Records.Memory.JoinFixedNumberRotation

/-! Spectral Gibbs pricing on the actual charged join carrier. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {ι : Type} [Fintype ι]

/-- Decompose the finite number cutoff into its fixed-number sectors. -/
def cappedNumberDegreeEquiv (N : ℕ) :
    CappedNumberString ι N ≃ Σ m : Fin (N + 1), FixedNumberString ι m.val where
  toFun a :=
    ⟨⟨∑ j, (a.val j).val, Nat.lt_succ_of_le a.property⟩,
      ⟨fun j => (a.val j).val, Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ => Finset.mem_univ _⟩⟩⟩
  invFun a :=
    have he : (∑ j, a.2.val j) = a.1.val := (Finset.mem_piAntidiag.mp a.2.property).1
    ⟨fun j => ⟨a.2.val j, ((Finset.single_le_sum (fun k _ => Nat.zero_le (a.2.val k))
      (Finset.mem_univ j)).trans_eq he).trans_lt a.1.isLt⟩, he.trans_le (Nat.le_of_lt_succ a.1.isLt)⟩
  left_inv a := Subtype.ext (funext fun j => Fin.ext rfl)
  right_inv a := by
    rcases a with ⟨m, a⟩
    have he : (∑ j, a.val j) = m.val := (Finset.mem_piAntidiag.mp a.property).1
    refine Sigma.ext (Fin.ext he) ?_
    refine (Subtype.heq_iff_coe_eq (fun k => ?_)).mpr rfl
    change k ∈ Finset.piAntidiag Finset.univ (∑ j, a.val j) ↔
      k ∈ Finset.piAntidiag Finset.univ m.val
    rw [he]

private def registerSector {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (v : (Register (Σ i, J i)).E) (i : I) : (Register (J i)).E :=
  WithLp.toLp 2 (fun j => v.ofLp ⟨i, j⟩)

private def registerSectorMap {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (U : ∀ i, Unitary (Register (J i)) (Register (J i))) (v : (Register (Σ i, J i)).E) :
    (Register (Σ i, J i)).E :=
  WithLp.toLp 2 (fun j => (U j.1 (registerSector v j.1)).ofLp j.2)

private theorem registerSector_map {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (U : ∀ i, Unitary (Register (J i)) (Register (J i))) (v : (Register (Σ i, J i)).E) (i : I) :
    registerSector (registerSectorMap U v) i = U i (registerSector v i) := rfl

private def registerSectorUnitary {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (U : ∀ i, Unitary (Register (J i)) (Register (J i))) :
    Unitary (Register (Σ i, J i)) (Register (Σ i, J i)) := by
  have hs {x y : (Register (Σ i, J i)).E} : ⟪x, y⟫_ℂ = ∑ i, ⟪registerSector x i, registerSector y i⟫_ℂ := by
    simp only [PiLp.inner_apply, registerSector]
    rw [Fintype.sum_sigma]
  let inverse := fun i => (U i).symm
  let V : (Register (Σ i, J i)).E ≃ₗ[ℂ] (Register (Σ i, J i)).E := {
    toFun := registerSectorMap U
    invFun := registerSectorMap inverse
    left_inv := by
      intro v
      apply PiLp.ext
      rintro ⟨i, j⟩
      change ((U i).symm (registerSector (registerSectorMap U v) i)).ofLp j = v.ofLp ⟨i, j⟩
      rw [registerSector_map, LinearIsometryEquiv.symm_apply_apply]
      rfl
    right_inv := by
      intro v
      apply PiLp.ext
      rintro ⟨i, j⟩
      change (U i (registerSector (registerSectorMap inverse v) i)).ofLp j = v.ofLp ⟨i, j⟩
      rw [registerSector_map, LinearIsometryEquiv.apply_symm_apply]
      rfl
    map_add' := by
      intro v w
      apply PiLp.ext
      rintro ⟨i, j⟩
      change (U i (registerSector v i + registerSector w i)).ofLp j =
        (U i (registerSector v i) + U i (registerSector w i)).ofLp j
      rw [map_add]
    map_smul' := by
      intro c v
      apply PiLp.ext
      rintro ⟨i, j⟩
      change (U i (c • registerSector v i)).ofLp j = (c • U i (registerSector v i)).ofLp j
      rw [map_smul] }
  apply V.isometryOfInner
  intro v w
  change ⟪registerSectorMap U v, registerSectorMap U w⟫_ℂ = ⟪v, w⟫_ℂ
  rw [hs, hs (x := v)]
  exact Finset.sum_congr rfl fun i _ => by rw [registerSector_map, registerSector_map, (U i).inner_map_map]

/-- Read one fixed total-number block of the finite occupation space. -/
def cappedNumberSector (N : ℕ) (m : Fin (N + 1))
    (v : (Register (CappedNumberString ι N)).E) : (Register (FixedNumberString ι m.val)).E :=
  registerSector (registerNumberRelabel (cappedNumberDegreeEquiv N) v) m

/-- The direct sum of the symmetric powers preserves the finite total
cutoff and lifts the one-particle rotation on each sector. -/
def cappedNumberUnitary (N : ℕ) (U : Unitary (Register ι) (Register ι)) :
    Unitary (Register (CappedNumberString ι N)) (Register (CappedNumberString ι N)) :=
  let S := registerNumberRelabel (cappedNumberDegreeEquiv (ι := ι) N)
  let V := registerSectorUnitary (fun m : Fin (N + 1) => (fixedNumberUnitary_exists m.val U).choose)
  (S.trans V).trans S.symm

theorem cappedNumberUnitary_sector_apply (N : ℕ) (m : Fin (N + 1))
    (U : Unitary (Register ι) (Register ι)) (v : (Register (CappedNumberString ι N)).E) :
    cappedNumberSector N m (cappedNumberUnitary N U v) =
      (fixedNumberUnitary_exists m.val U).choose (cappedNumberSector N m v) := by
  let S := registerNumberRelabel (cappedNumberDegreeEquiv (ι := ι) N)
  let T := fun m : Fin (N + 1) => (fixedNumberUnitary_exists m.val U).choose
  change registerSector (S (S.symm (registerSectorMap T (S v)))) m = _
  rw [S.apply_symm_apply, registerSector_map]
  rfl

theorem cappedNumberUnitary_sector (N : ℕ) (m : Fin (N + 1))
    (U : Unitary (Register ι) (Register ι))
    (v : (Register (CappedNumberString ι N)).E) (z : (Register ι).E)
    (hv : cappedNumberSector N m v = fixedNumberPower m.val z) :
    cappedNumberSector N m (cappedNumberUnitary N U v) = fixedNumberPower m.val (U z) := by
  rw [cappedNumberUnitary_sector_apply, hv]
  exact (fixedNumberUnitary_exists m.val U).choose_spec z

private def registerSumUnitary {I F : Type} [Fintype I] [Fintype F]
    (U : Unitary (Register I) (Register I)) :
    Unitary (Register (I ⊕ F)) (Register (I ⊕ F)) :=
  let S := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℂ) 2 (fun _ : I ⊕ F => ℂ)
  let E := U.withLpProdCongr 2 (LinearIsometryEquiv.refl ℂ (Register F).E)
  (S.trans E).trans S.symm

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

set_option maxHeartbeats 1000000 in
/-- A basis change on the full charged carrier. It acts by the lifted
one-particle rotation on the entire capped part and by identity on flags. -/
def joinSpectralUnitary (V : Run Q r)
    (U : Unitary (Register ↥(joinOnlyPart Q)) (Register ↥(joinOnlyPart Q))) :
    Unitary (Register ↥(centralFinalCutLabels V (joinOnlyPart Q)))
      (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))) := by
  letI : DecidableEq ↥(joinOnlyPart Q) := Classical.decEq _
  let S := registerNumberRelabel (joinNumberEquiv V)
  exact (S.trans (registerSumUnitary (cappedNumberUnitary V.oldReceipt.cap U))).trans S.symm

/-- A basis for the entropy estimate on the fixed physical cut. Its
ordinary vectors have been rotated to the supplied one-particle frame. -/
def joinSpectralBasis (V : Run Q r)
    (U : Unitary (Register ↥(joinOnlyPart Q)) (Register ↥(joinOnlyPart Q))) :
    OrthonormalBasis ↥(centralFinalCutLabels V (joinOnlyPart Q)) ℂ
      (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))).E :=
  (EuclideanSpace.basisFun _ ℂ).map (joinSpectralUnitary V U)

/-- The occupation-box partition bound feeds the entropy inequality in
the rotated basis of the same charged carrier. The physical input is the
mean of the mounted, generally non-diagonal price. -/
theorem joinOnly_entropy_le_spectralGibbs (V : Run Q r)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    (U : Unitary (Register ↥(joinOnlyPart Q)) (Register ↥(joinOnlyPart Q)))
    {κ : Type} (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q))
    {price : ι → ℝ} (hp : ∀ j, 1 ≤ price j)
    (flag : ↥(joinCountOverflowLabels V) → ℝ) {β : ℝ} (hβ : 1 ≤ β) :
    let S := joinOnlyPart Q
    let cost := joinGibbsPrice (joinGibbsDigitChart V axes) price flag
    let test := joinGibbsMountedPrice V (joinSpectralBasis V U) cost
    ∃ t, V.read.d.size ν S t ∧
      t ≤ β * (ν.read (V.read.d.read S test)).re +
        (2 * Real.exp (1 - β) * (∑ j, Real.exp (-price j)) +
          Real.log (joinAuxiliaryDigits V axes).card +
          Real.log (1 + ∑ j, Real.exp (-(β * flag j)))) := by
  let L := centralFinalCutLabels V (joinOnlyPart Q)
  let _ : Nonempty ↥L := by
    let a := cut (joinOnlyPart Q) (zeroTapeString Q.tape)
    have ha : cutNumber (joinOnlyPart Q) a = 0 := by
      simp [a, cutNumber, Canonical.BodyLaunch.cut, zeroTapeString]
    exact ⟨⟨a, Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha.trans_le (Nat.zero_le _)⟩)⟩⟩
  let _ : Nonempty ↥(joinAuxiliaryDigits V axes) :=
    (joinAuxiliaryDigits_nonempty V axes).to_subtype
  obtain ⟨t, ht, hbound⟩ := joinOnly_entropy_le_gibbs V hν (joinSpectralBasis V U)
    (joinGibbsPrice (joinGibbsDigitChart V axes) price flag) β
  refine ⟨t, ht, hbound.trans (add_le_add_right ?_ _)⟩
  simpa only [Fintype.card_coe] using joinGibbs_partition_log_le
    (joinGibbsDigitChart V axes) hp flag hβ

end QG.Scalar.Records
