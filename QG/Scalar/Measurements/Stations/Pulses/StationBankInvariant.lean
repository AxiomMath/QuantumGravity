import QG.Canonical.FlagStock
import QG.Scalar.Integration.Operations.Admission
import QG.Scalar.Laboratory.Paths.PathCoordinateJoin
import QG.Scalar.Measurements.Stations.Writing.StationBankInvariantEvolution

/-! The closed occupied bank is invariant under the free wait and each cut. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Witness QG.Recognition QG.Canonical FlagStock
open private closedSpanProjection from QG.Canonical.FlagStock
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

set_option autoImplicit false

/-- A continuous operator maps a closed span into a closed subspace once
it does so on the generating set. -/
theorem stationClosedSpan_mapsTo {H K : Hilbert} (s : Set H.E) (C : Between H K)
    (M : Submodule ℂ K.E) (hM : IsClosed (M : Set K.E)) (h : ∀ v ∈ s, C v ∈ M) :
    MapsTo C ((Submodule.span ℂ s).topologicalClosure : Set H.E) M := by
  have hspan : Submodule.span ℂ s ≤ M.comap C.toLinearMap := Submodule.span_le.mpr h
  exact closure_minimal hspan (hM.preimage C.continuous)

/-- Invariance for an operator and its adjoint yields reduction by a
self-adjoint projection. -/
theorem stationProjection_commutes_of_reduces {H : Hilbert} {Q C : Op H}
    (hQ : IsSelfAdjoint Q) (hC : Q * (C * Q) = C * Q)
    (hAdj : Q * (star C * Q) = star C * Q) : Commute Q C := by
  have h := congrArg star hAdj
  simp only [star_mul, hQ.star_eq, star_star] at h
  change Q * C = C * Q
  rw [← h, mul_assoc, hC]

private theorem stationFree_adjoint {c : Constants} {x : Realized c} (P : Apparatus x) (t : ℝ) :
    star (unitaryOp (P.free t)) = unitaryOp (P.free (-t)) := by
  rw [show star (unitaryOp (P.free t)) = unitaryOp (P.free t).symm from
    LinearIsometryEquiv.adjoint_eq_symm (P.free t)]
  congr 1
  ext v
  apply (P.free t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, QG.Scalar.Integration.apparatus_free_add,
    add_neg_cancel, QG.Scalar.Integration.apparatus_free_zero]

private theorem stationStarProjection_commutes {H : Hilbert} (K : Submodule ℂ H.E)
    [K.HasOrthogonalProjection] (C : Op H) (h : MapsTo C K K)
    (hAdj : MapsTo (⇑(star C : Op H)) K K) :
    Commute K.starProjection C := by
  apply stationProjection_commutes_of_reduces (isSelfAdjoint_starProjection K)
  · apply ContinuousLinearMap.ext
    intro v
    exact K.starProjection_eq_self_iff.mpr (h (K.starProjection_apply_mem v))
  · apply ContinuousLinearMap.ext
    intro v
    exact K.starProjection_eq_self_iff.mpr (hAdj (K.starProjection_apply_mem v))

/-- Any closed subspace left invariant by each signed free wait and each
self-adjoint drive remains invariant on every prefix of the ordered run. -/
theorem stationEvolved_preservesSubspace {c : Constants} {x : Realized c} {P : Apparatus x}
    {V : ℝ → Op P.H} {a b : ℝ} {U : ℝ → Unitary P.H P.H}
    (hU : Evolved P V a b U) {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (K : Submodule ℂ P.H.E) [K.HasOrthogonalProjection]
    (hFree : ∀ t, MapsTo (P.free t) K K) (hDrive : ∀ t ∈ Icc a b, MapsTo (V t) K K)
    {t : ℝ} (ht : t ∈ Icc a b) : MapsTo (U t) K K := by
  have hQF (s : ℝ) : Commute K.starProjection (unitaryOp (P.free s)) := by
    apply stationStarProjection_commutes K _ (hFree s)
    rw [stationFree_adjoint]
    exact hFree (-s)
  have hQV (s : ℝ) (hs : s ∈ Icc a b) : Commute K.starProjection (V s) := by
    apply stationStarProjection_commutes K _ (hDrive s hs)
    rw [(hU.2.1 s hs).star_eq]
    exact hDrive s hs
  intro v hv
  apply K.starProjection_eq_self_iff.mp
  have h := DFunLike.congr_fun (stationEvolved_commutes hU hB hBound K.starProjection hQF hQV ht).eq v
  change K.starProjection (U t v) = U t (K.starProjection v) at h
  simpa only [K.starProjection_eq_self_iff.mpr hv] using h

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key Group : Type} [Fintype Group]
  {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))} {L : ℝ}
  {A : Incoming R} {key : Group → Key} {F : ∀ i, StationFlags.Flag P R (key i) L}
  {E : ∀ i, StationFlags.Exit (F i)}

private def bankGenerators (B : Bank A key F E) : Set P.equipment.E :=
  {v | ∃ n y z, Valid key y ∧ v = B.column n y z}

private theorem bankProjection_selfAdjoint (B : Bank A key F E) :
    IsSelfAdjoint B.projection := by
  unfold Bank.projection closedSpanProjection
  exact isSelfAdjoint_starProjection _

theorem stationBankProjection_le_one (B : Bank A key F E) : B.projection ≤ 1 := by
  unfold Bank.projection closedSpanProjection
  exact (show IsStarProjection _ from
    ⟨Submodule.isIdempotentElem_starProjection _, isSelfAdjoint_starProjection _⟩).le_one

theorem stationIncomingProjection_le_bank (B : Bank A key F E) : A.projection ≤ B.projection := by
  unfold Incoming.projection Bank.projection closedSpanProjection
  apply Submodule.starProjection_le_starProjection_iff.mpr
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨n, z, rfl⟩
  exact ⟨n, fun _ => true, z, fun _ _ => rfl, (B.incoming_column n z).symm⟩

private theorem bankJointProjection_selfAdjoint (B : Bank A key F E) :
    IsSelfAdjoint (P.split.right.pull B.projection) := by
  change (P.split.right.pull B.projection).adjoint = P.split.right.pull B.projection
  rw [← pullAdjoint P.split.right.toOperation, (bankProjection_selfAdjoint B).adjoint_eq]

private theorem bankJointProjection_fixes_of_columns (B : Bank A key F E)
    {α : Type} {f : α → x.H.E} (hf : Total f) (C : Op P.H)
    (h : ∀ i n y z, Valid key y →
      let Q := P.split.right.pull B.projection
      Q (C (P.split.pair (f i) (B.column n y z))) = C (P.split.pair (f i) (B.column n y z))) :
    let Q := P.split.right.pull B.projection
    Q * (C * Q) = C * Q := by
  let Q := P.split.right.pull B.projection
  let S := bankGenerators B
  let M := (Submodule.span ℂ S).topologicalClosure
  let : CompleteSpace M := (Submodule.span ℂ S).isClosed_topologicalClosure.completeSpace_coe
  have ht : Total (fun v : P.equipment.E => v) := (totalSpan _).mpr (by simp)
  apply onTotal (pair_total_of_total P.split hf ht)
  rintro ⟨i, e⟩
  change Q (C (Q (P.split.pair (f i) e))) = C (Q (P.split.pair (f i) e))
  rw [show Q (P.split.pair (f i) e) = P.split.pair (f i) (B.projection e) from P.split.second _ _ _]
  let D := C.comp (pairWith (QG.Scalar.Records.swapLegs P.split) (f i))
  let W := (Q - 1).comp D
  have hz : MapsTo W (M : Set P.equipment.E) (⊥ : Submodule ℂ P.H.E) := by
    apply stationClosedSpan_mapsTo S W ⊥ isClosed_singleton
    rintro _ ⟨n, y, z, hy, rfl⟩
    change Q (C (P.split.pair (f i) (B.column n y z))) -
      C (P.split.pair (f i) (B.column n y z)) = 0
    exact sub_eq_zero.mpr (h i n y z hy)
  have he : B.projection e ∈ M := M.starProjection_apply_mem e
  exact sub_eq_zero.mp (show W (B.projection e) = 0 from hz he)

theorem stationBank_free_commutes (B : Bank A key F E) (t : ℝ) :
    Commute (P.split.right.pull B.projection) (unitaryOp (P.free t)) := by
  let Q := P.split.right.pull B.projection
  have ht : Total (fun v : x.H.E => v) := (totalSpan _).mpr (by simp)
  have hFix (s : ℝ) : Q * (unitaryOp (P.free s) * Q) = unitaryOp (P.free s) * Q := by
    apply bankJointProjection_fixes_of_columns B ht
    intro v n y z hy
    change Q (P.free s (P.split.pair v (B.column n y z))) = P.free s (P.split.pair v (B.column n y z))
    have hb : P.A.bounded (forward c.hbar s) (B.column n y z) =
        cis (-s * levelEnergy F E y / L) • B.column n y (A.spectrum.bounded (forward c.hbar s) z) :=
      B.free y hy n z s
    rw [P.action, hb]
    change P.split.right.pull B.projection (P.split.pair _ _) = _
    rw [P.split.second, map_smul, B.projection_column hy]
  apply stationProjection_commutes_of_reduces (bankJointProjection_selfAdjoint B) (hFix t)
  rw [stationFree_adjoint]
  exact hFix (-t)

theorem stationBank_cut_commutes (B : Bank A key F E) (T : OscFrame w ι)
    {I : Finset ι} {i : Group} {cap : ℕ} {sharp cut : Op P.H}
    (X : B.Exchange T I i cap sharp cut) (hCut : IsSelfAdjoint cut) :
    Commute (P.split.right.pull B.projection) cut := by
  have ht : Total (fun p : (ι → ℕ) × T.rem.E => T.V p.1 p.2) := by
    apply (totalSpan _).mpr
    rw [show range (fun p : (ι → ℕ) × T.rem.E => T.V p.1 p.2) = ⋃ a, range (T.V a) from by
      ext v
      simp only [mem_range, Prod.exists, mem_iUnion]]
    exact T.total
  have hFix : let Q := P.split.right.pull B.projection
      Q * (cut * Q) = cut * Q := by
    apply bankJointProjection_fixes_of_columns B ht
    rintro ⟨a, v⟩ n y z hy
    dsimp only
    rw [X.cutAction y hy]
    split
    · rw [X.sharpAction y hy, P.split.second, B.projection_column (valid_flip hy i)]
    · exact map_zero _
  apply stationProjection_commutes_of_reduces (bankJointProjection_selfAdjoint B) hFix
  rw [hCut.star_eq]
  exact hFix

end QG.Scalar.Measurements.Stations
