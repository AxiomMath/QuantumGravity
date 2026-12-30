import QG.Scalar.Measurements.Stations.Pulses.StationBankInvariant

/-! A closed flag bank with bounded total occupation in each disjoint group. -/

noncomputable section
open Set
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Canonical FlagStock
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private stationFree_adjoint from QG.Scalar.Measurements.Stations.Pulses.StationBankInvariant

set_option autoImplicit false

variable {ι Group : Type}

def StationOccupation (groups : Group → Finset ι) (cap : Group → ℕ) (n : ι → ℕ) : Prop :=
  ∀ g, (∑ i ∈ groups g, n i) ≤ cap g

theorem stationOccupation_zero (groups : Group → Finset ι) (cap : Group → ℕ) :
    StationOccupation groups cap 0 := by
  intro g
  simp

theorem stationOccupation_replace {groups : Group → Finset ι} {cap : Group → ℕ}
    (hGroups : Pairwise fun g l => Disjoint (groups g) (groups l))
    {a b : ι → ℕ} {g : Group} (hb : StationOccupation groups cap b)
    (ha : (∑ i ∈ groups g, a i) ≤ cap g) :
    StationOccupation groups cap (maskReplace b a (groups g)) := by
  intro l
  by_cases h : l = g
  · subst l
    convert ha using 1
    exact Finset.sum_congr rfl fun i hi => by simp [maskReplace, hi]
  · convert hb l using 1
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold maskReplace
    split_ifs with hm
    · exact False.elim (Finset.disjoint_left.mp (hGroups h) hi hm)
    · rfl

variable {c : Constants} {x : Realized c} {w : Field x}
  {Key : Type} [Fintype Group]
  {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))}
  {L : ℝ} {A : Incoming R} {key : Group → Key}
  {F : ∀ i, StationFlags.Flag P R (key i) L} {E : ∀ i, StationFlags.Exit (F i)}

def stationOccupationColumns (B : Bank A key F E) (groups : Group → Finset ι)
    (cap : Group → ℕ) : Set P.equipment.E :=
  {v | ∃ n y z, StationOccupation groups cap n ∧ Valid key y ∧ v = B.column n y z}

def stationOccupationSpace (B : Bank A key F E) (groups : Group → Finset ι)
    (cap : Group → ℕ) : Submodule ℂ P.equipment.E :=
  (Submodule.span ℂ (stationOccupationColumns B groups cap)).topologicalClosure

instance (B : Bank A key F E) (groups : Group → Finset ι) (cap : Group → ℕ) :
    CompleteSpace (stationOccupationSpace B groups cap) :=
  (Submodule.span ℂ (stationOccupationColumns B groups cap)).isClosed_topologicalClosure.completeSpace_coe

theorem stationOccupation_column_mem (B : Bank A key F E) {groups : Group → Finset ι}
    {cap : Group → ℕ} {n : ι → ℕ} {y : Key → Bool} (hn : StationOccupation groups cap n)
    (hy : Valid key y) (z : A.idle.E) :
    B.column n y z ∈ stationOccupationSpace B groups cap :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, y, z, hn, hy, rfl⟩)

private theorem occupation_projection_selfAdjoint (S : Submodule ℂ P.equipment.E)
    [S.HasOrthogonalProjection] : IsSelfAdjoint (P.split.right.pull S.starProjection) := by
  change (P.split.right.pull S.starProjection).adjoint = P.split.right.pull S.starProjection
  rw [← pullAdjoint P.split.right.toOperation, (isSelfAdjoint_starProjection S).adjoint_eq]

private theorem occupation_joint_fixes (B : Bank A key F E)
    (groups : Group → Finset ι) (cap : Group → ℕ)
    {α : Type} {f : α → x.H.E} (hf : Total f) (V : Op P.H)
    (h : ∀ i n y z, StationOccupation groups cap n → Valid key y →
      let Q := P.split.right.pull (stationOccupationSpace B groups cap).starProjection
      Q (V (P.split.pair (f i) (B.column n y z))) =
        V (P.split.pair (f i) (B.column n y z))) :
    let Q := P.split.right.pull (stationOccupationSpace B groups cap).starProjection
    Q * (V * Q) = V * Q := by
  let S := stationOccupationSpace B groups cap
  let Q := P.split.right.pull S.starProjection
  have ht : Total (fun v : P.equipment.E => v) := (totalSpan _).mpr (by simp)
  apply onTotal (pair_total_of_total P.split hf ht)
  rintro ⟨i, e⟩
  change Q (V (Q (P.split.pair (f i) e))) = V (Q (P.split.pair (f i) e))
  rw [show Q (P.split.pair (f i) e) = P.split.pair (f i) (S.starProjection e) from P.split.second _ _ _]
  let W := (Q - 1).comp (V.comp (pairWith (QG.Scalar.Records.swapLegs P.split) (f i)))
  have hz : MapsTo W (S : Set P.equipment.E) (⊥ : Submodule ℂ P.H.E) := by
    apply stationClosedSpan_mapsTo (stationOccupationColumns B groups cap) W ⊥ isClosed_singleton
    rintro _ ⟨n, y, z, hn, hy, rfl⟩
    change Q (V (P.split.pair (f i) (B.column n y z))) -
      V (P.split.pair (f i) (B.column n y z)) = 0
    exact sub_eq_zero.mpr (h i n y z hn hy)
  exact sub_eq_zero.mp (show W (S.starProjection e) = 0 from hz (S.starProjection_apply_mem e))

theorem stationOccupation_free_commutes (B : Bank A key F E)
    (groups : Group → Finset ι) (cap : Group → ℕ) (t : ℝ) :
    Commute (P.split.right.pull (stationOccupationSpace B groups cap).starProjection)
      (unitaryOp (P.free t)) := by
  let S := stationOccupationSpace B groups cap
  let Q := P.split.right.pull S.starProjection
  have ht : Total (fun v : x.H.E => v) := (totalSpan _).mpr (by simp)
  have hFix (s : ℝ) : Q * (unitaryOp (P.free s) * Q) = unitaryOp (P.free s) * Q := by
    apply occupation_joint_fixes B groups cap ht
    intro v n y z hn hy
    change Q (P.free s (P.split.pair v (B.column n y z))) = P.free s (P.split.pair v (B.column n y z))
    have hb : P.A.bounded (forward c.hbar s) (B.column n y z) =
        cis (-s * levelEnergy F E y / L) • B.column n y (A.spectrum.bounded (forward c.hbar s) z) :=
      B.free y hy n z s
    rw [P.action, hb]
    change P.split.right.pull S.starProjection (P.split.pair _ _) = _
    rw [P.split.second, map_smul, S.starProjection_eq_self_iff.mpr (stationOccupation_column_mem B hn hy _)]
  apply stationProjection_commutes_of_reduces (occupation_projection_selfAdjoint S) (hFix t)
  rw [stationFree_adjoint]
  exact hFix (-t)

theorem stationOccupation_cut_commutes (B : Bank A key F E) (T : OscFrame w ι)
    {groups : Group → Finset ι} {cap : Group → ℕ}
    (hGroups : Pairwise fun g l => Disjoint (groups g) (groups l))
    {g : Group} {K : ℕ} {sharp cut : Op P.H} (hK : K ≤ cap g)
    (X : B.Exchange T (groups g) g K sharp cut) (hCut : IsSelfAdjoint cut) :
    Commute (P.split.right.pull (stationOccupationSpace B groups cap).starProjection) cut := by
  let S := stationOccupationSpace B groups cap
  have ht : Total (fun p : (ι → ℕ) × T.rem.E => T.V p.1 p.2) := by
    apply (totalSpan _).mpr
    rw [show range (fun p : (ι → ℕ) × T.rem.E => T.V p.1 p.2) = ⋃ a, range (T.V a) from by
      ext v
      simp only [mem_range, Prod.exists, mem_iUnion]]
    exact T.total
  have hFix : let Q := P.split.right.pull S.starProjection
      Q * (cut * Q) = cut * Q := by
    apply occupation_joint_fixes B groups cap ht
    rintro ⟨a, v⟩ n y z hn hy
    dsimp only
    rw [X.cutAction y hy]
    split
    · rename_i h
      rw [X.sharpAction y hy, P.split.second, S.starProjection_eq_self_iff.mpr
        (stationOccupation_column_mem B (stationOccupation_replace hGroups hn (h.1.trans hK)) (valid_flip hy g) _)]
    · exact map_zero _
  apply stationProjection_commutes_of_reduces (occupation_projection_selfAdjoint S) hFix
  rw [hCut.star_eq]
  exact hFix

end QG.Scalar.Measurements.Stations
