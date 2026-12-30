import QG.Scalar.Measurements.Stations.QuantumFields.StationDoubledPlane

/-! The double vacuum orbit is preserved by exchange operators commuting
with the lifted one-copy commutant. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness
open QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private screenWeyl_neg from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private stationScreen_zero from QG.Scalar.Measurements.Stations.QuantumFields.StationDoubledPlane

set_option autoImplicit false

private theorem stationExchangeOrbit_mapClosedSpan {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {S : Set E} {T : Submodule ℂ K} (L : E →L[ℂ] K) (hT : IsClosed (T : Set K))
    (h : ∀ x ∈ S, L x ∈ T) : ∀ x ∈ (Submodule.span ℂ S).topologicalClosure, L x ∈ T :=
  (Submodule.span ℂ S).topologicalClosure_minimal
    (show Submodule.span ℂ S ≤ T.comap L.toLinearMap from Submodule.span_le.mpr h)
    (hT.preimage L.continuous)

/-- The paired vacuum stays in the closed span of paired translates by the
given screen subspace under an exchange commuting with both lifted commutants. -/
theorem stationExchangeOrbit {H R : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (J : Split H H R) (P : Submodule ℂ dialScreen) (W : Unitary R R)
    (hW : ∀ T : Op H, (∀ u ∈ P, Commute T (unitaryOp (screenWeyl F u))) →
      Commute (unitaryOp W) (J.left.pull T) ∧ Commute (unitaryOp W) (J.right.pull T)) :
    W (J.pair F.o F.o) ∈ (Submodule.span ℂ
      (Set.range fun p : P × P => J.pair (screenWeyl F p.1 F.o)
        (screenWeyl F p.2 F.o))).topologicalClosure := by
  let orbit (a : P) : H.E := screenWeyl F a F.o
  let N := (Submodule.span ℂ (Set.range orbit)).topologicalClosure
  let D := (Submodule.span ℂ (Set.range fun p : P × P => J.pair (orbit p.1) (orbit p.2))).topologicalClosure
  have hN : IsClosed (N : Set H.E) := Submodule.isClosed_topologicalClosure _
  have hD : IsClosed (D : Set R.E) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace N := hN.completeSpace_coe
  have hOrbit (a : P) : orbit a ∈ N :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))
  have hPreserve (a : dialScreen) (ha : a ∈ P) (x : H.E) (hx : x ∈ N) :
      screenWeyl F a x ∈ N := by
    apply stationExchangeOrbit_mapClosedSpan (unitaryOp (screenWeyl F a)) hN _ x hx
    rintro _ ⟨b, rfl⟩
    have hMul := DFunLike.congr_fun (stationScreenMul F a b) F.o
    change screenWeyl F a (orbit b) = QG.phase 1 (2 * (⟪a, (b : dialScreen)⟫_ℂ).im) •
      screenWeyl F (a + b) F.o at hMul
    change screenWeyl F a (orbit b) ∈ N
    rw [hMul]
    exact N.smul_mem _ (hOrbit ⟨a + b, P.add_mem ha b.property⟩)
  have hCommutes (a : dialScreen) (ha : a ∈ P) :
      Commute N.starProjection (unitaryOp (screenWeyl F a)) := by
    apply ContinuousLinearMap.ext
    intro x
    change N.starProjection (screenWeyl F a x) = screenWeyl F a (N.starProjection x)
    refine N.eq_starProjection_of_mem_orthogonal (hPreserve a ha _ (N.starProjection_apply_mem x)) ?_
    rw [← map_sub, Submodule.mem_orthogonal]
    intro y hy
    rw [← (screenWeyl F a).apply_symm_apply y, (screenWeyl F a).inner_map_map, screenWeyl_neg]
    exact (N.mem_orthogonal _).mp (N.sub_starProjection_mem_orthogonal x) _
      (hPreserve (-a) (P.neg_mem ha) y hy)
  have hPairMem (x y : H.E) (hx : x ∈ N) (hy : y ∈ N) : J.pair x y ∈ D := by
    apply stationExchangeOrbit_mapClosedSpan (pairWith J y) hD _ x hx
    rintro _ ⟨a, rfl⟩
    apply stationExchangeOrbit_mapClosedSpan (pairWith (swapLegs J) (orbit a)) hD _ y hy
    rintro _ ⟨b, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self (a, b)))
  let projection : Op R := J.left.pull N.starProjection * J.right.pull N.starProjection
  have hProjectionPair (x y : H.E) : projection (J.pair x y) =
      J.pair (N.starProjection x) (N.starProjection y) := by
    change (J.left.pull N.starProjection * J.right.pull N.starProjection) (J.pair x y) = _
    rw [mul_apply_eq_comp, J.second, J.first]
  have hProjectionMem (x : R.E) : projection x ∈ D := by
    apply stationExchangeOrbit_mapClosedSpan projection hD _ x ((totalSpan _).mp (pairTotal J) x)
    rintro _ ⟨⟨u, v⟩, rfl⟩
    rw [hProjectionPair]
    exact hPairMem _ _ (N.starProjection_apply_mem u) (N.starProjection_apply_mem v)
  have hZero : orbit 0 = F.o := by
    change unitaryOp (screenWeyl F 0) F.o = F.o
    rw [stationScreen_zero, one_apply_eq_self]
  have hVac : N.starProjection F.o = F.o :=
    N.starProjection_eq_self_iff.mpr (hZero ▸ hOrbit 0)
  obtain ⟨hLeft, hRight⟩ := hW N.starProjection hCommutes
  have hComm := DFunLike.congr_fun (hLeft.mul_right hRight).eq (J.pair F.o F.o)
  change W (projection (J.pair F.o F.o)) = projection (W (J.pair F.o F.o)) at hComm
  rw [hProjectionPair, hVac] at hComm
  change W (J.pair F.o F.o) ∈ D
  rw [hComm]
  exact hProjectionMem _


end QG.Scalar.Measurements.Stations
