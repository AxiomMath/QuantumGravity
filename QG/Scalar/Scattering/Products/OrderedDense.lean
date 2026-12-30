import QG.Scalar.Laboratory.Dials.DialOrderedSector
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
import QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity
import QG.Scalar.Scattering.Products.OrderedProductPair
import QG.Scalar.Scattering.Products.OrderedSeparation

/-! Approximation by ordered annular packets in the Cartesian sector norm. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private AmbientSector sectorRep sectorRep_memLp sectorInner_rep from QG.Boson.Completion
open private ambientWave ambientWave_rep ambient_eq sectorRep_smul
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private cartesian_add_sector cartesian_smul_sector from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private lowerClock_ordered_add lowerClock_ordered_smul
  from QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity

private def orderedLabels (c : Constants) (n : ℕ) : Submodule ℂ (Sector n) where
  carrier := {v | Ordered (cartesian c v)}
  zero_mem' := by
    change Ordered (cartesian c (0 : Sector n))
    have hZero : cartesian c (0 : Sector n) = 0 := by
      funext k i
      simp [cartesian]
    rw [hZero]
    exact ⟨fun _ => MemLp.zero', Eventually.of_forall fun k _ j => screen_zero (k j)⟩
  add_mem' := by
    intro u v hu hv
    change Ordered (cartesian c (u + v))
    rw [cartesian_add_sector]
    exact lowerClock_ordered_add hu hv
  smul_mem' := by
    intro z u hu
    change Ordered (cartesian c (z • u))
    rw [cartesian_smul_sector]
    exact lowerClock_ordered_smul z hu

private def orderedLabelPoint {c : Constants} {n : ℕ} (v : orderedLabels c n) :
    QG.Scalar.Laboratory.dialOrderedSpace n := by
  have hv : Ordered (cartesian c (v : Sector n)) := v.property
  refine ⟨ambientWave _ hv.1, ?_⟩
  filter_upwards [ambientWave_rep _ hv.1, hv.2] with k hWave hScreen
  simpa only [hWave] using hScreen

private theorem orderedLabelPoint_rep {c : Constants} {n : ℕ} (v : orderedLabels c n) :
    sectorRep (orderedLabelPoint v : AmbientSector n) =ᵐ[volume] cartesian c (v : Sector n) := by
  have hv : Ordered (cartesian c (v : Sector n)) := v.property
  exact ambientWave_rep _ hv.1

private def orderedLabelWave (c : Constants) (n : ℕ) :
    orderedLabels c n →ₗ[ℂ] QG.Scalar.Laboratory.dialOrderedSpace n where
  toFun := orderedLabelPoint
  map_add' v w := by
    apply Subtype.ext
    apply ambient_eq
    filter_upwards [orderedLabelPoint_rep (v + w), orderedLabelPoint_rep v, orderedLabelPoint_rep w,
      Lp.coeFn_add (orderedLabelPoint v : AmbientSector n) (orderedLabelPoint w : AmbientSector n)]
      with k hAdd hv hw hLp
    rw [hAdd]
    change cartesian c ((v : Sector n) + (w : Sector n)) k =
      sectorRep ((orderedLabelPoint v : AmbientSector n) + (orderedLabelPoint w : AmbientSector n)) k
    rw [cartesian_add_sector, Pi.add_apply, ← hv, ← hw]
    exact (congrArg WithLp.ofLp hLp).symm
  map_smul' z v := by
    apply Subtype.ext
    apply ambient_eq
    filter_upwards [orderedLabelPoint_rep (z • v), orderedLabelPoint_rep v,
      sectorRep_smul z (orderedLabelPoint v : AmbientSector n)] with k hSmul hv hLp
    rw [hSmul]
    change cartesian c (z • (v : Sector n)) k = sectorRep (z • (orderedLabelPoint v : AmbientSector n)) k
    simp only [cartesian_smul_sector, hLp, Pi.smul_apply, hv]

private theorem orderedLabelWave_norm {c : Constants} {n : ℕ} (v : orderedLabels c n) :
    ‖orderedLabelWave c n v‖ = normSector (cartesian c (v : Sector n)) := by
  let w : AmbientSector n := orderedLabelPoint v
  have hw : sectorRep w =ᵐ[volume] cartesian c (v : Sector n) := orderedLabelPoint_rep v
  change ‖w‖ = normSector (cartesian c (v : Sector n))
  rw [normSector, ← sectorInner_congr hw hw, sectorInner_rep]
  change ‖w‖ = Real.sqrt (RCLike.re ⟪w, w⟫_ℂ)
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _)]

/-- Invariant products of independent smooth annular packets approximate every
ordered label in its original Cartesian sector norm. -/
theorem ordered_dense (c : Constants) {n : ℕ} {u : Sector n} (hu : Ordered (cartesian c u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ Submodule.span ℂ {w : Sector n |
        ∃ g : Fin n → Amp, (∀ i, Annular (g i)) ∧ w = invariant c (productLabel g)},
      Ordered (cartesian c v) ∧ normSector (cartesian c (u - v)) < ε := by
  let P := Submodule.span ℂ {w : Sector n |
    ∃ g : Fin n → Amp, (∀ i, Annular (g i)) ∧ w = invariant c (productLabel g)}
  let W := (P.comap (orderedLabels c n).subtype).map (orderedLabelWave c n)
  have hOrthogonal : Wᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hZero : sectorRep (y : AmbientSector n) =ᵐ[volume] 0 := by
      apply ordered_zero_of_annular ⟨sectorRep_memLp (y : AmbientSector n), y.property⟩
      intro g hg
      let v : orderedLabels c n :=
        ⟨invariant c (productLabel g), ordered_productPacket c (fun i => (hg i).1)⟩
      have hv : v ∈ P.comap (orderedLabels c n).subtype := Submodule.subset_span ⟨g, hg, rfl⟩
      have hMem : orderedLabelWave c n v ∈ W := ⟨v, hv, rfl⟩
      have hRep : sectorRep (orderedLabelWave c n v : AmbientSector n) =ᵐ[volume] productLabel g :=
        (orderedLabelPoint_rep v).trans (ae_cartesian_invariant c (productLabel g))
      rw [← sectorInner_congr hRep EventuallyEq.rfl, sectorInner_rep]
      exact (W.mem_orthogonal y).mp hy (orderedLabelWave c n v) hMem
    have hRepZero : sectorRep (0 : AmbientSector n) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Spins n)) 2
        (volume : Measure (Shell n))] with k hk
      exact congrArg WithLp.ofLp hk
    rw [Submodule.mem_bot]
    exact Subtype.ext (ambient_eq (hZero.trans hRepZero.symm))
  have hDense : Dense (W : Set (QG.Scalar.Laboratory.dialOrderedSpace n)) := by
    rw [dense_iff_closure_eq]
    change (W.topologicalClosure : Set (QG.Scalar.Laboratory.dialOrderedSpace n)) = Set.univ
    rw [Submodule.topologicalClosure_eq_top_iff.mpr hOrthogonal]
    rfl
  let x : orderedLabels c n := ⟨u, hu⟩
  obtain ⟨y, hDist, hy⟩ := Metric.dense_iff.mp hDense (orderedLabelWave c n x) ε hε
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).mp hy
  refine ⟨v, hv, v.property, ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← map_sub, orderedLabelWave_norm] at hDist
  exact hDist

end QG.Scalar.Scattering
