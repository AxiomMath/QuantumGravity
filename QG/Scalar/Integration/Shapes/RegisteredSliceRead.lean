import QG.Scalar.Integration.Emission.RegisteredPolygonLevels
import QG.Scalar.Integration.Emission.RegisteredColumnActions
import QG.Scalar.Integration.Emission.RegisteredSliceSum

/-! Assemble the positive column from its actual spectral events, with
all estimates made on the raw placement before the common field. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH Canonical Recognition
open QG.Scalar.Microscopic.PhysicalClockResolution (AngularActions)
open QG.Scalar.Microscopic.PhysicalPolygonRead (IsOccupied)
open private clockProjection_mul spectrumProject from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private occupied_neg from QG.Scalar.Integration.Emission.RegisteredPolygonActions
open private inner_eq_zero_of_sums from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies x IZ C₀ N)
    (R : ℕ → Spectral x.H QG.Scalar.Microscopic.PhysicalClockFactor.Label) (P : ℕ → Op x.H)

def keyCut (j : ℕ) (q : D.Key) : Op x.H := (R j).P ({D.s q} ×ˢ univ) * P j

/-- These tests are only on the individual positive slice. The
off-key and off-dyad tests use the physical charts and the labels. -/
structure PositiveSlices where
  put : D.Key → Op x.H
  contract : ∀ q v, D.keyCut R P (D.s q).1 q v = v → ‖put q v‖ ≤ ‖v‖
  read : ∀ q v, D.keyCut R P (D.s q).1 q v = v →
    put q v ∈ closure (Submodule.span ℂ (D.waves 0 (D.s q).1) : Set x.H.E)
  occupied : ∀ q v, D.keyCut R P (D.s q).1 q v = v →
    IsOccupied (D.chart q) (put q v)
  reflected : ∀ q u v, D.keyCut R P (D.s q).1 q u = u → D.keyCut R P (D.s q).1 q v = v →
    ⟪put q u, x.θ.boundary.symmetry.mate (put q v)⟫_ℂ = 0
  actions : ∀ q, AngularActions (x := x) (put q * D.keyCut R P (D.s q).1 q)

variable {D R P} (L : D.PositiveSlices R P)

def PositiveSlices.output (j : ℕ) (q : D.Key) : Op x.H := L.put q * D.keyCut R P j q

private theorem sum_actions {ι : Type} {Y : ι → Op x.H} {T : Op x.H}
    (hs : ∀ v, HasSum (fun q => Y q v) (T v))
    (hy : ∀ q, AngularActions (x := x) (Y q)) : AngularActions (x := x) T := by
  have comm (A : Op x.H) (h : ∀ q, Function.Commute (Y q) A) : Function.Commute T A := by
    intro v
    exact (hs (A v)).unique (((hs v).mapL A).congr_fun (fun q => h q v))
  exact ⟨fun U hU => ContinuousLinearMap.ext
    (comm _ (fun q v => DFunLike.congr_fun ((hy q).momentum U hU).eq v)),
    comm (unitaryOp x.θ.boundary.symmetry.sign) (fun q => (hy q).scalar),
    fun A hA => comm (unitaryOp (x.F.boost A)) (fun q => (hy q).rotation A hA)⟩

variable (hp : ∀ j, Body.project (P j))
    (cuts : ∀ j U, MeasurableSet U → Commute (P j) ((R j).P U))
    (labels : ∀ j v, ∀ᵐ y ∂(R j).law v, y.1.1 = j)

include labels in
private theorem wrong_dyad (j : ℕ) (q : D.Key) (hj : j ≠ (D.s q).1) : D.keyCut R P j q = 0 := by
  let U : Set QG.Scalar.Microscopic.PhysicalClockFactor.Label := {D.s q} ×ˢ univ
  have hm : MeasurableSet U := (measurableSet_singleton _).prod MeasurableSet.univ
  apply ContinuousLinearMap.ext
  intro v
  apply (lawZero (R j) hm (P j v)).mp
  have h : ∀ᵐ y ∂(R j).law (P j v), y ∉ U := by
    filter_upwards [labels j (P j v)] with y hy hmem
    exact hj (hy.symm.trans (congrArg Prod.fst (mem_singleton_iff.mp hmem.1)))
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h

include hp cuts labels in
private theorem own_slice (j : ℕ) (q : D.Key) (v : x.H.E) :
    D.keyCut R P (D.s q).1 q (D.keyCut R P j q v) = D.keyCut R P j q v := by
  by_cases hj : j = (D.s q).1
  · subst j
    have hm : MeasurableSet ({D.s q} ×ˢ (univ : Set ℝ)) :=
      (measurableSet_singleton _).prod MeasurableSet.univ
    exact DFunLike.congr_fun (clockProjection_mul (spectrumProject (R _) hm)
      (hp _) (cuts _ _ hm).symm).2 v
  · rw [wrong_dyad (D := D) (P := P) labels j q hj, zero_apply, map_zero]

include hp cuts labels in
theorem PositiveSlices.exists_positive (one : Function.Injective D.s) (j : ℕ) :
    ∃ T : Op x.H, (∀ v, HasSum (fun q => L.output j q v) (T v) ∧ ‖T v‖ ≤ ‖P j v‖) ∧
      (∀ u v, ⟪T u, x.θ.boundary.symmetry.mate (T v)⟫_ℂ = 0) ∧
      (∀ v, paired x T v ∈ closure (Submodule.span ℂ (D.waves 0 j) : Set x.H.E)) ∧
      EmissionCovariance.Data (x := x) (paired x T) := by
  have own := own_slice (D := D) hp cuts labels j
  have occ (q : D.Key) (v : x.H.E) : IsOccupied (D.chart q) (L.output j q v) :=
    L.occupied q _ (own q v)
  have off : Pairwise fun q q' => ∀ u v, ⟪L.output j q u, L.output j q' v⟫_ℂ = 0 :=
    fun {q q'} h u v => QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.occupied_inner_eq_zero _ _
      (D.readsTT q) (D.readsTT q') (D.separate h) (occ q u) (occ q' v)
  obtain ⟨T, hT⟩ := exists_sliceSum D.s one (R j) (P j) (hp j) (L.output j)
    (fun q v => L.contract q _ (own q v)) off
  refine ⟨T, hT, ?_, ?_, paired_covariance (sum_actions (fun v => (hT v).1) ?_)⟩
  · intro u v
    let M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
    apply inner_eq_zero_of_sums x (hT u).1 ((hT v).1.map M.toLinearMap.toAddMonoidHom M.continuous)
    intro q q'
    by_cases h : q = q'
    · subst q'
      exact L.reflected q _ _ (own q u) (own q v)
    · refine QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.occupied_inner_eq_zero _ _
        (D.readsTT q) (D.readsTT q') (D.separate h) (occ q u) ?_
      exact QG.Scalar.Microscopic.PhysicalPolygonInstalledGram.supported_mate
        (fun _ _ _ hg => by simpa only [neg_neg] using occupied_neg (D.chart q') hg) (occ q' v)
  · have fix (u : x.H.E) : D.levels.level 0 j (T u) = T u := by
      apply ((hT u).1.mapL (D.levels.level 0 j)).unique
      apply (hT u).1.congr_fun
      intro q
      by_cases hj : j = (D.s q).1
      · subst j
        exact (D.level_waves 0 _ _).mpr (L.read q _ (own q u))
      · simp only [PositiveSlices.output, wrong_dyad (D := D) (P := P) labels j q hj,
          mul_zero, zero_apply, map_zero]
    intro v
    apply (D.level_waves 0 j _).mp
    rw [paired_apply, map_add, fix]
    exact congrArg (T v + ·) (((D.level_actions.mate 0 j _).1).trans
      (congrArg x.θ.boundary.symmetry.mate (fix _)))
  · intro q
    by_cases hj : j = (D.s q).1
    · subst j
      exact L.actions q
    · rw [PositiveSlices.output, wrong_dyad (D := D) (P := P) labels j q hj, mul_zero]
      exact ⟨fun _ _ => Commute.zero_left _, fun _ => (map_zero _).symm,
        fun _ _ _ => (map_zero _).symm⟩

end QG.Scalar.Integration.RegisteredEmission.RawCopies
