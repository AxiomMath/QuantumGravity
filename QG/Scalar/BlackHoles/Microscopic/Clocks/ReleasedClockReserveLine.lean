import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockExtensionActions

/-! The original unused store on the literal line cutoff. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding HighClock
open QG.Canonical.BH (HighClock)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open private cut cutProject cut_commutes_left from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private apply_signedPositive from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveStore
open private mask maskValue_ae from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev Cut (B : QG.Canonical.BH.System w f J F) (j : ℕ) := cut (B := B) j
private abbrev Neg (hj : B.clock.s.floor ≤ j) := (B.clockEntry.reversal j hj).negativeJoined
private abbrev V (B : QG.Canonical.BH.System w f J F) (j : ℕ) := (lateIso B.clock j).toContinuousLinearMap

/-- The unused clock-block multiplicity fixed by the actual line cutoff. -/
def cutoffUnusedBlock (B : QG.Canonical.BH.System w f J F) (hj : B.clock.s.floor ≤ j) :
    Submodule ℂ (B.clock.H j).E :=
  (1 - Cut B j).ker ⊓ (1 - Neg hj).ker

theorem mem_cutoffUnusedBlock (u : (B.clock.H j).E) :
    u ∈ cutoffUnusedBlock B hj ↔ Cut B j u = u ∧ Neg hj u = u := by
  change (1 - Cut B j) u = 0 ∧ (1 - Neg hj) u = 0 ↔ _
  rw [sub_apply, sub_apply, one_apply_eq_self, sub_eq_zero, sub_eq_zero]
  exact and_congr eq_comm eq_comm

private def blockPlace : cutoffUnusedBlock B hj →ₗᵢ[ℂ] physicalPositiveReserve a hj where
  toFun u := ⟨V B j u.val, by
    obtain ⟨hcut, hneg⟩ := (mem_cutoffUnusedBlock u.val).mp u.property
    apply (physicalPositiveReserve_iff_unused _).mpr
    rw [apply_signedPositive (hj := hj),
      show ∀ z, (V B j).adjoint (V B j z) = z from adjointIso (lateIso B.clock j), hcut]
    exact ⟨rfl,hneg⟩⟩
  map_add' u v := Subtype.ext (map_add (V B j) u.val v.val)
  map_smul' k u := Subtype.ext (map_smul (V B j) k u.val)
  norm_map' u := (lateIso B.clock j).norm_map u.val

private theorem blockPlace_surjective : Function.Surjective (blockPlace (a := a) (hj := hj)) := by
  intro z
  obtain ⟨hpos,hneg⟩ := (physicalPositiveReserve_iff_unused z.val).mp z.property
  let v := (V B j).adjoint z.val
  have h : V B j (Cut B j v) = z.val := (apply_signedPositive (hj := hj) z.val).symm.trans hpos
  have hc : Cut B j v = v := (adjointIso (lateIso B.clock j) _).symm.trans
    (congrArg (V B j).adjoint h)
  exact ⟨⟨v, (mem_cutoffUnusedBlock v).mpr ⟨hc,hneg⟩⟩, Subtype.ext ((congrArg (V B j) hc).symm.trans h)⟩

/-- On the actual unused cutoff block the literal store read is unitary. -/
def cutoffBlockToStore : cutoffUnusedBlock B hj ≃ₗᵢ[ℂ] cutoffUnusedStore a hj :=
  (LinearIsometryEquiv.ofSurjective blockPlace blockPlace_surjective).trans physicalReserveToStore

theorem cutoffBlockToStore_apply (u : cutoffUnusedBlock B hj) :
    (cutoffBlockToStore (a := a) u).val = (a.released.completed j hj).store u.val := by
  change (physicalReserveToStore (blockPlace u)).val = _
  rw [physicalReserveToStore_apply]
  exact congrArg (a.released.completed j hj).store (adjointIso (lateIso B.clock j) u.val)

section Line

variable (d : HighClock x f J) (j : ℕ)

private abbrev PositionFibre := Lp x.H.E 2 (volume : Measure ℝ)

private theorem memLp_productVector (v : x.H.E) (z : d.line.H.E) :
    MemLp (fun t => d.line.Y z t • v) 2 (volume : Measure ℝ) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).comp_memLp'
    (show MemLp (d.line.Y z) 2 volume from (d.line.inner z z).1)

private def productVector (v : x.H.E) (z : d.line.H.E) : PositionFibre (x := x) :=
  (memLp_productVector d v z).toLp _

private theorem productVector_ae (v : x.H.E) (z : d.line.H.E) :
    productVector d v z =ᵐ[volume] fun t => d.line.Y z t • v :=
  (memLp_productVector d v z).coeFn_toLp

private theorem productVector_total (i : ℕ) :
    Total (fun p : x.H.E × d.line.H.E => productVector d p.1 p.2) := by
  apply (totalSpan _).mpr
  let Z := Submodule.span ℂ (Set.range (fun p : x.H.E × d.line.H.E => productVector d p.1 p.2))
  have hbot : Zᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff Zᗮ).mpr
    intro y hy
    have hzero (v : x.H.E) (z : d.line.H.E) : ⟪productVector d v z, y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hy _ (Submodule.subset_span ⟨(v,z),rfl⟩)
    have hLine : QG.Canonical.BH.LineFibre d i 0 y := by
      refine ⟨Lp.memLp y, fun v z => ?_⟩
      rw [inner_zero_right, ← hzero v z, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [productVector_ae d v z] with t h
      rw [h, inner_smul_left]
    have hz : QG.Canonical.BH.LineFibre d i 0 (fun _ => 0) := by
      refine ⟨MemLp.zero, fun v z => ?_⟩
      simp
    exact Lp.ext ((QG.Scalar.Binding.lineFibre_unique d i hLine hz).trans
      (Lp.coeFn_zero x.H.E 2 (volume : Measure ℝ)).symm)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  exact Submodule.orthogonal_eq_bot_iff.mp ((Submodule.orthogonal_closure Z).trans hbot)

private theorem productVector_inner (u v : x.H.E) (z q : d.line.H.E) :
    ⟪productVector d u z, productVector d v q⟫_ℂ = ⟪u,v⟫_ℂ * ⟪z,q⟫_ℂ := by
  rw [L2.inner_def, (d.line.inner z q).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [productVector_ae d u z, productVector_ae d v q] with t hu hv
  rw [hu, hv, inner_smul_left, inner_smul_right]
  change conj (d.line.Y z t) * (d.line.Y q t * ⟪u,v⟫_ℂ) = _
  ring

private theorem blockLine_exists :
    ∃ W : (d.H j).E ≃ₗᵢ[ℂ] PositionFibre (x := x),
      ∀ u z, W ((d.join j).pair u z) = productVector d u z := by
  obtain ⟨W,hW⟩ := totalEquiv (w := fun p : x.H.E × d.line.H.E => productVector d p.1 p.2)
    (QG.Witness.pairTotal (d.join j)) (productVector_total d j)
    (Matrix.ext fun p q => by
      change ⟪(d.join j).pair p.1 p.2, (d.join j).pair q.1 q.2⟫_ℂ =
        ⟪productVector d p.1 p.2, productVector d q.1 q.2⟫_ℂ
      rw [(d.join j).inner, productVector_inner])
  exact ⟨W, fun u z => hW (u,z)⟩

/-- The literal clock line gives the position representation of the
whole clock block, with the physical vector as multiplicity. -/
def blockLineCoordinates : (d.H j).E ≃ₗᵢ[ℂ] PositionFibre (x := x) :=
  (blockLine_exists d j).choose

private theorem blockLine_pair (u : x.H.E) (z : d.line.H.E) :
    blockLineCoordinates d j ((d.join j).pair u z) = productVector d u z :=
  (blockLine_exists d j).choose_spec u z

theorem blockLineCoordinates_pair_ae (u : x.H.E) (z : d.line.H.E) :
    blockLineCoordinates d j ((d.join j).pair u z) =ᵐ[volume] fun t => d.line.Y z t • u := by
  rw [blockLine_pair]
  exact productVector_ae d u z

theorem blockLineCoordinates_lineFibre (u : (d.H j).E) :
    QG.Canonical.BH.LineFibre d j u (blockLineCoordinates d j u) := by
  refine ⟨Lp.memLp _, fun v z => ?_⟩
  rw [← (blockLineCoordinates d j).inner_map_map, blockLine_pair, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [productVector_ae d v z] with t ht
  rw [ht, inner_smul_left]

theorem blockLineCoordinates_left (T : Op x.H) (u : (d.H j).E) :
    blockLineCoordinates d j ((d.join j).left.pull T u) =
      T.compLp (blockLineCoordinates d j u) := by
  let W := (blockLineCoordinates d j).toLinearIsometry.toContinuousLinearMap
  have h : W.comp ((d.join j).left.pull T) =
      (T.compLpL 2 (volume : Measure ℝ)).comp W := by
    apply onTotal (QG.Witness.pairTotal (d.join j))
    rintro ⟨v,z⟩
    change blockLineCoordinates d j ((d.join j).left.pull T ((d.join j).pair v z)) =
      T.compLp (blockLineCoordinates d j ((d.join j).pair v z))
    rw [Split.first, blockLine_pair, blockLine_pair]
    apply Lp.ext
    filter_upwards [productVector_ae d (T v) z, productVector_ae d v z,
      T.coeFn_compLp' (productVector d v z)] with t hl hr ht
    rw [hl, ht, hr, map_smul]
  exact DFunLike.congr_fun h u

theorem blockLineCoordinates_position {E : Set ℝ} (hE : MeasurableSet E) (u : (d.H j).E) :
    blockLineCoordinates d j ((d.join j).right.pull (d.line.X.P E) u) =
      mask hE (blockLineCoordinates d j u) := by
  let W := (blockLineCoordinates d j).toLinearIsometry.toContinuousLinearMap
  have h : W.comp ((d.join j).right.pull (d.line.X.P E)) = (mask hE).comp W := by
    apply onTotal (QG.Witness.pairTotal (d.join j))
    rintro ⟨v,z⟩
    change blockLineCoordinates d j ((d.join j).right.pull (d.line.X.P E) ((d.join j).pair v z)) =
      mask hE (blockLineCoordinates d j ((d.join j).pair v z))
    rw [Split.second, blockLine_pair, blockLine_pair]
    apply Lp.ext
    filter_upwards [productVector_ae d v (d.line.X.P E z), productVector_ae d v z,
      d.line.position E hE z, maskValue_ae (productVector d v z) hE] with t hl hr hp hm
    change productVector d v (d.line.X.P E z) t = mask hE (productVector d v z) t
    rw [hl, hp]
    rw [show mask hE (productVector d v z) t = _ from hm]
    by_cases he : t ∈ E
    · rw [indicator_of_mem he, indicator_of_mem he, hr]
    · rw [indicator_of_notMem he, indicator_of_notMem he, zero_smul]
  exact DFunLike.congr_fun h u

end Line

private abbrev NegLeft (hj : B.clock.s.floor ≤ j) := (B.clockEntry.reversal j hj).negative

private abbrev PosMask (B : QG.Canonical.BH.System w f J F) (j : ℕ) :=
  mask (μ := (volume : Measure ℝ)) (H := x.H) (measurableSet_Ioi (a := 3 * Δ B.clock.s j))

private abbrev NegMask (hj : B.clock.s.floor ≤ j) :=
  (NegLeft hj).compLpL 2 (volume : Measure ℝ)

/-- Position-space model of the cutoff unused store. The multiplicity
on the open time half-line is the actual negative joined left leg. -/
def unusedPositionFibre (B : QG.Canonical.BH.System w f J F) (hj : B.clock.s.floor ≤ j) :
    Submodule ℂ (Lp x.H.E 2 (volume : Measure ℝ)) :=
  (1 - PosMask B j).ker ⊓ (1 - NegMask hj).ker

private theorem mem_unusedPositionFibre (g : Lp x.H.E 2 (volume : Measure ℝ)) :
    g ∈ unusedPositionFibre B hj ↔ PosMask B j g = g ∧ NegMask hj g = g := by
  change (1 - PosMask B j) g = 0 ∧ (1 - NegMask hj) g = 0 ↔ _
  rw [sub_apply, sub_apply, one_apply_eq_self, sub_eq_zero, sub_eq_zero]
  exact and_congr eq_comm eq_comm

/-- The two restrictions on the position representative are vanishing
below the cutoff and membership in the negative left space. -/
theorem unusedPositionFibre_iff_ae (g : Lp x.H.E 2 (volume : Measure ℝ)) :
    g ∈ unusedPositionFibre B hj ↔
      (∀ᵐ t ∂volume, t ≤ 3 * Δ B.clock.s j → g t = 0) ∧
      ∀ᵐ t ∂volume, NegLeft hj (g t) = g t := by
  rw [mem_unusedPositionFibre]
  constructor
  · rintro ⟨hc,hn⟩
    constructor
    · filter_upwards [maskValue_ae g (measurableSet_Ioi (a := 3 * Δ B.clock.s j))] with t ht hb
      change PosMask B j g t = _ at ht
      have hb' : t ∉ Ioi (3 * Δ B.clock.s j) := not_lt.mpr hb
      rw [hc, indicator_of_notMem hb'] at ht
      exact ht
    · filter_upwards [(NegLeft hj).coeFn_compLp' g] with t ht
      change NegMask hj g t = _ at ht
      rw [hn] at ht
      exact ht.symm
  · rintro ⟨hc,hn⟩
    constructor
    · apply Lp.ext
      filter_upwards [maskValue_ae g (measurableSet_Ioi (a := 3 * Δ B.clock.s j)), hc] with t ht hz
      rw [show PosMask B j g t = _ from ht]
      by_cases h : t ∈ Ioi (3 * Δ B.clock.s j)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hz (le_of_not_gt h)]
    · apply Lp.ext
      filter_upwards [(NegLeft hj).coeFn_compLp' g, hn] with t ht hz
      exact ht.trans hz

private theorem blockLine_unused_iff (u : (B.clock.H j).E) :
    blockLineCoordinates B.clock j u ∈ unusedPositionFibre B hj ↔
      u ∈ cutoffUnusedBlock B hj := by
  have hD : blockLineCoordinates B.clock j (Cut B j u) =
      PosMask B j (blockLineCoordinates B.clock j u) :=
    blockLineCoordinates_position B.clock j measurableSet_Ioi u
  have hN : blockLineCoordinates B.clock j (Neg hj u) =
      NegMask hj (blockLineCoordinates B.clock j u) :=
    blockLineCoordinates_left B.clock j (NegLeft hj) u
  rw [mem_unusedPositionFibre, mem_cutoffUnusedBlock, ← hD, ← hN]
  exact and_congr ((blockLineCoordinates B.clock j).injective.eq_iff)
    ((blockLineCoordinates B.clock j).injective.eq_iff)

private def unusedBlockLine : cutoffUnusedBlock B hj ≃ₗᵢ[ℂ] unusedPositionFibre B hj where
  toFun u := ⟨blockLineCoordinates B.clock j u.val, (blockLine_unused_iff _).mpr u.property⟩
  invFun g := ⟨(blockLineCoordinates B.clock j).symm g.val, (blockLine_unused_iff _).mp (by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact g.property)⟩
  left_inv u := Subtype.ext ((blockLineCoordinates B.clock j).symm_apply_apply u.val)
  right_inv g := Subtype.ext ((blockLineCoordinates B.clock j).apply_symm_apply g.val)
  map_add' u v := Subtype.ext ((blockLineCoordinates B.clock j).map_add u.val v.val)
  map_smul' k u := Subtype.ext ((blockLineCoordinates B.clock j).map_smul k u.val)
  norm_map' u := (blockLineCoordinates B.clock j).norm_map u.val

/-- The original cutoff unused store has exactly the multiplicity of its negative left
space at each time position of the literal line cutoff. -/
def cutoffStorePositionCoordinates : cutoffUnusedStore a hj ≃ₗᵢ[ℂ] unusedPositionFibre B hj :=
  cutoffBlockToStore.symm.trans unusedBlockLine

theorem cutoffStorePositionCoordinates_block (u : cutoffUnusedBlock B hj) :
    (cutoffStorePositionCoordinates (cutoffBlockToStore (a := a) u)).val =
      blockLineCoordinates B.clock j u.val := by
  change (unusedBlockLine (cutoffBlockToStore.symm (cutoffBlockToStore u))).val = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

end QG.Scalar.Microscopic.ReleasedClockResolution
