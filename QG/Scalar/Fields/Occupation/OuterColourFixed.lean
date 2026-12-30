import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingOuterGuard
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
import QG.Scalar.Fields.Occupation.ConstructorSupport

/-! Corrected common and single-subtraction colours on their literal
closed interval cores, with the original signed boundary order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields.OuterColourFixed

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private response_stone_group response_stone_continuous
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1300000

/-- The common rows and the single subtraction for one fixed local or
global colour. All interval readbacks use these same rows. -/
structure ColourRows (H : Hilbert) where
  first : ℕ
  stage : ℕ → ℕ
  B : ℕ → ℝ
  price : ℕ → ℝ
  K : ℕ → Op H
  near : ℕ → Op H
  middle : ℕ → Op H
  difference : ℕ → Op H
  narrow : ℕ → ℝ → ℂ
  wide : ℕ → ℝ → ℂ
  bounded : ∀ j, IsBoundedBorel (narrow j) ∧ IsBoundedBorel (wide j)

/-- Read the exact common term and the polarized single subtraction on
an interval compression of the physical finite-count energy core. -/
def ColourCoreRead (S : Sectors x.H) (D : ColourRows x.H) (A : Set ℝ)
    (G : Spectrum x.H) (common subtracted : ℕ → Finset ℕ) : Prop :=
  ∀ (d : ℕ) (u : x.H.E), boundedEnergy x d u → finiteCount x d u →
    let E := x.F.energy
    let C j := outerVisibleCarrierProjection S c D.first j D.stage
    let P j := outerSubtractionProjection S c D.first (D.B j) (D.price j)
    let R j (v : x.H.E) :=
      P j (D.near j (D.middle j (D.difference j (D.middle j (D.near j (P j v))))))
    let v := E.P A u
    Graph G.operator u (E.P A
      ((∑ j ∈ common d, C j (D.K j (C j v))) +
        ∑ j ∈ subtracted d, (1/2 : ℂ) •
          (E.bounded (fun e => D.narrow j e * D.narrow j e) (R j (E.bounded (D.wide j) v)) +
            E.bounded (D.wide j) (R j (E.bounded (fun e => D.narrow j e * D.narrow j e) v)))))

/-- One closed interval Stone group with the original core formula. -/
structure LocalColour (S : Sectors x.H) (D : ColourRows x.H) (A : Set ℝ) where
  spectrum : Spectrum x.H
  flow : ℝ → Unitary x.H x.H
  stone : Stone spectrum flow
  common : ℕ → Finset ℕ
  subtracted : ℕ → Finset ℕ
  core : ColourCoreRead S D A spectrum common subtracted

theorem LocalColour.soft_kernel (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {D : ColourRows x.H} {A : Set ℝ} (hA : MeasurableSet A) (F : LocalColour S D A)
    {r : ℝ} {v : x.H.E} (hv : OccupiedSoftColumn c S r v) :
    Graph F.spectrum.operator v 0 :=
  rareReturn_outgoing_outer_soft_colour_kernel S hF F.spectrum D.first D.stage hA
    F.common F.subtracted D.B D.price D.K D.near D.middle D.difference D.narrow D.wide
    (fun _ j _ => D.bounded j) F.core hv

/-- Complementary vectors are in the kernel of the closed generator.
The exact two-sided core compression survives count and energy exhaustion. -/
theorem LocalColour.off (S : Sectors x.H)
    {D : ColourRows x.H} {A : Set ℝ} (hA : MeasurableSet A) (F : LocalColour S D A)
    (t : ℝ) (v : x.H.E) (hv : x.F.energy.P A v = 0) : F.flow t v = v := by
  let E := x.F.energy
  let u (n : ℕ) : x.H.E := compressionInput x n n v
  apply (rareReturn_outer_stone_fixes_kernel F.stone ?_ t).1
  apply rareReturn_outer_generator_zero_of_limits (gCut := fun _ => 0)
    (show Tendsto u atTop (𝓝 v) from collisionCore_project_tendsto x v)
  · refine Eventually.of_forall fun n => ?_
    have hZero : x.F.energy.P A (u n) = 0 := by
      let Q := E.P (Iic (n : ℝ))
      let P := x.F.number.P (Iic (n : ℝ))
      have hQP : E.P A * Q = Q * E.P A := by
        rw [← E.inter _ _ hA measurableSet_Iic, ← E.inter _ _ measurableSet_Iic hA, inter_comm]
      have hPP : E.P A * P = P * E.P A := (energy_number_commute x hA measurableSet_Iic).eq
      change ((E.P A * Q) * P) v = 0
      rw [hQP, mul_assoc, hPP, ← mul_assoc]
      change Q (P (E.P A v)) = 0
      rw [hv, map_zero, map_zero]
    have hCore := F.core n (u n) (compressionInput_energy n n v) (compressionInput_count n n v)
    dsimp only at hCore
    simpa only [hZero, map_zero, zero_add, smul_zero, Finset.sum_const_zero] using hCore
  · exact Eventually.of_forall fun _ => rfl

/-- A local closed flow reduces each measurable interval containing its
compression interval. The complement fixed law follows from the core. -/
theorem LocalColour.reduces (S : Sectors x.H)
    {D : ColourRows x.H} {A J : Set ℝ} (hA : MeasurableSet A) (hJ : MeasurableSet J)
    (hSubset : A ⊆ J) (F : LocalColour S D A) (t : ℝ) (v : x.H.E) :
    x.F.energy.P J (F.flow t v) = F.flow t (x.F.energy.P J v) := by
  let P := x.F.energy.P J
  have hIdem (w : x.H.E) : P (P w) = P w :=
    outer_projection_of_subset x.F.energy hJ hJ Subset.rfl w
  have hProj : Body.project P := ⟨x.F.energy.symm _ hJ, ContinuousLinearMap.ext hIdem⟩
  have hOff (w : x.H.E) (hw : P w = 0) : F.flow t w = w := by
    apply F.off S hA t w
    calc
      x.F.energy.P A w = (x.F.energy.P A * P) w := by
        rw [← x.F.energy.inter _ _ hA hJ, inter_eq_left.mpr hSubset]
      _ = 0 := by change x.F.energy.P A (P w) = 0; rw [hw, map_zero]
  have hSupport := rareReturn_occupied_sandwich_of_complement_fixed hProj (F.flow t) hOff
  have hOn : P (F.flow t (P v)) = F.flow t (P v) := by
    have h := hSupport (P v)
    simp only [hIdem, map_sub] at h
    exact sub_left_injective h.symm
  have h := congrArg P (hSupport v)
  simp only [map_sub, hOn, hIdem] at h
  exact sub_left_injective h

/-- The original signed diagonal boundary flow is the product of the
two piece flows on the adjoining slab intersections. -/
def boundaryDiagonal (S : Sectors x.H) {D : ColourRows x.H} (b t : ℝ) (j : ℕ)
    (left : LocalColour S D (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b j))
    (right : LocalColour S D (rareReturn_outerDyadicBoundaryWindow b j ∩
      rareReturn_outerDyadicSlab b (j+1))) : Unitary x.H x.H :=
  (left.flow (-t)).trans (right.flow (-t))

/-- The signed diagonal boundary action reads the two actual piece
flows and is identity off the original boundary. -/
theorem boundaryDiagonal_read (S : Sectors x.H) {D : ColourRows x.H} {b : ℝ}
    (hb : 0 < b) (t : ℝ) (j : ℕ)
    (left : LocalColour S D (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b j))
    (right : LocalColour S D (rareReturn_outerDyadicBoundaryWindow b j ∩
      rareReturn_outerDyadicSlab b (j+1))) (v : x.H.E) :
    let E := x.F.energy
    let J := rareReturn_outerDyadicBoundaryWindow b j
    let A := J ∩ rareReturn_outerDyadicSlab b j
    let B := J ∩ rareReturn_outerDyadicSlab b (j+1)
    let U := boundaryDiagonal S b t j left right
    J = A ∪ B ∧ U (E.P A v) = left.flow (-t) (E.P A v) ∧
      U (E.P B v) = right.flow (-t) (E.P B v) ∧ U (E.P Jᶜ v) = E.P Jᶜ v := by
  intro E J A B U
  obtain ⟨hI, hId, _, _⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨hJAll, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  have hJ : MeasurableSet J := hJAll j
  have hA : MeasurableSet A := hJ.inter (hI j)
  have hB : MeasurableSet B := hJ.inter (hI (j+1))
  have hAB : Disjoint A B :=
    (hId (Nat.ne_of_lt (Nat.lt_succ_self j))).mono inter_subset_right inter_subset_right
  have hAC : Disjoint A Jᶜ :=
    Set.disjoint_left.mpr (fun _ ha hc => hc ha.1)
  have hBC : Disjoint B Jᶜ :=
    Set.disjoint_left.mpr (fun _ hb' hc => hc hb'.1)
  have hZero {L M : Set ℝ} (hL : MeasurableSet L) (hM : MeasurableSet M)
      (hLM : Disjoint L M) (w : x.H.E) : E.P L (E.P M w) = 0 := by
    change (E.P L * E.P M) w = 0
    rw [← E.inter _ _ hL hM, disjoint_iff_inter_eq_empty.mp hLM]
    exact (lawZero E MeasurableSet.empty w).mp measure_empty
  refine ⟨rareReturn_conversion_boundary_split hb j, ?_, ?_, ?_⟩
  · change right.flow (-t) (left.flow (-t) (E.P A v)) = _
    apply right.off S hB
    have hFix : E.P A (left.flow (-t) (E.P A v)) = left.flow (-t) (E.P A v) := by
      rw [left.reduces S hA hA Subset.rfl,
        outer_projection_of_subset E hA hA Subset.rfl]
    exact congrArg (E.P B) hFix.symm |>.trans (hZero hB hA hAB.symm _)
  · change right.flow (-t) (left.flow (-t) (E.P B v)) = _
    rw [left.off S hA (-t) _ (hZero hA hB hAB v)]
  · change right.flow (-t) (left.flow (-t) (E.P Jᶜ v)) = _
    rw [left.off S hA (-t) _ (hZero hA hJ.compl hAC v),
      right.off S hB (-t) _ (hZero hB hJ.compl hBC v)]

/-- The installed readbacks suffice for the two signed fixed laws. The
literal kernels apply separately to the slab, full boundary, and each
of the two diagonal boundary pieces. -/
theorem correctedColour_fixes_of_readback (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : ColourRows x.H) {b : ℝ} (hb : 0 < b)
    (slab : ∀ j, LocalColour S D (rareReturn_outerDyadicSlab b j))
    (full : ∀ j, LocalColour S D (rareReturn_outerDyadicBoundaryWindow b j))
    (left : ∀ j, LocalColour S D
      (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b j))
    (right : ∀ j, LocalColour S D
      (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b (j+1)))
    (t : ℝ) {G : Spectrum x.H} (U : ℝ → Unitary x.H x.H) (C : Unitary x.H x.H)
    (hStone : Stone G U)
    (hRead : ∀ j v w, x.F.energy.P (rareReturn_outerDyadicSlab b j) v = v →
      (Graph G.operator v w ↔ Graph (slab j).spectrum.operator v w))
    (hOff : ∀ v, C (x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow b j)ᶜ v) =
      x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow b j)ᶜ v)
    (hOn : ∀ j v, C (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) v) =
      boundaryDiagonal S b t j (left j) (right j)
        ((full j).flow t (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) v)))
    {r : ℝ} {v : x.H.E} (hv : OccupiedSoftColumn c S r v) :
    (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  let E := x.F.energy
  let J := rareReturn_outerDyadicBoundaryWindow b
  let diag j := boundaryDiagonal S b t j (left j) (right j)
  obtain ⟨hI, _, _, _⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨hJ, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  have hSoft {A : Set ℝ} (hA : MeasurableSet A) :
      OccupiedSoftColumn c S r (E.P A v) := hv.energyProjection S hF hA
  apply rareReturn_outgoing_outer_dyadic_fixes_of_kernels hb (fun j => (slab j).spectrum)
    U hStone C (fun j => (full j).flow t) diag hRead hOff hOn t v
  · exact fun j => (slab j).soft_kernel S hF (hI j) (hSoft (hI j))
  · exact fun j => (rareReturn_outer_stone_fixes_kernel (full j).stone
      ((full j).soft_kernel S hF (hJ j) (hSoft (hJ j))) t).1
  · intro j
    let w := E.P (J j) v
    have hLeft := (rareReturn_outer_stone_fixes_kernel (left j).stone
      ((left j).soft_kernel S hF ((hJ j).inter (hI j)) (hSoft (hJ j))) (-t)).1
    have hRight := (rareReturn_outer_stone_fixes_kernel (right j).stone
      ((right j).soft_kernel S hF ((hJ j).inter (hI (j+1))) (hSoft (hJ j))) (-t)).1
    change (right j).flow (-t) ((left j).flow (-t) w) = w
    rw [hLeft, hRight]

/-- Construct the corrected closed colour with its graph on each
original slab and the exact signed boundary product. The same factor
and its inverse fix every bounded ultrasoft column. -/
theorem correctedColour_construct (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : ColourRows x.H) {b : ℝ} (hb : 0 < b)
    (slab : ∀ j, LocalColour S D (rareReturn_outerDyadicSlab b j))
    (full : ∀ j, LocalColour S D (rareReturn_outerDyadicBoundaryWindow b j))
    (left : ∀ j, LocalColour S D
      (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b j))
    (right : ∀ j, LocalColour S D
      (rareReturn_outerDyadicBoundaryWindow b j ∩ rareReturn_outerDyadicSlab b (j+1)))
    (t : ℝ) :
    let E := x.F.energy
    let I := rareReturn_outerDyadicSlab b
    let J := rareReturn_outerDyadicBoundaryWindow b
    ∃ (G : Spectrum x.H) (U : ℝ → Unitary x.H x.H) (C : Unitary x.H x.H),
      Stone G U ∧
      (∀ j v w, E.P (I j) v = v →
        (Graph G.operator v w ↔ Graph (slab j).spectrum.operator v w)) ∧
      (∀ v, C (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) ∧
      (∀ j v, C (E.P (J j) v) =
        boundaryDiagonal S b t j (left j) (right j) ((full j).flow t (E.P (J j) v))) ∧
      ∀ {r : ℝ} {v : x.H.E}, OccupiedSoftColumn c S r v →
        (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  intro E I J
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨hJ, _, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  let diag j := boundaryDiagonal S b t j (left j) (right j)
  obtain ⟨G,U,hStone,_,_,hRead⟩ := rareReturn_outer_closed_slab_stone E I hI hId hCover
    (fun j => (slab j).spectrum) (fun j => (slab j).flow) (fun j => (slab j).stone)
    (fun j => response_stone_group (slab j).stone)
    (fun j => response_stone_continuous (slab j).stone)
    (fun j => (slab j).reduces S (hI j) (hI j) Subset.rfl)
    (fun j => (slab j).off S (hI j))
  have hFull (j : ℕ) (v : x.H.E) :
      E.P (J j) ((full j).flow t v) = (full j).flow t (E.P (J j) v) :=
    (full j).reduces S (hJ j) (hJ j) Subset.rfl t v
  have hDiag (j : ℕ) (v : x.H.E) :
      E.P (J j) (diag j v) = diag j (E.P (J j) v) := by
    change E.P (J j) ((right j).flow (-t) ((left j).flow (-t) v)) =
      (right j).flow (-t) ((left j).flow (-t) (E.P (J j) v))
    rw [(right j).reduces S ((hJ j).inter (hI (j+1))) (hJ j) inter_subset_left,
      (left j).reduces S ((hJ j).inter (hI j)) (hJ j) inter_subset_left]
  obtain ⟨C,hOff,_,hOn⟩ := rareReturn_outer_closed_boundary E hb
    (fun j => (full j).flow t) diag hFull hDiag
  exact ⟨G,U,C,hStone,hRead,hOff,hOn,
    fun hv => correctedColour_fixes_of_readback S hF D hb slab full left right
      t U C hStone hRead hOff hOn hv⟩

/-- The two installed local or global colours act in order (0,1).
The identity is simultaneous in the ultrasoft parameter. -/
theorem correctedColourPair_fixes (S : Sectors x.H) (C₀ C₁ : Unitary x.H x.H)
    (h₀ : ∀ {r : ℝ} {v : x.H.E}, OccupiedSoftColumn c S r v → C₀ v = v)
    (h₁ : ∀ {r : ℝ} {v : x.H.E}, OccupiedSoftColumn c S r v → C₁ v = v)
    {r : ℝ} {v : x.H.E} (hv : OccupiedSoftColumn c S r v) :
    (C₀.trans C₁) v = v ∧ (C₀.trans C₁).symm v = v := by
  have hFix : (C₀.trans C₁) v = v := (congrArg C₁ (h₀ hv)).trans (h₁ hv)
  exact ⟨hFix, (C₀.trans C₁).symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Fields.OuterColourFixed
