import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionGraph
import QG.Scalar.BlackHoles.Microscopic.Emission.InstalledColumns
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockGraphs

/-! The clock factor on the same original boundary as emission, with the
entire defect-corrected column as its second rotating component. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical QG.Witness
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalClockFactor

open RadialEmissionBank (PhysicalSources FactorInputs factorUnitary physicalLevels
  physicalLevel_reads physicalLevel_energy factorUnitary_equivariant
  factorUnitary_fixes_complement)
open private factor_momentum from QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionFactor
open private adjoint_intertwines_of_inner adjoint_intertwines_of_selfAdjoint
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
open private level_annihilates_lowNumber from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private lowNumber_vacuum from QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

abbrev Label := QG.ScalarModel.BH.IdleLaw.Setting × ℝ

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
  {f : Factors x}

/-- Inputs for the full late projections, including both geometric signs.
Each completed column is transferred to the corresponding physical 16r
head. The occupied-preimage exclusions are on the original columns. -/
structure ColumnInputs (E : FactorInputs S) (f : Factors x) where
  defect : ℕ → DefectData x.H
  apart : Pairwise (fun i j => (defect i).source * (defect j).source = 0)
  secondApart : Pairwise (fun i j => (defect i).second.adjoint * (defect j).second = 0)
  enclosed : ∀ j, E.enclosure * (defect j).second = (defect j).second
  targetHead : ∀ j v, (physicalLevels S true).level 0 j (E.head ((defect j).second v)) =
    E.head ((defect j).second v)
  occupiedTarget : ∀ j v, f.occupied ((physicalLevels S true).level 0 j v) =
    (physicalLevels S true).level 0 j v
  originalSource : ∀ j d i v, E.source.level d i (f.occupied.symm ((defect j).source v)) = 0
  originalTarget : ∀ j d i v,
    (physicalLevels S true).level d i (f.occupied.symm ((defect j).source v)) = 0

/-- The clock resolution is the same on the original columns and the
reflected chart. The real angle is evaluated in that resolution. -/
structure Inputs (E : FactorInputs S) (f : Factors x) extends ColumnInputs E f where
  resolution : ℕ → Spectral x.H Label
  angle : Label → ℝ
  cosineBorel : IsBoundedBorel fun t => (Real.cos (angle t) : ℂ)
  sineBorel : IsBoundedBorel fun t => (Real.sin (angle t) : ℂ)
  reduces : ∀ j U, MeasurableSet U → Commute (defect j).source ((resolution j).P U)

variable (A : Inputs E f)

abbrev Q (j : ℕ) : Op x.H := (A.defect j).source

def image (j : ℕ) : Op x.H :=
  installedImage f.occupied (factorUnitary E) (A.defect j).second

private theorem transported (j : ℕ) (v : x.H.E) :
    factorUnitary E ((A.defect j).second v) = E.head ((A.defect j).second v) :=
  (EmissionCompletion.transported_second (RadialEmissionBank.completion E)
    (A.defect j) (A.enclosed j) v).1

/-- The occupied factor fixes the checked target head, so this is the literal radial image
of the full completed column. -/
theorem image_apply (j : ℕ) (v : x.H.E) : image A j v = E.head ((A.defect j).second v) := by
  unfold image
  rw [installedImage_apply, transported A j v]
  exact (congrArg f.occupied (A.targetHead j v).symm).trans
    ((A.occupiedTarget j _).trans (A.targetHead j v))

private theorem original_headAdjoint (j : ℕ) (v : x.H.E) :
    E.head.adjoint (f.occupied.symm (Q A j v)) = 0 := by
  let z := f.occupied.symm (Q A j v)
  have hz : E.head (E.head.adjoint z) = 0 := by
    apply (E.targetSum z).unique
    exact hasSum_zero.congr_fun (fun i => A.originalTarget j 0 i v)
  have h := E.head.adjoint_inner_left (E.head.adjoint z) z
  rw [hz, inner_zero_right] at h
  exact inner_self_eq_zero.mp h

theorem original_fixed (j : ℕ) (v : x.H.E) :
    factorUnitary E (f.occupied.symm (Q A j v)) = f.occupied.symm (Q A j v) :=
  (factorUnitary_fixes_complement E _ (fun d i => A.originalSource j d i v)
    (fun d i => A.originalTarget j d i v)).1

def block (j : ℕ) : ClockRotationData x.H :=
  ClockRotationData.ofSpectral (A.resolution j) (Q A j) (image A j) A.angle
    (A.defect j).sourceProjection (installedImage_initial f.occupied (factorUnitary E) (A.defect j))
    (installedImage_apart f.occupied (RadialEmissionBank.completion E) (A.defect j)
      (A.enclosed j) (A.defect j).sourceProjection.isSelfAdjoint (original_headAdjoint A j))
    (A.reduces j) A.cosineBorel A.sineBorel

/-- The orthogonal sum uses the canonical source projection and the exact
second column from the emitted and occupied unitaries. -/
def blocks : ClockBlocks x.H ℕ :=
  ClockBlocks.ofColumns (block A) A.apart
    (fun i j => installedImage_apart f.occupied (RadialEmissionBank.completion E) (A.defect j)
      (A.enclosed j) (A.defect i).sourceProjection.isSelfAdjoint (original_headAdjoint A i))
    (fun i j h => installedImage_orthogonal f.occupied (factorUnitary E) (A.defect i) (A.defect j)
      (A.secondApart h))

abbrev unitary : Unitary x.H x.H := (blocks A).unitary
abbrev cosine (j : ℕ) : Op x.H := (block A j).cosine
abbrev sine (j : ℕ) : Op x.H := (block A j).sine

theorem columns (j : ℕ) (v w : x.H.E) :
    unitary A (Q A j v + image A j w) =
      cosine A j v - sine A j w + image A j (sine A j v + cosine A j w) :=
  (blocks A).unitary_columns j v w

theorem inverse_columns (j : ℕ) (v w : x.H.E) :
    (unitary A).symm (Q A j v + image A j w) =
      cosine A j v + sine A j w + image A j (-sine A j v + cosine A j w) :=
  (blocks A).inverse_columns j v w

theorem fixes_complement (v : x.H.E)
    (h : ∀ j, Q A j v = 0 ∧ (image A j).adjoint v = 0) :
    unitary A v = v ∧ (unitary A).symm v = v :=
  ⟨(blocks A).unitary_rest v h, (blocks A).inverse_rest v h⟩

/-- The two signs in the original coordinates after the same inverses
used in the actual assignment. -/
theorem relative_columns (j : ℕ) (v w : x.H.E) :
    (factorUnitary E).symm (f.occupied.symm (unitary A (Q A j v + image A j w))) =
      f.occupied.symm (cosine A j v - sine A j w) +
        (A.defect j).second (sine A j v + cosine A j w) ∧
    (factorUnitary E).symm (f.occupied.symm ((unitary A).symm (Q A j v + image A j w))) =
      f.occupied.symm (cosine A j v + sine A j w) +
        (A.defect j).second (-sine A j v + cosine A j w) := by
  let z := Q A j v + image A j w
  have hz : z ∈ (block A j).activeProjection.range :=
    ⟨z, (block A j).active_columns v w⟩
  rw [show unitary A z = (block A j).unitary z from (blocks A).unitary_block j hz,
    show (unitary A).symm z = (block A j).unitary.symm z from (blocks A).inverse_block j hz]
  exact (block A j).relative_columns f.occupied (factorUnitary E) (A.defect j).second
    (installedImage_apply f.occupied (factorUnitary E) (A.defect j).second) (original_fixed A j) v w

private theorem image_vacancy (j : ℕ) (v : x.H.E) :
    (EmissionBanks.depthPatch x (true, j) 0).reads (image A j v) := by
  rw [image_apply, ← A.targetHead j v]
  exact physicalLevel_reads S true 0 j (E.head ((A.defect j).second v))

theorem fixes_lowNumber
    (source : ∀ j v, BindingChainAssembly.lowNumber x (Q A j v) = 0) (v : x.H.E) :
    unitary A (BindingChainAssembly.lowNumber x v) = BindingChainAssembly.lowNumber x v ∧
      (unitary A).symm (BindingChainAssembly.lowNumber x v) = BindingChainAssembly.lowNumber x v := by
  apply fixes_complement A
  intro j
  refine ⟨level_annihilates_lowNumber ⟨(A.defect j).sourceProjection.isSelfAdjoint,
      (A.defect j).sourceProjection.isIdempotentElem⟩ (source j) v, ?_⟩
  have hs : IsSelfAdjoint (BindingChainAssembly.lowNumber x) := x.F.number.symm _ measurableSet_Iic
  apply ext_inner_left ℂ
  intro w
  rw [(image A j).adjoint_inner_right, inner_zero_right, ←
    (BindingChainAssembly.lowNumber x).adjoint_inner_left, hs.adjoint_eq,
    BindingChainAssembly.vacancy_lowNumber_zero _ (image_vacancy A j w), inner_zero_left]

/-- The full completed columns and the compressed angular operators carry the physical
actions. Occupied momentum is the measurable-event law of the installed map. Its other
three actions come from the frozen factors. -/
structure Actions (A : Inputs E f) : Prop where
  second : ∀ j, EmissionCovariance.Data (x := x) (A.defect j).second
  cosine : ∀ j, EmissionCovariance.Data (x := x) (cosine A j)
  sine : ∀ j, EmissionCovariance.Data (x := x) (sine A j)
  occupiedMomentum : ∀ U : Set Space3, MeasurableSet U →
    Function.Commute f.occupied (x.F.charge.P (Prod.snd ⁻¹' U))

private theorem occupied_equivariant :
    x.θ.boundary.symmetry.equivariant f.occupied :=
  f.symmetries _ (by simp)

private theorem intertwines (T : x.H.E →+ x.H.E) (hT : Continuous T)
    (adjoint : ∀ L : Op x.H, Function.Commute L T → Function.Commute L.adjoint T)
    (hOcc : Function.Commute f.occupied T) (hEm : Function.Commute (factorUnitary E) T)
    (hSecond : ∀ j, Function.Commute (A.defect j).second T)
    (hCos : ∀ j, Function.Commute (cosine A j) T)
    (hSin : ∀ j, Function.Commute (sine A j) T) (v : x.H.E) :
    unitary A (T v) = T (unitary A v) ∧ (unitary A).symm (T v) = T ((unitary A).symm v) := by
  have hImage (j : ℕ) : Function.Commute (image A j) T := by
    intro w
    rw [image, installedImage_apply, hSecond j w, hEm, hOcc, installedImage_apply]
  have hQ (j : ℕ) : Function.Commute (Q A j) T := by
    intro w
    change (A.defect j).source (T w) = T ((A.defect j).source w)
    rw [← (A.defect j).second_initial, mul_apply_eq_comp, mul_apply_eq_comp,
      hSecond j w, adjoint _ (hSecond j)]
  refine (blocks A).intertwines T hT (fun j w => ?_) (fun j w => ?_) v
  · change Q A j (T w) + image A j ((image A j).adjoint (T w)) =
      T (Q A j w + image A j ((image A j).adjoint w))
    rw [T.map_add, hQ j w, adjoint _ (hImage j) w, hImage j]
  · exact ((block A j).intertwines T (hQ j) (hImage j) (adjoint _ (hImage j)) (hCos j) (hSin j) w).1

private theorem momentum_action (h : Actions A) (U : Set Space3) (hU : MeasurableSet U)
    (v : x.H.E) :
    (let P := x.F.charge.P (Prod.snd ⁻¹' U)
     unitary A (P v) = P (unitary A v) ∧ (unitary A).symm (P v) = P ((unitary A).symm v)) := by
  let P := x.F.charge.P (Prod.snd ⁻¹' U)
  let T := P.toLinearMap.toAddMonoidHom
  have hp := x.F.charge.symm _ (measurable_snd hU)
  exact intertwines A T P.continuous (fun L => adjoint_intertwines_of_selfAdjoint L P hp)
    (h.occupiedMomentum U hU) (factor_momentum E U hU)
    (fun j => fun w => DFunLike.congr_fun ((h.second j).momentum U hU).eq w)
    (fun j => fun w => DFunLike.congr_fun ((h.cosine j).momentum U hU).eq w)
    (fun j => fun w => DFunLike.congr_fun ((h.sine j).momentum U hU).eq w) v

private theorem isometric_action (T : x.H.E →+ x.H.E) (hT : Continuous T) (φ : ℂ → ℂ)
    (onto : Function.Surjective T) (inner : ∀ v w, ⟪T v, T w⟫_ℂ = φ ⟪v, w⟫_ℂ)
    (hOcc : Function.Commute f.occupied T) (hEm : Function.Commute (factorUnitary E) T)
    (hSecond : ∀ j, Function.Commute (A.defect j).second T)
    (hCos : ∀ j, Function.Commute (cosine A j) T)
    (hSin : ∀ j, Function.Commute (sine A j) T) (v : x.H.E) :
    unitary A (T v) = T (unitary A v) ∧ (unitary A).symm (T v) = T ((unitary A).symm v) :=
  intertwines A T hT (fun L => adjoint_intertwines_of_inner L T φ onto inner)
    hOcc hEm hSecond hCos hSin v

theorem momentum (h : Actions A) (U : Set Space3) (hU : MeasurableSet U) :
    Function.Commute (unitary A) (x.F.charge.P (Prod.snd ⁻¹' U)) ∧
      Function.Commute (unitary A).symm (x.F.charge.P (Prod.snd ⁻¹' U)) :=
  ⟨fun v => (momentum_action A h U hU v).1, fun v => (momentum_action A h U hU v).2⟩

theorem scalar (h : Actions A) (v : x.H.E) :
    let Z := x.θ.boundary.symmetry.sign
    unitary A (Z v) = Z (unitary A v) ∧ (unitary A).symm (Z v) = Z ((unitary A).symm v) := by
  let Z := x.θ.boundary.symmetry.sign
  exact isometric_action A Z.toLinearEquiv.toLinearMap.toAddMonoidHom Z.continuous id
    Z.surjective Z.inner_map_map occupied_equivariant.2.1 (factorUnitary_equivariant E).2.1
    (fun j => (h.second j).scalar) (fun j => (h.cosine j).scalar) (fun j => (h.sine j).scalar) v

theorem mate (h : Actions A) (v : x.H.E) :
    let M := x.θ.boundary.symmetry.mate
    unitary A (M v) = M (unitary A v) ∧ (unitary A).symm (M v) = M ((unitary A).symm v) := by
  let M := x.θ.boundary.symmetry
  let T := RowMate.mateOp M
  exact isometric_action A T.toLinearMap.toAddMonoidHom T.continuous conj
    M.involutive.surjective M.anti occupied_equivariant.2.2.1 (factorUnitary_equivariant E).2.2.1
    (fun j => (h.second j).mate) (fun j => (h.cosine j).mate) (fun j => (h.sine j).mate) v

theorem rotation (h : Actions A) (R : Lorentz) (hR : R.L (1, 0) = (1, 0)) (v : x.H.E) :
    let L := x.F.boost R
    unitary A (L v) = L (unitary A v) ∧ (unitary A).symm (L v) = L ((unitary A).symm v) := by
  let L := x.F.boost R
  exact isometric_action A L.toLinearEquiv.toLinearMap.toAddMonoidHom L.continuous id
    L.surjective L.inner_map_map (occupied_equivariant.2.2.2.2 R hR)
    ((factorUnitary_equivariant E).2.2.2.2 R hR)
    (fun j => (h.second j).rotation R hR) (fun j => (h.cosine j).rotation R hR)
    (fun j => (h.sine j).rotation R hR) v

theorem equivariant (h : Actions A)
    (low : ∀ j v, BindingChainAssembly.lowNumber x (Q A j v) = 0) :
    x.θ.boundary.symmetry.equivariant (unitary A) := by
  have hv := (fixes_lowNumber A low x.F.o).1
  rw [lowNumber_vacuum] at hv
  exact ⟨hv, fun v => (scalar A h v).1, fun v => (mate A h v).1,
    BindingEquivariance.spatial_character_of_events x.F _
      (fun U hU => (momentum A h U hU).1), fun R hR v => (rotation A h R hR v).1⟩

/-- Package this exact map and its two original Fock-energy controls on
the boundary shared by the emission and occupied factors. -/
def factorMap (b : ElementaryBoundary c) (h : Actions A)
    (same : (⟨b.H, b.boundary⟩ : Sigma (BoundaryData c)) = ⟨x.H, x.θ.boundary⟩)
    (low : ∀ j v, BindingChainAssembly.lowNumber x (Q A j v) = 0)
    (forward : GraphControl x.F.energy (unitary A))
    (backward : GraphControl x.F.energy (unitary A).symm) : FactorMap b := by
  rcases b with ⟨H, B, free, laws, inequivalent⟩
  have hH : H = x.H := congrArg Sigma.fst same
  subst H
  have hB : B = x.θ.boundary := eq_of_heq (Sigma.mk.inj_iff.mp same).2
  subst B
  exact ⟨unitary A, equivariant A h low, forward, backward⟩

open private mass_pos ordinaryEnergy_nonnegative linear_band_ratio
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

private theorem energy_widen {V W : Set ℝ} (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hVW : V ⊆ W) {v : x.H.E} (hv : x.F.energy.P V v = v) :
    x.F.energy.P W v = v := by
  have he : x.F.energy.P W * x.F.energy.P V = x.F.energy.P V := by
    rw [← x.F.energy.inter W V hW hV, inter_eq_right.mpr hVW]
  simpa only [mul_apply_eq_comp, hv] using DFunLike.congr_fun he v

/-- The source clock need only supply its own original Fock dyadic energy
bands. The image bands follow from the physical 16r radial copy; a common
widening retains finite overlap and gives both graph directions. -/
theorem graphControls {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (source : ∀ j v, x.F.energy.P (Icc (a * r j) (b * r j)) (Q A j v) = Q A j v) :
    GraphControl x.F.energy (unitary A) ∧ GraphControl x.F.energy (unitary A).symm := by
  let a' := min a (16 * c.mass)
  let b' := max b (17 * c.mass)
  have hm := mass_pos (c := c)
  have ha' : 0 < a' := lt_min ha (by positivity)
  have hab' : a' ≤ b' := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  let l (j : ℕ) := a' * r j
  let u (j : ℕ) := b' * r j
  have hr (j : ℕ) : (1 : ℝ) ≤ r j := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ j
    exact one_le_pow₀ (by norm_num)
  have h₀ (j : ℕ) : 0 ≤ r j := zero_le_one.trans (hr j)
  obtain ⟨k, hk⟩ := exists_nat_gt (b' / a')
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self.le
  have hgap : b' < a' * (2 : ℝ) ^ k :=
    mul_comm ((2 : ℝ) ^ k) a' ▸ (div_lt_iff₀ ha').mp (hk.trans_le hk')
  refine (blocks A).graphControls x.F.energy l u
    (fun j => mul_nonneg ha'.le (h₀ j)) (fun j => mul_le_mul_of_nonneg_right hab' (h₀ j))
    (fun j v => ?_) (ClockBlocks.dyadicBandMultiplicity l u ha' hgap (fun _ => le_rfl) (fun _ => le_rfl))
    (ordinaryEnergy_nonnegative x) (W := 1 + b' / a') (by positivity) ?_
  · have hq : x.F.energy.P (Icc (l j) (u j)) (Q A j v) = Q A j v := by
      apply energy_widen measurableSet_Icc measurableSet_Icc _ (source j v)
      exact Icc_subset_Icc (mul_le_mul_of_nonneg_right (min_le_left _ _) (h₀ j))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (h₀ j))
    have hi (w : x.H.E) :
        x.F.energy.P (Icc (l j) (u j)) (image A j w) = image A j w := by
      apply PhysicalBindingShiftGraph.vacancy_fixes_energy (EmissionBanks.depthPatch x (true, j) 0)
        measurableSet_Icc _ (image_vacancy A j w)
      intro d hd
      have hlo : 16 * r j ≤ d := hd.1
      have hhi : d ≤ 16 * r j + 1 := hd.2.le
      refine ⟨?_, ?_⟩
      · calc
          l j ≤ (16 * c.mass) * r j := mul_le_mul_of_nonneg_right (min_le_right _ _) (h₀ j)
          _ = c.mass * (16 * r j) := by ring
          _ ≤ c.mass * d := mul_le_mul_of_nonneg_left hlo hm.le
      · calc
          c.mass * d ≤ c.mass * (16 * r j + 1) := mul_le_mul_of_nonneg_left hhi hm.le
          _ ≤ c.mass * (17 * r j) := mul_le_mul_of_nonneg_left (by linarith [hr j]) hm.le
          _ = (17 * c.mass) * r j := by ring
          _ ≤ u j := mul_le_mul_of_nonneg_right (le_max_right _ _) (h₀ j)
    change x.F.energy.P (Icc (l j) (u j)) (Q A j v + image A j ((image A j).adjoint v)) = _
    rw [map_add, hq, hi]
    rfl
  · intro j
    simpa only [l, u, Real.rpow_one] using
      linear_band_ratio ha' (ha'.le.trans hab') (h₀ j)

def factorMapOfSourceBands (b : ElementaryBoundary c) (h : Actions A)
    (same : (⟨b.H, b.boundary⟩ : Sigma (BoundaryData c)) = ⟨x.H, x.θ.boundary⟩)
    (low : ∀ j v, BindingChainAssembly.lowNumber x (Q A j v) = 0)
    {a b' : ℝ} (ha : 0 < a) (hab : a ≤ b')
    (source : ∀ j v, x.F.energy.P (Icc (a * r j) (b' * r j)) (Q A j v) = Q A j v) :
    FactorMap b :=
  let graphs := graphControls A ha hab source
  factorMap A b h same low graphs.1 graphs.2

end QG.Scalar.Microscopic.PhysicalClockFactor
