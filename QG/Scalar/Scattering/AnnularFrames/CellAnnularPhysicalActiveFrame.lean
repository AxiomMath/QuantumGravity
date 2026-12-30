import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalColumnSource

/-! The literal Cartesian-wave active frame for the physical annular map. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay
open BindingSourceBundle (InternalFibre MomentumBundle)
open private trialNormalization trialSpatialChart_quasi
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private internalInner_eq hilbertRep_squareIntegrable hilbertColumn_sum_ae
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalColumnSource
open private physicalActive_vacuumCommute
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalFrameFibre
open private fibreMask_ae from QG.Scalar.Scattering.Reserves.PhysicalAxialCuts
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private structure PointColumns where
  rank : ℕ
  vector : Fin rank → InternalFibre

private def pointColumns (A : InternalFibre →L[ℂ] InternalFibre) : PointColumns :=
  if hf : FiniteDimensional ℂ A.toLinearMap.range then
    letI := hf
    ⟨Module.finrank ℂ A.toLinearMap.range, fun a =>
      (stdOrthonormalBasis ℂ A.toLinearMap.range a : A.toLinearMap.range).val⟩
  else ⟨0, Fin.elim0⟩

private theorem pointColumns_spec (A : InternalFibre →L[ℂ] InternalFibre)
    (hA : IsStarProjection A) (hf : FiniteDimensional ℂ A.toLinearMap.range) :
    Orthonormal ℂ (pointColumns A).vector ∧
      (∀ a, (pointColumns A).vector a ∈ A.toLinearMap.range) ∧
      ∀ v, A v = ∑ a, ⟪(pointColumns A).vector a, v⟫_ℂ • (pointColumns A).vector a := by
  let R := A.toLinearMap.range
  let : FiniteDimensional ℂ R := hf
  let b := stdOrthonormalBasis ℂ R
  rw [pointColumns, dite_eq_left hf]
  refine ⟨?_, fun a => (b a).property, ?_⟩
  · apply orthonormal_iff_ite.mpr
    intro a a'
    exact orthonormal_iff_ite.mp b.orthonormal a a'
  · intro v
    have hAs : A.toLinearMap.IsSymmetricProjection :=
      ⟨congrArg ContinuousLinearMap.toLinearMap hA.1.eq,
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA.2⟩
    obtain ⟨_, heq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hAs
    have h := congrArg Subtype.val (b.orthogonalProjectionOnto_apply_eq_sum v)
    change A v = ∑ a, ⟪(b a : InternalFibre), v⟫_ℂ • (b a : InternalFibre)
    rw [show A v = R.starProjection v from DFunLike.congr_fun heq v]
    simpa only [Submodule.starProjection_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower] using h

private theorem maskFixed_support {c : Constants} {M : UpperMesh} {j : ℕ} {P : Space3}
    (u : InternalFibre) (hu : freeCellInternalCut c M j P u = u) (n : ℕ) :
    ∀ᵐ q ∂volume, energy c (atSpatial c P q) ∉ M.cell j → (fun s => u n s q) = 0 := by
  have h (s : Spins (n+1)) : u n s =ᵐ[volume]
      {q : Shell n | energy c (atSpatial c P q) ∈ M.cell j}.indicator (u n s) := by
    let D (m : ℕ) := {q : Shell m | energy c (atSpatial c P q) ∈ M.cell j}
    have hD (m : ℕ) : MeasurableSet (D m) :=
      ((CellRegion.energy_measurable c (m+1)).comp
        ((measurable_atSpatial c m).comp (measurable_const.prodMk measurable_id))) measurableSet_Ico
    have h := fibreMask_ae D hD u n s
    change freeCellInternalCut c M j P u n s =ᵐ[volume] _ at h
    rwa [hu] at h
  filter_upwards [ae_all_iff.mpr h] with q hq
  intro hq'
  funext s
  rw [hq s, indicator_of_notMem (show q ∉ {r : Shell n | energy c (atSpatial c P r) ∈ M.cell j}
    from hq')]
  rfl

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}
    (F : FrameSourceData x M X) (ϑ : Cutoff)

private def cartesianCellField (j : ℕ) : Space3 → InternalFibre →L[ℂ] InternalFibre :=
  Classical.choose (physicalCellCartesian_finite F ϑ j)

private theorem cartesianCellField_spec (j : ℕ) :
    (∀ u : MomentumBundle, activeCellCartesian F ϑ j u =ᵐ[volume]
      fun P => cartesianCellField F ϑ j P (u P)) ∧
    (∀ᵐ P ∂volume, IsStarProjection (cartesianCellField F ϑ j P) ∧
      FiniteDimensional ℂ (cartesianCellField F ϑ j P).toLinearMap.range ∧
        freeCellInternalCut c M j P * cartesianCellField F ϑ j P = cartesianCellField F ϑ j P) :=
  Classical.choose_spec (physicalCellCartesian_finite F ϑ j)

/-- The finite orthonormal active columns in the same Cartesian momentum,
remaining-wave and spin coordinates as the original Fock waves. -/
def physicalActiveFrame : FibreFrame c M where
  rank j P := (pointColumns (cartesianCellField F ϑ j P)).rank
  column j P a n q s := (pointColumns (cartesianCellField F ϑ j P)).vector a n s q
  orthonormal j := by
    filter_upwards [(cartesianCellField_spec F ϑ j).2] with P hP
    intro a b
    let B := (pointColumns (cartesianCellField F ϑ j P)).vector
    have hB := (pointColumns_spec _ hP.1 hP.2.1).1
    rw [← internalInner_eq (B a) (B b) _ _
      (fun n s => Filter.EventuallyEq.rfl) (fun n s => Filter.EventuallyEq.rfl)]
    exact orthonormal_iff_ite.mp hB a b
  squareIntegrable j := ae_of_all _ fun P a =>
    hilbertRep_squareIntegrable ((pointColumns (cartesianCellField F ϑ j P)).vector a)
  cellSupport j := by
    filter_upwards [(cartesianCellField_spec F ϑ j).2] with P hP
    intro a n
    let A := cartesianCellField F ϑ j P
    let b := (pointColumns A).vector a
    obtain ⟨v, hv⟩ := (pointColumns_spec A hP.1 hP.2.1).2.1 a
    have hb : freeCellInternalCut c M j P b = b := by
      rw [← show A v = b from hv]
      exact DFunLike.congr_fun hP.2.2 v
    exact maskFixed_support b hb n

private def withoutVacuum (v : x.H.E) : trialPositive x := by
  let N := x.F.number.P {(0 : ℝ)}
  have hN : N * N = N := by
    change x.F.number.P {(0 : ℝ)} * x.F.number.P {(0 : ℝ)} = x.F.number.P {(0 : ℝ)}
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
  refine ⟨v - N v, ?_⟩
  change N (v - N v) = 0
  rw [map_sub, show N (N v) = N v from DFunLike.congr_fun hN v, sub_self]

private theorem withoutVacuum_wave (v : x.H.E) (n : ℕ) :
    ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell n ∂volume,
      fibreWave x (withoutVacuum v).val P n q = fibreWave x v P n q := by
  let N := x.F.number.P {(0 : ℝ)}
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have h := S.wave_add (n+1) (withoutVacuum v).val (N v)
  have hv : (withoutVacuum v).val + N v = v := sub_add_cancel _ _
  rw [hv] at h
  have hN := x.F.count {(0 : ℝ)} (measurableSet_singleton _) (n+1) v
  have hn : ((n+1 : ℕ) : ℝ) ∉ ({0} : Set ℝ) := by
    simpa only [mem_singleton_iff, Nat.cast_add, Nat.cast_one] using
      (show (0 : ℝ) < (n : ℝ) + 1 by positivity).ne'
  have he : x.F.wave (n+1) (withoutVacuum v).val =ᵐ[volume] x.F.wave (n+1) v := by
    filter_upwards [h, hN] with k hk hnk
    change x.F.wave (n+1) v k = x.F.wave (n+1) (withoutVacuum v).val k +
      x.F.wave (n+1) (N v) k at hk
    rw [show x.F.wave (n+1) (N v) k = 0 by simpa only [ite_eq_right hn] using hnk, add_zero] at hk
    exact hk.symm
  have hcomp : ∀ᵐ z : Space3 × Shell n ∂volume,
      x.F.wave (n+1) (withoutVacuum v).val (trialSpatialChart c n z) =
        x.F.wave (n+1) v (trialSpatialChart c n z) :=
    (trialSpatialChart_quasi c n).ae (p := fun k =>
      x.F.wave (n+1) (withoutVacuum v).val k = x.F.wave (n+1) v k) he
  exact Measure.ae_ae_eq_curry_of_prod hcomp

private theorem physicalActive_kills_vacuum :
    physicalActiveProjection F ϑ * x.F.number.P {(0 : ℝ)} = 0 := by
  let A := physicalActiveProjection F ϑ
  let N := x.F.number.P {(0 : ℝ)}
  have hN3 : N * numberAt x 3 = 0 := by
    change x.F.number.P {(0 : ℝ)} * x.F.number.P {(3 : ℝ)} = 0
    have h : ({(0 : ℝ)} : Set ℝ) ∩ {3} = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (by norm_num))
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), h,
      jointEvent_empty]
  calc
    A * N = N * A := (physicalActive_vacuumCommute F ϑ).eq
    _ = N * (numberAt x 3 * A) := congrArg (N * ·) (physicalActiveProjection_count F ϑ).symm
    _ = 0 := by rw [← mul_assoc, hN3, zero_mul]

private theorem trialNormalization_ne_zero (c : Constants) : (trialNormalization c : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (inv_pos.mpr (pow_pos c.quantum 3)) _).ne'

private theorem internalInner_trialNormalization (b u : InternalFibre) (a w : CellFrame.Fibre)
    (h : ∀ n s, b n s =ᵐ[volume] fun q => a n q s)
    (hw : ∀ n s, u n s =ᵐ[volume] fun q => (trialNormalization c : ℂ) * w n q s) :
    ⟪b, u⟫_ℂ = (trialNormalization c : ℂ) * fibreInner a w := by
  let κ : ℂ := trialNormalization c
  have hk : κ ≠ 0 := trialNormalization_ne_zero c
  have hscaled (n : ℕ) (s : Spins (n+1)) :
      (κ⁻¹ • u : InternalFibre) n s =ᵐ[volume] fun q => w n q s := by
    simp only [lp.coeFn_smul, Pi.smul_apply]
    filter_upwards [Lp.coeFn_smul κ⁻¹ (u n s), hw n s] with q hq hr
    rw [hq, Pi.smul_apply, smul_eq_mul, hr]
    change κ⁻¹ * (κ * w n q s) = w n q s
    rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [← internalInner_eq b (κ⁻¹ • u) a w h hscaled, ← inner_smul_right, smul_smul,
    mul_inv_cancel₀ hk, one_smul]

/-- Exact free-wave projection by the constructed columns for every input
on the original physical carrier. -/
theorem physicalActiveFrame_projects :
    (physicalActiveFrame F ϑ).projects x (physicalActiveProjection F ϑ) := by
  intro j v
  let A := cartesianCellField F ϑ j
  let p := withoutVacuum v
  let T := trialPositiveRestrict x (physicalActiveProjection F ϑ)
    (physicalActive_vacuumCommute F ϑ)
  let q := trialFreeCell x M j (T p)
  let u := trialPositiveBundle x p
  have haut : activeCellCartesian F ϑ j u = trialPositiveBundle x q := by
    change trialBundleLift x (trialFreeCell x M j) (trialBundleLift x T (trialPositiveBundle x p)) = _
    rw [trialBundleLift_apply, trialBundleLift_apply]
  have hqv : q.val = cellProjection x M j (physicalActiveProjection F ϑ v) := by
    change cellProjection x M j (physicalActiveProjection F ϑ (v - x.F.number.P {0} v)) = _
    rw [map_sub, show physicalActiveProjection F ϑ (x.F.number.P {0} v) = 0 from
      DFunLike.congr_fun (physicalActive_kills_vacuum F ϑ) v, sub_zero]
  have hin (n : ℕ) (s : Spins (n+1)) :
      ∀ᵐ P ∂volume, u P n s =ᵐ[volume]
        fun k => (trialNormalization c : ℂ) * fibreWave x v P n k s := by
    filter_upwards [trialPositiveBundle_ae x p n s, withoutVacuum_wave (x := x) v n] with P hu hv
    filter_upwards [hu, hv] with k hk hkv
    exact hk.trans (congrArg (fun w : Spins (n+1) → ℂ => (trialNormalization c : ℂ) * w s) hkv)
  have hout (n : ℕ) (s : Spins (n+1)) :
      ∀ᵐ P ∂volume, trialPositiveBundle x q P n s =ᵐ[volume]
        fun k => (trialNormalization c : ℂ) *
          fibreWave x (cellProjection x M j (physicalActiveProjection F ϑ v)) P n k s := by
    have h := trialPositiveBundle_ae x q n s
    change ∀ᵐ P ∂volume, trialPositiveBundle x q P n s =ᵐ[volume]
      fun k => (trialNormalization c : ℂ) * fibreWave x q.val P n k s at h
    rwa [hqv] at h
  have happ := (cartesianCellField_spec F ϑ j).1 u
  rw [haut] at happ
  filter_upwards [(cartesianCellField_spec F ϑ j).2, happ,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (hin n)),
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (hout n))] with P hP hA hi ho
  let B := (pointColumns (A P)).vector
  let w := fibreWave x v P
  let b (a : Fin (pointColumns (A P)).rank) : CellFrame.Fibre := fun n k s => B a n s k
  let κ : ℂ := trialNormalization c
  have hsum : trialPositiveBundle x q P = ∑ a, ⟪B a, u P⟫_ℂ • B a := by
    exact hA.trans ((pointColumns_spec _ hP.1 hP.2.1).2.2 _)
  have hinner (a : Fin (pointColumns (A P)).rank) :
      ⟪B a, u P⟫_ℂ = κ * fibreInner (b a) w :=
    internalInner_trialNormalization (B a) (u P) (b a) w (fun n s => Filter.EventuallyEq.rfl) hi
  intro n
  apply ae_all_iff.mpr
  intro s
  have hs := hilbertColumn_sum_ae B (fun a => ⟪B a, u P⟫_ℂ) n s
  rw [← hsum] at hs
  filter_upwards [ho n s, hs] with k hk hcoef
  apply mul_left_cancel₀ (trialNormalization_ne_zero c)
  change κ * fibreWave x (cellProjection x M j (physicalActiveProjection F ϑ v)) P n k s =
    κ * ∑ a, fibreInner (b a) w * b a n k s
  rw [← hk, hcoef, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hinner a, mul_assoc]

/-- Construct the physical comparison frame from the supplied source and
reference geometry and the chosen annular profile. -/
def physicalFrameFromSource : Data x M X :=
  physicalFrame F ϑ (physicalActiveFrame F ϑ) (physicalActiveFrame_projects F ϑ)

end QG.Scalar.Scattering.AnnularFrame
