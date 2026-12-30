import QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
import QG.Scalar.Integration.LocalTests.RegisteredNearbyForm

/-! Hilbert-space compression of the nearby multiplier error. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Recognition (lawZero)
open RegisteredSplitting.ColourSeries (bandSpace)

open private positionCoord from QG.Canonical.RadialDelay
open private positionCoord_inner_number from QG.Scalar.Integration.LocalTests.RegisteredNearbyForm
open private number_sector_norm_sq_hasSum from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound
open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- All spin-indexed position coordinates in the fixed number sector. -/
def hitCoord {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E) :
    PiLp 2 (fun _ : Spins n => Lp ℂ 2 (volume : Measure (Position n))) :=
  WithLp.toLp 2 (fun s => positionCoord x s v)

private theorem hitNumber_idem {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E) :
    x.F.number.P {(n : ℝ)} (x.F.number.P {(n : ℝ)} v) = x.F.number.P {(n : ℝ)} v := by
  have hp := x.F.number.inter {(n : ℝ)} {(n : ℝ)} (measurableSet_singleton _)
    (measurableSet_singleton _)
  rw [inter_self] at hp
  exact (DFunLike.congr_fun hp v).symm

private theorem hitCoord_norm {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E) :
    ‖hitCoord x n v‖ = ‖x.F.number.P {(n : ℝ)} v‖ := by
  let P := x.F.number.P {(n : ℝ)}
  have hp : ⟪P v, P v⟫_ℂ = ⟪v,P v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      (x.F.number.symm {(n : ℝ)} (measurableSet_singleton _)).adjoint_eq,
      hitNumber_idem x n v]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), PiLp.inner_apply]
  exact congrArg RCLike.re ((positionCoord_inner_number x n v v).trans hp.symm)

private theorem hitSector_error {c : Constants} (x : Realized c) (g : Bump) (D : ℝ)
    (n : ℕ) (v : x.H.E) :
    ‖x.F.number.P {(n : ℝ)} v - nearbySector x g n D v‖ ≤
      ‖hitCoord x n v - WithLp.toLp 2 (fun s : Spins n =>
        nearbyMultiplier c g D Finset.univ (hitCoord x n v s))‖ := by
  let P := x.F.number.P {(n : ℝ)}
  let z := P v - nearbySector x g n D v
  let e := hitCoord x n v - WithLp.toLp 2 (fun s : Spins n =>
    nearbyMultiplier c g D Finset.univ (hitCoord x n v s))
  change ‖z‖ ≤ ‖e‖
  have hz : P z = z := by
    have hp := number_nearbySector x g n D (measurableSet_singleton (n : ℝ))
    rw [ite_eq_left (mem_singleton _)] at hp
    change P (P v - nearbySector x g n D v) = _
    rw [map_sub, hitNumber_idem x n v, show P (nearbySector x g n D v) = _ from
      DFunLike.congr_fun hp v]
  have hInner : ⟪hitCoord x n z, e⟫_ℂ = ⟪z,z⟫_ℂ := by
    rw [PiLp.inner_apply]
    change (∑ s : Spins n, ⟪positionCoord x s z, positionCoord x s v -
      nearbyMultiplier c g D Finset.univ (positionCoord x s v)⟫_ℂ) = ⟪z,z⟫_ℂ
    simp_rw [inner_sub_right]
    rw [Finset.sum_sub_distrib, positionCoord_inner_number, ← nearbySector_inner, ← inner_sub_right]
  have hb := norm_inner_le_norm (𝕜 := ℂ) (hitCoord x n z) e
  rw [hInner, hitCoord_norm, hz, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg z)] at hb
  by_cases hzero : z = 0
  · rw [hzero, norm_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hb) (norm_pos_iff.mpr hzero)

/-- A uniform multiplier defect on the occupied count sectors bounds the
defect of the full compressed nearby test by the same relative error. -/
theorem hitCompression {c : Constants} (x : Realized c) (g : Bump) (D : ℝ)
    {m : ℕ} {ε : ℝ} (he : 0 ≤ ε) (v : x.H.E) (hv : finiteCount x m v)
    (h : ∀ n ≤ m, ‖hitCoord x n v - WithLp.toLp 2 (fun s : Spins n =>
      nearbyMultiplier c g D Finset.univ (hitCoord x n v s))‖ ≤ ε * ‖hitCoord x n v‖) :
    ‖v - nearbyFull x g D v‖ ≤ ε * ‖v‖ := by
  let z := v - nearbyFull x g D v
  let P (n : ℕ) := x.F.number.P {(n : ℝ)}
  have hp (n : ℕ) : P n (nearbyFull x g D v) = nearbySector x g n D v := by
    have hComm := (nearbyFull_count x g D (measurableSet_singleton (n : ℝ))).eq
    exact (DFunLike.congr_fun hComm v).symm.trans (DFunLike.congr_fun (nearbyFull_cut x g D n) v)
  have hb (n : ℕ) : ‖P n z‖^2 ≤ ε^2 * ‖P n v‖^2 := by
    by_cases hn : n ≤ m
    · have hle := (hitSector_error x g D n v).trans (h n hn)
      rw [hitCoord_norm] at hle
      change ‖P n (v - nearbyFull x g D v)‖^2 ≤ _
      rw [map_sub, hp, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · have hEmpty : ({(n : ℝ)} : Set ℝ) ∩ Iic (m : ℝ) = ∅ :=
        disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr (by simpa using hn))
      have hZero : P n v = 0 := by
        calc
          P n v = (P n * x.F.number.P (Iic (m : ℝ))) v := congrArg (P n) hv.symm
          _ = x.F.number.P ∅ v := by
            rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Iic, hEmpty]
          _ = 0 := (lawZero x.F.number MeasurableSet.empty v).mp measure_empty
      have hNearZero : P n (nearbyFull x g D v) = 0 := by
        rw [hp, ← show nearbyFull x g D (P n v) = nearbySector x g n D v from
          DFunLike.congr_fun (nearbyFull_cut x g D n) v, hZero, map_zero]
      change ‖P n (v - nearbyFull x g D v)‖^2 ≤ _
      simp only [map_sub, hZero, hNearZero, sub_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, le_refl]
  have hzSum := number_sector_norm_sq_hasSum (x := x) z
  have hvSum := (number_sector_norm_sq_hasSum (x := x) v).mul_left (ε^2)
  apply le_of_sq_le_sq _ (mul_nonneg he (norm_nonneg v))
  change ‖z‖^2 ≤ (ε * ‖v‖)^2
  rw [mul_pow, ← hzSum.tsum_eq, ← hvSum.tsum_eq]
  exact hzSum.summable.tsum_le_tsum hb hvSum.summable

/-- The orthogonal band compression can only decrease the nearby defect
on a vector in the band. -/
theorem hitCompression_band (c : Constants) (V : Set Space3) (g : Bump) (D : ℝ)
    (v : (bandSpace c V).E) :
    let u : (base c).H.E := bandInclusion c V v
    ‖v - nearbyBand c V g D v‖ ≤ ‖u - nearbyFull (base c) g D u‖ := by
  let U : (bandSpace c V).E →L[ℂ] (base c).H.E := bandInclusion c V
  have hUV : U.adjoint (U v) = v := DFunLike.congr_fun
    (U.norm_map_iff_adjoint_comp_self.mp (fun _ => rfl)) v
  have hU : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound U zero_le_one fun w =>
    (one_mul ‖w‖).symm.le
  have hAdj : ‖U.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hU
  change ‖v - U.adjoint (nearbyFull (base c) g D (U v))‖ ≤
    ‖U v - nearbyFull (base c) g D (U v)‖
  calc
    _ = ‖U.adjoint (U v - nearbyFull (base c) g D (U v))‖ := by rw [map_sub, hUV]
    _ ≤ _ := by simpa only [one_mul] using
      U.adjoint.le_of_opNorm_le hAdj (U v - nearbyFull (base c) g D (U v))

end QG.Scalar.Integration.RegisteredNearby
