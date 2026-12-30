import QG.Scalar.Integration.LocalTests.RegisteredNearbyBounds
import QG.Scalar.Scattering.Delay.DelayOrthogonalPieces
import QG.Scalar.Scattering.UpperClock.Operators.UpperProtected
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound

/-! The nearby test at fixed distance on the entire physical Fock
space. The sum is strong, with the exact input-count majorant. -/

noncomputable section

open Filter Set
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private fixedSubspace mem_fixedSubspace fixedSubspaces_orthogonal
  from QG.Scalar.Scattering.Delay.DelayOrthogonalPieces
open private number_projection_event from QG.Scalar.Scattering.UpperClock.Operators.UpperProtected
open private number_sector_norm_sq_hasSum from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} (x : Realized c) (g : Bump) (D : ℝ)

theorem nearbySector_price (n : ℕ) (v : x.H.E) :
    ‖nearbySector x g n D v‖^2 ≤ ‖x.F.number.P {(n : ℝ)} v‖^2 := by
  have h := nearbySector_number x g n D (measurableSet_singleton (n : ℝ))
  rw [ite_eq_left (mem_singleton _)] at h
  have hp := (nearbySector x g n D).le_of_opNorm_le (nearbySector_norm x g n D)
    (x.F.number.P {(n : ℝ)} v)
  rw [one_mul, show nearbySector x g n D (x.F.number.P {(n : ℝ)} v) = _ from
    DFunLike.congr_fun h v] at hp
  exact pow_le_pow_left₀ (norm_nonneg _) hp 2

private theorem nearbySum_aux (v : x.H.E) :
    Summable (fun n => nearbySector x g n D v) ∧
    ‖∑' n, nearbySector x g n D v‖^2 = ∑' n, ‖nearbySector x g n D v‖^2 := by
  let P (n : ℕ) := x.F.number.P {(n : ℝ)}
  have hP (n : ℕ) : (P n).adjoint = P n := x.F.number.symm _ (measurableSet_singleton _)
  have hD ⦃m n : ℕ⦄ (hne : m ≠ n) (w : x.H.E) : P m (P n w) = 0 := by
    have h := number_projection_event x n (measurableSet_singleton (m : ℝ))
    rw [ite_eq_right (show (n : ℝ) ∉ ({(m : ℝ)} : Set ℝ) by simpa using hne.symm)] at h
    exact DFunLike.congr_fun h w
  have hfix (n : ℕ) : P n (nearbySector x g n D v) = nearbySector x g n D v := by
    have h := number_nearbySector x g n D (measurableSet_singleton (n : ℝ))
    rw [ite_eq_left (mem_singleton _)] at h
    exact DFunLike.congr_fun h v
  let u (n : ℕ) : fixedSubspace (P n) :=
    ⟨nearbySector x g n D v, (mem_fixedSubspace _ _).mpr (hfix n)⟩
  have hF := fixedSubspaces_orthogonal P hP hD
  have hm : Summable (fun n => ‖nearbySector x g n D v‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => nearbySector_price x g D n v)
      (number_sector_norm_sq_hasSum (x := x) v).summable
  have hs : Summable (fun n => nearbySector x g n D v) :=
    (hF.summable_iff_norm_sq_summable u).mpr hm
  exact ⟨hs, tendsto_nhds_unique_of_forall (hs.hasSum.norm.pow 2) hm.hasSum
    (fun s => hF.norm_sum u s)⟩

private theorem nearbySum_bound (v : x.H.E) : ‖∑' n, nearbySector x g n D v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [(nearbySum_aux x g D v).2]
  have h := number_sector_norm_sq_hasSum (x := x) v
  have hle (n : ℕ) := nearbySector_price x g D n v
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle h.summable
  exact (hs.tsum_le_tsum hle h.summable).trans_eq h.tsum_eq

private def nearbyLinear : x.H.E →ₗ[ℂ] x.H.E where
  toFun v := ∑' n, nearbySector x g n D v
  map_add' v w := by
    simp only [map_add]
    exact (nearbySum_aux x g D v).1.tsum_add (nearbySum_aux x g D w).1
  map_smul' a v := by
    simp only [map_smul, RingHom.id_apply]
    exact (nearbySum_aux x g D v).1.tsum_const_smul a

def nearbyFull : Op x.H :=
  (nearbyLinear x g D).mkContinuous 1 fun v => (nearbySum_bound x g D v).trans_eq (one_mul _).symm

theorem nearbyFull_sum (v : x.H.E) :
    HasSum (fun n => nearbySector x g n D v) (nearbyFull x g D v) :=
  (nearbySum_aux x g D v).1.hasSum

theorem nearbyFull_square (v : x.H.E) :
    ‖nearbyFull x g D v‖^2 = ∑' n, ‖nearbySector x g n D v‖^2 :=
  (nearbySum_aux x g D v).2

theorem nearbyFull_norm : ‖nearbyFull x g D‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
    (nearbySum_bound x g D v).trans_eq (one_mul _).symm

theorem nearbyFull_count {U : Set ℝ} (hU : MeasurableSet U) :
    Commute (nearbyFull x g D) (x.F.number.P U) := by
  apply ContinuousLinearMap.ext
  intro v
  have he (n : ℕ) : nearbySector x g n D * x.F.number.P U = x.F.number.P U * nearbySector x g n D :=
    (nearbySector_number x g n D hU).trans (number_nearbySector x g n D hU).symm
  exact (nearbyFull_sum x g D _).unique (((nearbyFull_sum x g D v).mapL (x.F.number.P U)).congr_fun
    fun n => DFunLike.congr_fun (he n) v)

theorem nearbyFull_cut (n : ℕ) :
    nearbyFull x g D * x.F.number.P {(n : ℝ)} = nearbySector x g n D := by
  apply ContinuousLinearMap.ext
  intro v
  have h := nearbyFull_sum x g D (x.F.number.P {(n : ℝ)} v)
  refine h.unique ((hasSum_ite_eq n (nearbySector x g n D v)).congr_fun fun m => ?_)
  have hp := nearbySector_number x g m D (measurableSet_singleton (n : ℝ))
  rw [mem_singleton_iff, Nat.cast_inj] at hp
  change (nearbySector x g m D * x.F.number.P {(n : ℝ)}) v = _
  rw [hp]
  split
  · subst m
    rfl
  · rfl

end QG.Scalar.Integration.RegisteredNearby
