import QG.Scalar.Scattering.PairComparison.PairShiftProject
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.PhaseSpace.Spectator

/-! The global Fock projection onto exactly two scalar slots. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical

open private spinTensorCount spinTensorMask spinTensorMask_valid spinTensorCount_append
  from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private symmetricSector_zero from QG.Scalar.Scattering.Radial.Injections
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly
open private ae_wave_append_dilate from QG.Scalar.Scattering.PhaseSpace.Spectator

variable {c : Constants}

private def fastTwoScalarsMask {n : ℕ} (f : Sector n) : Sector n :=
  fun k i => if spinTensorCount i + 2 = n then f k i else 0

private theorem fastTwoScalarsMask_valid {n : ℕ} {f : Sector n} (hf : SymmetricSector f) :
    SymmetricSector (fastTwoScalarsMask f) := by
  by_cases hn : 2 ≤ n
  · have hCount (i : Spins n) : spinTensorCount i + 2 = n ↔ spinTensorCount i = n - 2 := by
      omega
    have hMask : fastTwoScalarsMask f = spinTensorMask (n - 2) f := by
      funext k i
      exact if_congr (hCount i) rfl rfl
    rw [hMask]
    exact spinTensorMask_valid (n - 2) hf
  · have hzero : fastTwoScalarsMask f = 0 := by
      funext k i
      have hi : spinTensorCount i + 2 ≠ n := by omega
      simp only [fastTwoScalarsMask, ite_eq_right hi, Pi.zero_apply]
    rw [hzero]
    exact symmetricSector_zero n

private theorem fastTwoScalarsMask_bound {n : ℕ} {f : Sector n} (hf : SymmetricSector f) :
    (sectorInner (fastTwoScalarsMask f) (fastTwoScalarsMask f)).re ≤ (sectorInner f f).re := by
  rw [sectorInner_diag_re, sectorInner_diag_re]
  apply integral_mono
  · exact integrable_finsetSum _ fun i _ =>
      ((fastTwoScalarsMask_valid hf).1 i).integrable_norm_pow (p := 2) (by decide)
  · exact integrable_finsetSum _ fun i _ => (hf.1 i).integrable_norm_pow (p := 2) (by decide)
  intro k
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : spinTensorCount i + 2 = n <;> simp [fastTwoScalarsMask, hi]

private theorem fastTwoScalarsMask_add (x : Realized c) (n : ℕ) (u v : x.H.E) :
    fastTwoScalarsMask (x.F.wave n (u + v)) =ᵐ[volume]
      fastTwoScalarsMask (x.F.wave n u) + fastTwoScalarsMask (x.F.wave n v) := by
  filter_upwards [(fockSectorCoordinates x.F).wave_add n u v] with k hk
  funext i
  change x.F.wave n (u + v) k = x.F.wave n u k + x.F.wave n v k at hk
  by_cases hi : spinTensorCount i + 2 = n <;> simp [fastTwoScalarsMask, hi, hk]

private theorem fastTwoScalarsMask_smul (x : Realized c) (n : ℕ) (a : ℂ) (v : x.H.E) :
    fastTwoScalarsMask (x.F.wave n (a • v)) =ᵐ[volume] a • fastTwoScalarsMask (x.F.wave n v) := by
  filter_upwards [(fockSectorCoordinates x.F).wave_smul n a v] with k hk
  funext i
  change x.F.wave n (a • v) k = a • x.F.wave n v k at hk
  by_cases hi : spinTensorCount i + 2 = n <;> simp [fastTwoScalarsMask, hi, hk]

/-- Keep the spin columns with exactly two scalar slots in every occupation. -/
def fastTwoScalars (x : Realized c) : Op x.H :=
  assembleFockOperator x.F (fun n v => fastTwoScalarsMask (x.F.wave n v))
    (fun n v => fastTwoScalarsMask_valid (x.F.valid n v))
    (fun n v => by simpa only [one_pow, one_mul] using fastTwoScalarsMask_bound (x.F.valid n v))
    (fastTwoScalarsMask_add x) (fastTwoScalarsMask_smul x) (C := 1) zero_le_one

theorem fastTwoScalars_wave (x : Realized c) (n : ℕ) (v : x.H.E) :
    x.F.wave n (fastTwoScalars x v) =ᵐ[volume]
      fun k i => if spinTensorCount i + 2 = n then x.F.wave n v k i else 0 :=
  assembleFockOperator_wave x.F _ _ _ _ _ zero_le_one n v

theorem fastTwoScalars_star (x : Realized c) : IsStarProjection (fastTwoScalars x) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change fastTwoScalars x (fastTwoScalars x v) = fastTwoScalars x v
    apply wave_extensionality x.F
    intro n
    filter_upwards [fastTwoScalars_wave x n (fastTwoScalars x v), fastTwoScalars_wave x n v]
      with k hLeft hRight
    rw [hLeft, hRight]
    funext i
    by_cases hi : spinTensorCount i + 2 = n <;> simp [hi]
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    have hInner (n : ℕ) :
        sectorInner (x.F.wave n (fastTwoScalars x u)) (x.F.wave n v) =
          sectorInner (x.F.wave n u) (x.F.wave n (fastTwoScalars x v)) := by
      unfold sectorInner
      apply integral_congr_ae
      filter_upwards [fastTwoScalars_wave x n u, fastTwoScalars_wave x n v] with k hu hv
      rw [hu, hv]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : spinTensorCount i + 2 = n <;> simp [hi]
    exact ((x.F.inner (fastTwoScalars x u) v).congr_fun (fun n => (hInner n).symm)).unique
      (x.F.inner u (fastTwoScalars x v))

private theorem fastTwoScalars_commute (x : Realized c) (A : Op x.H)
    (hA : ∀ n, ∃ g : Shell n → ℂ, ∀ v,
      x.F.wave n (A v) =ᵐ[volume] fun k => g k • x.F.wave n v k) (v : x.H.E) :
    fastTwoScalars x (A v) = A (fastTwoScalars x v) := by
  apply wave_extensionality x.F
  intro n
  obtain ⟨g, hg⟩ := hA n
  filter_upwards [fastTwoScalars_wave x n (A v), fastTwoScalars_wave x n v,
    hg v, hg (fastTwoScalars x v)] with k hLeft hMask hInput hRight
  rw [hLeft, hRight, hMask, hInput]
  funext i
  by_cases hi : spinTensorCount i + 2 = n <;> simp [hi]

theorem fastTwoScalars_free (x : Realized c) (t : ℝ) (v : x.H.E) :
    fastTwoScalars x (x.F.free t v) = x.F.free t (fastTwoScalars x v) := by
  apply fastTwoScalars_commute x (x.F.free t)
  intro n
  exact ⟨fun k => forward c.hbar t (freeTotal c.hbar k).1,
    fun w => fock_energy_bounded_wave x.F (forwardBB c.hbar t) n w⟩

theorem fastTwoScalars_cut (x : Realized c) (B : ℝ) (N : ℕ) (v : x.H.E) :
    fastTwoScalars x (LowerClock.cut x B N v) = LowerClock.cut x B N (fastTwoScalars x v) := by
  apply fastTwoScalars_commute
  intro n
  refine ⟨fun k => if n ∈ Finset.Icc 2 N ∧ (freeTotal c.hbar k).1 ∈
    LowerClock.energySlice c B n then 1 else 0, fun w => ?_⟩
  filter_upwards [LowerClock.cut_wave x B N n w] with k hk
  rw [hk]
  split_ifs <;> simp

theorem fastTwoScalars_spectator (x : Realized c) (B : ℝ) (N r n : ℕ) (b : Spins n) (v : x.H.E) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := r) x (LowerClock.cut x B N (fastTwoScalars x v)) k b
      =ᵐ[volume] fun q s => if spinTensorCount (Fin.append s b) + 2 = r + n then
        spectator x (LowerClock.cut x B N v) k b q s else 0 := by
  rw [← fastTwoScalars_cut]
  have hWave := ae_wave_append_dilate c (fastTwoScalars_wave x (r + n) (LowerClock.cut x B N v))
  filter_upwards [hWave] with k hk
  filter_upwards [hk] with q hq
  funext s
  have hs := congrFun hq (Fin.append s b)
  simp only [spectator, invariant, hs, spinTensorCount_append]
  split_ifs <;> simp

end QG.Scalar.Scattering
