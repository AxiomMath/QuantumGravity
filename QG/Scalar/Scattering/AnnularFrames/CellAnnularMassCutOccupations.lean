import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutFock
import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

/-! Exact occupation coordinates of the positive mass-cut Fock space. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass QG.Scalar.Binding

open private norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private symmetricSector_zero from QG.Scalar.Scattering.Radial.Injections

variable {c : Constants}

/-- All screened Bose occupation product spaces, with the original
occupation-dependent log-mass weights and the Hilbert sum norm. -/
abbrev VelocityRestOccupationSum (ϑ : Cutoff) :=
  lp (fun n : ℕ => ↥(VelocityRestSpin ϑ n)) 2

private theorem fockVelocityRest_eq_of_wave (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    {v w : x.H.E} (h : x.F.wave (2+n) v =ᵐ[volume] x.F.wave (2+n) w) :
    fockVelocityRest x ϑ n v = fockVelocityRest x ϑ n w := by
  have hz : x.F.wave (2+n) (v - w) =ᵐ[volume] 0 := by
    filter_upwards [fock_wave_sub x.F (2+n) v w, h] with k hk he
    simp [hk, he]
  have hn := fockVelocityRest_norm_sq x ϑ n (v - w)
  rw [map_sub, sectorInner_congr hz hz] at hn
  have hn' : ‖fockVelocityRest x ϑ n v - fockVelocityRest x ϑ n w‖ ^ 2 = 0 := by
    simpa only [sectorInner, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, integral_zero,
      Complex.zero_re] using hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn'))

private theorem fockRestNorm_summable (x : Realized c) (ϑ : Cutoff) (v : x.H.E) :
    Summable fun n => ‖fockVelocityRest x ϑ n v‖ ^ 2 := by
  have hs := (summable_nat_add_iff 2).mpr (fock_sector_diagonal_hasSum x.F v).summable
  refine hs.congr fun n => ?_
  rw [fockVelocityRest_norm_sq, Nat.add_comm 2 n]

private theorem massCutFock_norm_sq (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (v : massCutFock x massFloor) :
    (∑' n, ‖fockVelocityRest x ϑ n v.val‖ ^ 2) = ‖v‖ ^ 2 := by
  let f (m : ℕ) := (sectorInner (x.F.wave m v.val) (x.F.wave m v.val)).re
  have hs : HasSum f (‖v‖ ^ 2) := fock_sector_diagonal_hasSum x.F v.val
  have hlow (m : ℕ) (hm : m < 2) : f m = 0 := by
    have hv := v.property
    change massCut x massFloor v.val = v.val at hv
    have hz := massCut_wave_low x hFloor m hm v.val
    rw [hv] at hz
    dsimp [f]
    rw [sectorInner_congr hz hz]
    simp [sectorInner]
  have hprefix : ∑ m ∈ Finset.range 2, f m = 0 :=
    Finset.sum_eq_zero fun m hm => hlow m (Finset.mem_range.mp hm)
  simp_rw [fockVelocityRest_norm_sq]
  change (∑' n, f (2+n)) = ‖v‖ ^ 2
  simp_rw [Nat.add_comm 2]
  have h := hs.summable.sum_add_tsum_nat_add 2
  rwa [hprefix, zero_add, hs.tsum_eq] at h

/-- The normalized Fock norm is the squared sum of the norms of all
physical occupation product waves above the positive mass floor. -/
def massCutFockCoordinates (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) :
    massCutFock x massFloor →ₗᵢ[ℂ] VelocityRestOccupationSum ϑ where
  toFun v := ⟨fun n => fockVelocityRest x ϑ n v.val, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using fockRestNorm_summable x ϑ v.val)⟩
  map_add' v w := lp.ext (funext fun n => (fockVelocityRest x ϑ n).map_add v.val w.val)
  map_smul' a v := lp.ext (funext fun n => (fockVelocityRest x ϑ n).map_smul a v.val)
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_lp_sq]
    exact massCutFock_norm_sq x ϑ hFloor v

theorem massCutFockCoordinates_apply (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (v : massCutFock x massFloor) (n : ℕ) :
    massCutFockCoordinates x ϑ hFloor v n = fockVelocityRest x ϑ n v.val := rfl

private theorem exists_all_fockVelocityRest (x : Realized c) (ϑ : Cutoff)
    (f : VelocityRestOccupationSum ϑ) :
    ∃ v : x.H.E, ∀ n, fockVelocityRest x ϑ n v = f n := by
  classical
  let v (n : ℕ) := (exists_fockVelocityRest x ϑ n (f n)).choose
  have hv (n : ℕ) : fockVelocityRest x ϑ n (v n) = f n :=
    (exists_fockVelocityRest x ϑ n (f n)).choose_spec.1
  let g : (m : ℕ) → Sector m
    | 0 => 0
    | 1 => 0
    | n+2 => x.F.wave (n+2) (v n)
  have hg (n : ℕ) : g (2+n) = x.F.wave (2+n) (v n) := by
    rw [Nat.add_comm 2]
  have hvalid (m : ℕ) : SymmetricSector (g m) := by
    cases m with
    | zero => exact symmetricSector_zero 0
    | succ m =>
      cases m with
      | zero => exact symmetricSector_zero 1
      | succ n => exact x.F.valid (n+2) (v n)
  have hsum : Summable (fun m => (sectorInner (g m) (g m)).re) := by
    apply (summable_nat_add_iff 2).mp
    have hf : Summable (fun n => ‖f n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    apply hf.congr
    intro n
    rw [← hv n, fockVelocityRest_norm_sq, ← Nat.add_comm 2 n, hg]
  obtain ⟨u, hu⟩ := x.F.full g hvalid hsum
  refine ⟨u, fun n => ?_⟩
  apply Eq.trans (fockVelocityRest_eq_of_wave x ϑ n ?_) (hv n)
  rw [← hg n]
  exact hu (2+n)

/-- The exact range of the mass-cut coordinates is the set of square-summable
physical occupation waves that vanish below the original invariant-mass cut. -/
theorem massCutFockCoordinates_range (x : Realized c) (ϑ : Cutoff) {massFloor : ℝ}
    (hFloor : 0 < massFloor) (f : VelocityRestOccupationSum ϑ) :
    (∃ v : massCutFock x massFloor, massCutFockCoordinates x ϑ hFloor v = f) ↔
      ∀ n, ∀ᵐ z ∂occupationVelocityProduct ϑ n,
        ¬ massFloor ≤ massAt ϑ z.1 / c.mass → (f n).val z = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ n
    have hv := v.property
    change massCut x massFloor v.val = v.val at hv
    have hf := fockVelocityRest_massCut x ϑ massFloor n v.val
    rw [hv] at hf
    filter_upwards [hf] with z hz hcut
    exact hz.trans (ite_eq_right hcut)
  · intro hf
    obtain ⟨v, hv⟩ := exists_all_fockVelocityRest x ϑ f
    refine ⟨⟨massCut x massFloor v, massCut_idempotent x massFloor v⟩, ?_⟩
    apply lp.ext
    funext n
    change fockVelocityRest x ϑ n (massCut x massFloor v) = f n
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [fockVelocityRest_massCut x ϑ massFloor n v, hf n] with z hz hcut
    rw [hz, hv n]
    by_cases hm : massFloor ≤ massAt ϑ z.1 / c.mass
    · exact ite_eq_left hm
    · exact (ite_eq_right hm).trans (hcut hm).symm

end QG.Scalar.Scattering.AnnularFrame
