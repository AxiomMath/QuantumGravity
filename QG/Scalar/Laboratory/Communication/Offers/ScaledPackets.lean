import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.Laboratory.Dials.DialVacuumExcitation

/-! The literal sector packets and one-leg creation formula commute with
Fock dilation. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledPackets

open ScalarModel ScalarModel.Lab Boson
open QG.Scalar.Binding.PressureFillingDilation (dilation_wave)
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private dropSlot_quasiMeasurePreserving from QG.Scalar.Laboratory.Dials.DialVacuumExcitation

variable {c : Constants} {x : Realized c} {L : ℝ}

/-- On each original sector every leg carries the same dilation
half-density. -/
theorem wave_scaling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : 0 < L) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k : Shell n ∂volume, ∀ i : Spins n,
      x.F.wave n (S.scaling L v) k i =
        ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ n * x.F.wave n v (L • k) i := by
  have h := dilation_wave x (inv_pos.mpr hL) n v
  rw [momentumDilation_eq_scaling_inv x (inv_pos.mpr hL) v] at h
  simpa only [inv_inv, smul_eq_mul, hF,
    show (S.fock c.hbar).scaling L = S.scaling L from rfl] using h

private def scaleSector {n : ℕ} (L : ℝ) (f : Sector n) : Sector n :=
  fun k i => ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ n * f (L • k) i

private theorem scaled_support {n : ℕ} (f : Sector n) :
    tsupport (scaleSector L f) ⊆ (fun k : Shell n => L • k) ⁻¹' tsupport f := by
  have hc : Continuous (fun k : Shell n => L • k) := by fun_prop
  apply closure_minimal _ ((isClosed_tsupport f).preimage hc)
  intro k hk
  by_contra hn
  have h := image_eq_zero_of_notMem_tsupport (show L • k ∉ tsupport f from hn)
  apply hk
  funext i
  simp [scaleSector, h]

private theorem scaled_support_compact {n : ℕ} (hL : 0 < L) {f : Sector n}
    (hf : HasCompactSupport f) : HasCompactSupport (scaleSector L f) := by
  have hc : Continuous (fun k : Shell n => L⁻¹ • k) := by fun_prop
  have he : (fun k : Shell n => L • k) ⁻¹' tsupport f =
      (fun k : Shell n => L⁻¹ • k) '' tsupport f := by
    ext k
    constructor
    · intro hk
      exact ⟨L • k, hk, inv_smul_smul₀ hL.ne' k⟩
    · rintro ⟨p, hp, rfl⟩
      change L • (L⁻¹ • p) ∈ tsupport f
      rwa [smul_inv_smul₀ hL.ne']
  exact (hf.image hc).of_isClosed_subset (isClosed_tsupport _) (he ▸ scaled_support (L := L) f)

/-- Dilation keeps the number bound and all the smooth, compact,
nonzero-momentum sector supports of a finite packet. -/
theorem finitePacket_scaling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : 0 < L) {v : x.H.E} (hv : finitePacket x v) :
    finitePacket x (S.scaling L v) := by
  obtain ⟨N, hN, hWave⟩ := hv
  refine ⟨N, ?_, fun n => ?_⟩
  · have he := QG.Scalar.Integration.fock_number_scaling x.F hL
      (measurableSet_Iic (a := (N : ℝ))) v
    rw [hN] at he
    simpa only [hF, show (S.fock c.hbar).scaling L = S.scaling L from rfl] using he
  · obtain ⟨f, hf, hSmooth, hCompact, hNonzero⟩ := hWave n
    refine ⟨scaleSector L f, ?_, fun i k => ?_, scaled_support_compact hL hCompact, ?_⟩
    · filter_upwards [wave_scaling S hF hL n v,
        (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) hL.ne').ae hf]
        with p hp hp'
      change x.F.wave n v (L • p) = f (L • p) at hp'
      funext i
      rw [hp i, hp']
      rfl
    · have hSmooth' : ContDiff ℝ k (fun p : Shell n => L • p) := by fun_prop
      exact contDiff_const.mul ((hSmooth i k).comp hSmooth')
    · intro p hp i
      have he := hNonzero (L • p) (scaled_support f hp) i
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hL.le] at he
      exact (mul_pos_iff_of_pos_left hL).mp he

/-- The scaled one-quantum insertion is the original creation formula
with both the packet and the inserted amplitude dilated. -/
theorem excite_scaling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : 0 < L) {f : Amp} {v u : x.H.E} (h : excite x f v u) :
    excite x (dilate L f) (S.scaling L v) (S.scaling L u) := by
  let a : ℂ := (L ^ (3 / 2 : ℝ) : ℝ)
  refine ⟨?_, fun n => ?_⟩
  · filter_upwards [wave_scaling S hF hL 0 u,
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 0)) hL.ne').ae h.1]
      with k hk hk'
    change x.F.wave 0 u (L • k) = 0 at hk'
    funext i
    simp only [hk i, hk', Pi.zero_apply, mul_zero]
  · have hDrop : ∀ᵐ k : Shell (n+1) ∂volume, ∀ i : Fin (n+1), ∀ σ : Spins n,
        x.F.wave n (S.scaling L v) (k ∘ i.succAbove) σ =
          a ^ n * x.F.wave n v (L • (k ∘ i.succAbove)) σ := by
      apply ae_all_iff.mpr
      intro i
      exact (dropSlot_quasiMeasurePreserving n i).ae (wave_scaling S hF hL n v)
    filter_upwards [wave_scaling S hF hL (n+1) u, hDrop,
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (n+1))) hL.ne').ae (h.2 n)]
      with k hk hDrop hSource σ
    change ∀ σ, x.F.wave (n+1) u (L • k) σ = _ at hSource
    rw [hk σ, hSource σ]
    simp only [dilate, hDrop, Pi.smul_apply]
    change a ^ (n+1) * ((Real.sqrt (n+1 : ℝ) : ℂ)⁻¹ * _) = _
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change a ^ (n+1) * (f (L • k i) (σ i) * x.F.wave n v (L • (k ∘ i.succAbove)) (σ ∘ i.succAbove)) =
      (a * f (L • k i) (σ i)) * (a ^ n * x.F.wave n v (L • (k ∘ i.succAbove)) (σ ∘ i.succAbove))
    rw [pow_succ]
    ring

end QG.Scalar.Measurements.Laboratory.ScaledPackets
