import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRadialJet
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations

/-! The radial gain for time jets on the support of a station cutoff. -/

set_option autoImplicit false

theorem flight_frame_ward_radial_support {P n : ℕ} {T h : ℝ} {ψ : QuotientPoint → ℝ}
    (cut : StationWaveWindow 0 T h ψ) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    {F Y Z : QuotientPoint → ℝ}
    (hF : ∀ p ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h, ContDiffAt ℝ ∞ F p)
    (hjet : ∀ k ≤ n, ∀ p ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h,
      R * |flightFrameWardMixedJet (P+1) k F p| ≤ M)
    (hY : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 Y (t,0) ∧ Y (t,0) = 0)
    (he : ∀ p ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h,
      0 < p.2 → F p = p.2^P * Z p ∧ Y p = Z p) :
    ∀ q ∈ tsupport ψ, 0 < q.2 →
      ContDiffAt ℝ ∞ (fun t => Z (t,q.2)) q.1 ∧
        ∀ k ≤ n, |iteratedDeriv k (fun t => Z (t,q.2)) q.1| ≤ M*q.2/R := by
  intro q hq hr
  obtain ⟨ht₀, htT, hCut⟩ := cut.support q hq
  have ht : q.1 ∈ Icc 0 T := ⟨ht₀.le, htT.le⟩
  have hrh : q.2 ≤ h := ((le_add_of_nonneg_left ht₀.le).trans_lt hCut).le
  have hRadius : Icc 0 q.2 ⊆ Icc 0 h := Icc_subset_Icc le_rfl hrh
  have hMatch : ∀ᶠ u in 𝓝 q.1, ContDiffAt ℝ 1 Y (u,0) ∧ Y (u,0) = 0 ∧
      (∀ r ∈ Ioc (0:ℝ) q.2, F (u,r) = r^P * Y (u,r)) ∧ Y (u,q.2) = Z (u,q.2) := by
    filter_upwards [Ioo_mem_nhds ht₀ htT] with u hu
    have huI : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
    obtain ⟨huY, huZero⟩ := hY u huI
    refine ⟨huY, huZero, ?_, (he (u,q.2) ⟨huI, hr.le, hrh⟩ hr).2⟩
    intro r hrI
    obtain ⟨hEq, hYZ⟩ := he (u,r) ⟨huI, hRadius ⟨hrI.1.le, hrI.2⟩⟩ hrI.1
    rw [hEq, hYZ]
  have hEst (k : ℕ) (hk : k ≤ n) :
      ContDiffAt ℝ ∞ (fun t => Z (t,q.2)) q.1 ∧
        |iteratedDeriv k (fun t => Z (t,q.2)) q.1| ≤ (M/R)*q.2 := by
    refine flight_frame_ward_radial_jet k hr (div_nonneg hM hR.le)
      (fun s hs => hF (q.1,s) ⟨ht, hRadius hs⟩) ?_ hMatch
    intro s hs
    exact (le_div_iff₀ hR).2 (by simpa only [mul_comm] using hjet k hk (q.1,s) ⟨ht, hRadius hs⟩)
  refine ⟨(hEst 0 (Nat.zero_le n)).1, fun k hk => ?_⟩
  simpa only [div_mul_eq_mul_div] using (hEst k hk).2

end QG.Scalar.Fields
