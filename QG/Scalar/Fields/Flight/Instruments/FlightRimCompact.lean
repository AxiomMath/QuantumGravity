import QG.Scalar.Fields.Flight.Instruments.FlightCompactOperators
import QG.Scalar.Measurements.Stations.Writing.StationRimField

/-! Strong precompactness of the rim commands at bounded level counts. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Measurements.Stations (stationRimField stationRimField_bound stationRimField_limit)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The saturated fields with positive level counts bounded by `m`. -/
def flightRimOperators {c : Constants} {x : Realized c} (w : Field x)
    (D : Canonical.PilotSettings.Design) (m : ℕ) (K : Set Amp) : Set (Op x.H) :=
  {A | ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ ∃ f ∈ K, A = stationRimField D w (Real.sqrt k) f}

/-- Strong precompactness follows by extracting the level count and the
ordinary amplitude jointly. -/
theorem flight_rim_compact {c : Constants} {x : Realized c} (w : Field x)
    (D : Canonical.PilotSettings.Design) (m : ℕ) {K : Set Amp}
    (hK : IsCompact (ampLp '' K)) (hv : ∀ f ∈ K, Amplitude f) :
    FlightCompactOperators (flightRimOperators w D m K) := by
  obtain ⟨B, hB⟩ := D.saturationCompact.exists_bound_of_continuous
    (D.saturationSmooth 0).continuous
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hSaturation (s : ℝ) : |D.saturation s| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB s
  have hsqrt {k : ℕ} (hk : 0 < k) : 1 ≤ Real.sqrt k :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  refine ⟨⟨Real.sqrt m * B, mul_nonneg (Real.sqrt_nonneg _) hB₀, ?_⟩, ?_⟩
  · rintro A ⟨k, hk, hm, f, _, rfl⟩
    exact (stationRimField_bound D w (hsqrt hk) hSaturation f).2.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)) hB₀)
  · intro F hF
    have hRep (n : ℕ) :
        ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ ∃ f ∈ K, F n = stationRimField D w (Real.sqrt k) f :=
      hF n
    choose k hk hm f hf hEq using hRep
    let q (n : ℕ) := (k n, ampLp (f n))
    have hLevels : IsCompact (Icc (1 : ℕ) m) := (Set.finite_Icc _ _).isCompact
    obtain ⟨⟨k₀, y⟩, hy, σ, hσ, hLimit⟩ := (hLevels.prod hK).tendsto_subseq
      (x := q) (fun n => ⟨⟨hk n, hm n⟩, mem_image_of_mem _ (hf n)⟩)
    obtain ⟨g, hg, rfl⟩ := hy.2
    have hN : Tendsto (fun n => k (σ n)) atTop (𝓝 k₀) :=
      continuous_fst.continuousAt.tendsto.comp hLimit
    have hConst : ∀ᶠ n in atTop, k (σ n) = k₀ := by
      rw [nhds_discrete ℕ, tendsto_pure] at hN
      exact hN
    have hLp : Tendsto (fun n => ampLp (f (σ n))) atTop (𝓝 (ampLp g)) :=
      continuous_snd.continuousAt.tendsto.comp hLimit
    have hNorm := (ampLp_tendsto (fun n => hv _ (hf (σ n))) (hv g hg)).mp hLp
    refine ⟨stationRimField D w (Real.sqrt k₀) g, σ, hσ, fun v => ?_⟩
    refine (stationRimField_limit D w (hsqrt hy.1.1) (hv g hg)
      (fun n => hv _ (hf (σ n))) hNorm v).congr' ?_
    filter_upwards [hConst] with n hn
    rw [hEq (σ n), hn]

end QG.Scalar.Fields
