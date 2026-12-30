import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageStep
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageScale

/-! Iteration on nested radial intervals with a finite time derivative budget. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ScalarModel.Null

variable {l A B b d : ℝ}

theorem stationWaveAverageIterate (hl : 0 < l) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hb : 0 < b) (hd : b < d) (i : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ {m : ModeIndex}, 0 < angular m →
    ∀ {K : Set ℝ}, K ⊆ Ioo 0 l →
    ∀ {n : ℕ} {Y : ℝ × ℝ → ℂ} {u v : ℝ × ℝ → ℝ},
      StationWaveAverageSystem l d A B K n m Y u v →
    ∀ {k : ℤ} {R M : ℝ}, 1 ≤ R → |(k:ℝ)| ≤ R → 0 ≤ M →
    ∀ {j : ℕ}, j+2*i ≤ n →
      (∀ φ : ℝ → ℝ, StationWaveTimeTest l K A 1 j φ →
        ∀ r ∈ Ioo (0:ℝ) d, ‖stationWaveAverage l k Y φ r‖ ≤ M) →
      ∀ ψ : ℝ → ℝ, StationWaveTimeTest l K A 1 (j+2*i) ψ →
        ∀ r ∈ Ioo (0:ℝ) b,
          (angular m)^i * ‖stationWaveAverage l k Y ψ r‖ ≤ D*(R^(2*i)*M) := by
  induction i generalizing b with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro m _ K _ n Y u v _ k R M _ _ _ j _ low ψ hψ r hr
    simpa only [Nat.mul_zero,pow_zero,one_mul] using
      low ψ hψ r (Ioo_subset_Ioo_right hd.le hr)
  | succ i ih =>
    obtain ⟨e,hbe,hed⟩ := exists_between hd
    obtain ⟨C,hC,prior⟩ := ih (hb.trans hbe) hed
    obtain ⟨D,hD,step⟩ := stationWaveAverageStep hl hA hB hb hbe
    refine ⟨D*C,mul_nonneg hD hC,?_⟩
    intro m hm K hK n Y u v wave k R M hR hk hM j hj low ψ hψ r hr
    have hR₀ := zero_lt_one.trans_le hR
    let L := (C*(R^(2*i)*M))/(angular m)^i
    have hL : 0 ≤ L := by unfold L; positivity
    have prev := prior hm hK wave hR hk hM (j := j) (by omega) low
    have hPrev (φ) (hφ : StationWaveTimeTest l K A 1 (j+2*i) φ) (x) (hx : x ∈ Ioo 0 e) :
        ‖stationWaveAverage l k Y φ x‖ ≤ L := by
      apply (le_div_iff₀ (pow_pos hm i)).mpr
      rw [mul_comm]
      exact prev φ hφ x hx
    rw [show j+2*(i+1) = j+2*i+2 by omega] at hj hψ
    have h := step hm hed.le hK wave hR hk hL hj hPrev ψ hψ r hr
    calc
      _ = (angular m)^i * (angular m * ‖stationWaveAverage l k Y ψ r‖) := by
        rw [pow_succ,mul_assoc]
      _ ≤ (angular m)^i * (D*(R^2*L)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = D*C*(R^(2*(i+1))*M) := by
        rw [Nat.mul_succ,pow_add]
        unfold L
        field_simp

/-- At the physical cutoff, eight iterations recover power fifteen
in the sum of the temporal scale and the angular degree. -/
theorem stationWaveAverageGain (hl : 0 < l) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hb : 0 < b) (hd : b < d) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hK : tsupport ψ ⊆ Ioo 0 l) (n : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ {m : ModeIndex}, 0 < angular m →
    ∀ {Y : ℝ × ℝ → ℂ} {u v : ℝ × ℝ → ℝ},
      StationWaveAverageSystem l d A B (tsupport ψ) (n+16) m Y u v →
    ∀ {k : ℤ} {R M : ℝ}, 1 ≤ R → |(k:ℝ)| ≤ R → 0 ≤ M →
      (∀ φ : ℝ → ℝ, StationWaveTimeTest l (tsupport ψ) 1 1 n φ →
        ∀ r ∈ Ioo (0:ℝ) d, ‖stationWaveAverage l k Y φ r‖ ≤ M/R^15) →
      ∀ r ∈ Ioo (0:ℝ) b,
        ‖stationWaveAverage l k Y ψ r‖ ≤ D*M / (R+(m.degree:ℝ))^15 := by
  obtain ⟨T,hT,hTest⟩ := stationWaveTimeTest_exists (l := l) le_rfl hψ n
  obtain ⟨L,hL,hLong⟩ := stationWaveTimeTest_exists (l := l) hA hψ (n+16)
  obtain ⟨C,hC,gain⟩ := stationWaveAverageIterate hl hA hB hb hd 8
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨D,hD,price⟩ := stationWaveAverageScale hT.le (show 0 ≤ C*L*A^n by positivity)
  refine ⟨D,hD,?_⟩
  intro m hm Y u v wave k R M hR hk hM low r hr
  have hR₀ := zero_lt_one.trans_le hR
  refine price hR hM (norm_nonneg _) m
    (hTest.price hT (fun φ hφ => low φ hφ r (Ioo_subset_Ioo_right hd.le hr))) ?_
  have hBound (φ) (hφ : StationWaveTimeTest l (tsupport ψ) A 1 n φ)
      (x) (hx : x ∈ Ioo (0:ℝ) d) :
      ‖stationWaveAverage l k Y φ x‖ ≤ A^n*(M/R^15) := by
    have scaled : StationWaveTimeTest l (tsupport ψ) 1 (A^n) n φ := by
      refine ⟨hφ.smooth,hφ.support,?_⟩
      intro t ht i hi
      rw [one_pow,mul_one]
      exact (hφ.bound t ht i hi).trans (by rw [one_mul]; exact pow_le_pow_right₀ hA hi)
    exact scaled.price (by positivity) (fun g hg => low g hg x hx)
  have high := gain hm hK wave hR hk (show 0 ≤ A^n*(M/R^15) by positivity)
    (j := n) le_rfl hBound _ (hLong.normalize hL) r hr
  rw [stationWaveAverage_const_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le] at high
  calc
    _ = L*((angular m)^8*(L⁻¹*‖stationWaveAverage l k Y ψ r‖)) := by field_simp
    _ ≤ L*(C*(R^16*(A^n*(M/R^15)))) := mul_le_mul_of_nonneg_left high hL.le
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
