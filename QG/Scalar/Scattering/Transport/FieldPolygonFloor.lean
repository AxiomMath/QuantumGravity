import QG.Canonical.BlackHoles.PolygonView
import QG.Canonical.BlackHoles.BodyPlacement
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! Uniform free-energy floors for occupied polygons and admitted clock sectors. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical QG.Canonical.PolygonView

namespace QG.Scalar.Scattering

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false

variable {c : Constants}

private theorem fieldClock_tt_frequency {R : ℝ} {n : ℕ} {k : Shell n} {σ : Spins n} {i : Fin n}
    (hi : i ∈ clockParticles c R k σ) (hs : σ i ≠ sc) :
    R ^ (4 / 5 : ℝ) < frequency c (k i) := by
  simpa [clockParticles, clockGroup, hs] using hi

private theorem fieldClock_floor_of_leg (x : Realized c) (L : ℝ) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ u : x.H.E,
      BodyPlacement.Supported x u
        (fun n k _ => ∃ i : Fin n, (r j) ^ (4 / 5 : ℝ) < frequency c (k i)) →
      x.F.energy.P (Iic L) u = 0 := by
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hDyad : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hScale : Tendsto (fun j => c.hbar / c.length * (r j) ^ (4 / 5 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp hDyad).const_mul_atTop
      (div_pos c.quantum hLength)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hScale.eventually_ge_atTop L)
  refine ⟨J, fun j hj u hu => ?_⟩
  apply wave_extensionality x.F
  intro n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hZero : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, S] using S.wave_smul n 0 (0 : x.H.E)
  filter_upwards [energy_wave x (measurableSet_Iic (a := L)) n u, hu n, hZero] with k hk hs hz
  rw [hk, hz]
  by_cases hLow : (freeTotal c.hbar k).1 ∈ Iic L
  · rw [ite_eq_left hLow]
    funext σ
    change x.F.wave n u k σ = 0
    by_contra hσ
    obtain ⟨i, hi⟩ := hs σ hσ
    have hEnergy : L < (freeTotal c.hbar k).1 := calc
      L ≤ c.hbar / c.length * (r j) ^ (4 / 5 : ℝ) := hJ j hj
      _ < c.hbar * ‖k i‖ := by
        have h := mul_lt_mul_of_pos_left hi (div_pos c.quantum hLength)
        rwa [frequency, ← mul_assoc, div_mul_cancel₀ c.hbar hLength.ne'] at h
      _ ≤ (freeTotal c.hbar k).1 := by
        rw [Boson.freeTotal_time]
        exact Finset.single_le_sum (fun l _ => mul_nonneg c.quantum.le (norm_nonneg (k l)))
          (Finset.mem_univ i)
    exact (not_lt_of_ge hLow) hEnergy
  · exact ite_eq_right hLow

/-- Above a dyad threshold depending on the constants and the free-energy
ceiling, the spectral cut kills every vector supported on good clocks. -/
theorem fieldGoodClock_floor (x : Realized c) (L : ℝ) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ u : x.H.E,
      BodyPlacement.Supported x u (fun _ k σ => goodClock c (r j) k σ) →
      x.F.energy.P (Iic L) u = 0 := by
  classical
  obtain ⟨J, hJ⟩ := fieldClock_floor_of_leg x L
  refine ⟨J, fun j hj u hu => hJ j hj u ?_⟩
  intro n
  filter_upwards [hu n] with k hk σ hσ
  have hCard : 0 < ((clockParticles c (r j) k σ).filter fun i => σ i ≠ sc).card := by
    rw [(hk σ hσ).1]
    decide
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hCard
  obtain ⟨hiClock, hiSpin⟩ := Finset.mem_filter.mp hi
  exact ⟨i, fieldClock_tt_frequency hiClock hiSpin⟩

/-- The free-energy cut vanishes on occupied polygons at every sufficiently
large setting, uniformly over the row chart and residual occupations. -/
theorem fieldPolygon_floor (x : Realized c) (L : ℝ) :
    ∃ J : ℕ, ∀ (s : QG.ScalarModel.BH.IdleLaw.Setting) (_ : J ≤ s.1) (μ : Measure Mat3) (shape : Shape41 → Order)
      (A : Chart s μ shape) (u : x.H.E),
      BodyPlacement.Supported x u (fun _ q σ => Occupied A c q σ) →
      x.F.energy.P (Iic L) u = 0 := by
  obtain ⟨J, hJ⟩ := fieldClock_floor_of_leg x L
  refine ⟨J, fun s hs _ _ A u hu => hJ s.1 hs u ?_⟩
  intro n
  filter_upwards [hu n] with k hk σ hσ
  obtain ⟨ttIndex, _, _, _, hTT, _, hClock⟩ := hk σ hσ
  have hMem : ttIndex 0 ∈ clockParticles c (r s.1) k σ := by
    change ttIndex 0 ∈ {l | l ∈ clockParticles c (r s.1) k σ}
    rw [hClock]
    exact Or.inl (mem_range_self _)
  exact ⟨ttIndex 0, fieldClock_tt_frequency hMem (hTT 0).1⟩

end QG.Scalar.Scattering
