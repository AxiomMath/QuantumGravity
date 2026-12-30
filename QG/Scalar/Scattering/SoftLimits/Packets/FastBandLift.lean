import QG.Scalar.Scattering.LowerClock.LowerClockBandCore
import QG.Scalar.Scattering.Clustering.NoSpectators
import QG.Scalar.Scattering.Shifts.HardShiftDomain

/-! The lower angular band on waves supported in a single occupation each. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_band_lift_zero_right from QG.Scalar.Scattering.LowerClock.LowerClockBandCore
open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators
open private hardShift_invariant_congr hardShift_ae_invariant_cartesian_volume
  from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private ae_invariant_congr from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

variable {c : Constants} {x : Realized c}

private theorem fastBand_physical_representatives (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {m : ℕ} {U : x.H.E} {u : Sector (2 + m)}
    (hu : Ordered (cartesian c u)) (hU : x.F.wave (2 + m) U =ᵐ[volume] cartesian c u) :
    (invariant c (x.F.wave (2 + m) U) =ᵐ[volume] u) ∧
      transform ϑ w (invariant c (x.F.wave (2 + m) U)) =ᵐ[volume] transform ϑ w u := by
  have hPhysical := (hardShift_invariant_congr c hU).trans (hardShift_ae_invariant_cartesian_volume c u)
  have hRadial := occupationRadialTransform_congr c ϑ hw
    (ordered_cartesian_invariant_fock_wave c x.F m U) hu
    ((ae_invariant_congr c m hU).trans (ae_invariant_cartesian c m u))
  exact ⟨hPhysical, (hardShift_ae_invariant_cartesian_volume c _).symm.trans
    ((hardShift_invariant_congr c hRadial).trans (hardShift_ae_invariant_cartesian_volume c _))⟩

private theorem fastBand_lift_zero (p : Packets x) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {m l : ℕ} (K : KernelRS (2 + m) (2 + l)) (U V : x.H.E)
    {u : Sector (2 + m)} {v : Sector (2 + l)}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hU : x.F.wave (2 + m) U =ᵐ[volume] cartesian c u)
    (hV : x.F.wave (2 + l) V =ᵐ[volume] cartesian c v) :
    RadialForms.lifted x (RadialForms.active p ϑ w K) 0 U V = RadialForms.active p ϑ w K u v := by
  classical
  have hCoeff : RadialForms.coefficient (2 + m) (2 + l) 0 = 1 := by
    simp only [RadialForms.coefficient, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact div_self (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [RadialForms.lifted, hCoeff, Complex.ofReal_one, one_mul]
  rw [Fintype.sum_eq_single (Fin.elim0 : Spins 0) (fun _ hi => (hi (Subsingleton.elim _ _)).elim),
    Measure.volume_pi_eq_dirac (Fin.elim0 : Shell 0), integral_dirac]
  simp only [spectator, append_empty, Nat.add_zero]
  obtain ⟨hU₀, hU₁⟩ := fastBand_physical_representatives ϑ hw hu hU
  obtain ⟨hV₀, hV₁⟩ := fastBand_physical_representatives ϑ hw hv hV
  have hLaw := p.coarea (2 + m) (2 + l) (by omega) (by omega)
  obtain ⟨hL, hR⟩ := ae_shell_projections hLaw (local_marginals hLaw)
  have hEntry {u₁ u₂ : Sector (2 + m)} {v₁ v₂ : Sector (2 + l)}
      (h₁ : u₁ =ᵐ[volume] u₂) (h₂ : v₁ =ᵐ[volume] v₂) :
      RadialForms.entry p K u₁ v₁ = RadialForms.entry p K u₂ v₂ := by
    apply integral_congr_ae
    filter_upwards [hL.ae h₁, hR.ae h₂] with q h₁q h₂q
    simp only [contraction, h₁q, h₂q]
  unfold RadialForms.active
  rw [hEntry hU₀ hV₁, hEntry hU₁ hV₀]

set_option maxHeartbeats 800000 in
/-- For columns supported in counts two and `s`, the canonical finite band
is precisely the active pairing of their physical wave representatives. -/
theorem fastBand_wave_eq (p : Packets x) (A : CollisionData) (ϑ : Cutoff)
    (d : ActiveBands.Data) (j : ℕ) {s N : ℕ} (hs : 2 ≤ s) (hN : s ≤ N)
    (U V : x.H.E) {u : Sector 2} {v : Sector s}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hU : x.F.wave 2 U =ᵐ[volume] cartesian c u)
    (hV : x.F.wave s V =ᵐ[volume] cartesian c v)
    (hU0 : ∀ m, 2 ≠ m → x.F.wave m U =ᵐ[volume] 0)
    (hV0 : ∀ m, s ≠ m → x.F.wave m V =ᵐ[volume] 0)
    (hUV : LowerClock.bandDomain p A ϑ d j N U V)
    (hVU : LowerClock.bandDomain p A ϑ d j N V U) :
    LowerClock.band p A ϑ d j N U V =
      RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j 2 s) u v := by
  let f (a b n : ℕ) := RadialForms.lifted x
    (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j (a - n) (b - n)))
    n U V
  have hZero (a b n : ℕ) (ha : a ∈ Finset.Icc 2 N) (hb : b ∈ Finset.Icc 2 N)
      (hn : n ∈ Finset.range (min a b - 1)) (h : a ≠ 2 ∨ b ≠ s) : f a b n = 0 := by
    have hn' := Finset.mem_range.mp hn
    have hAn : 2 ≤ a - n := by omega
    have hBn : 2 ≤ b - n := by omega
    rcases h with h | h
    · have hWave : x.F.wave ((a - n) + n) U =ᵐ[volume] 0 := by
        rw [Nat.sub_add_cancel (show n ≤ a by omega)]
        exact hU0 a h.symm
      exact lowerClock_lifted_zero_left p hAn hBn ϑ
        (w := some (ActiveBands.width d j)) (ActiveBands.width_bounds d j)
        (ActiveBands.block d A c j (a - n) (b - n)) n U V hWave (hUV a ha b hb n hn)
    · have hWave : x.F.wave ((b - n) + n) V =ᵐ[volume] 0 := by
        rw [Nat.sub_add_cancel (show n ≤ b by omega)]
        exact hV0 b h.symm
      exact lowerClock_band_lift_zero_right p A ϑ d j hAn hBn n U V hWave
        (hVU b hb a ha n (by rwa [min_comm]))
  have hTwo : 2 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨le_rfl, hs.trans hN⟩
  have hS : s ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hs, hN⟩
  calc
    LowerClock.band p A ϑ d j N U V =
        ∑ b ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min 2 b - 1), f 2 b n := by
      change (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N,
        ∑ n ∈ Finset.range (min a b - 1), f a b n) = _
      rw [Finset.sum_eq_single_of_mem 2 hTwo]
      exact fun a ha h => Finset.sum_eq_zero fun b hb =>
        Finset.sum_eq_zero fun n hn => hZero a b n ha hb hn (.inl h)
    _ = f 2 s 0 := by
      rw [Finset.sum_eq_single_of_mem s hS, min_eq_left hs]
      · exact Finset.sum_range_one _
      · exact fun b hb h => Finset.sum_eq_zero fun n hn => hZero 2 b n hTwo hb hn (.inr h)
    _ = _ := by
      simp only [f, Nat.sub_zero]
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hs
      exact fastBand_lift_zero p ϑ (w := some (ActiveBands.width d j))
        (ActiveBands.width_bounds d j) (m := 0) (l := l)
        (ActiveBands.block d A c j 2 (2 + l)) U V hu hv hU hV

end QG.Scalar.Scattering
