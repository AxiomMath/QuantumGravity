import QG.Boson.Removal.Extension
import QG.Boson.SmoothFamily

/-! The two power scales used for the displacement and field estimates.
An inverse power is a multiplier in every symmetric occupation. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Boson
open ScalarModel Removal
open QG.Spectral (graphExists)

variable {H : Hilbert} {h s : ℝ}

/-- A positive spectral scale on the fixed sectors, with all real graph
cores and the specified sectorwise inverses. -/
structure PowerScale (S : Sectors H) (h : ℝ) (A : Spectrum H) : Prop where
  nonnegative : A.nonnegative
  core : ∀ {p : ℝ}, 0 ≤ p → S.AnnularCore h (A.power p)
  inverse : ∃ s, 0 ≤ s ∧ InverseWaves S (leg h s) (graphInverse A)

namespace Sectors
variable (S : Sectors H)

private theorem leg_sum_nonneg (hh : 0 < h) (hs : 0 ≤ s) {n : ℕ} (k : Shell n) :
    0 ≤ ∑ i, leg h s (k i) := by
  exact Finset.sum_nonneg fun _ _ => by unfold leg; positivity

private theorem inverse_waves {A : Spectrum H} (ha : A.nonnegative)
    (hh : 0 < h) (hs : 0 ≤ s)
    (hg : ∀ (m : ℕ) (v w : H.E), Graph (A.power m) v w → ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = (((1 + ∑ i, leg h s (k i)) ^ (m : ℝ) : ℝ) : ℂ) • S.wave n v k) :
    InverseWaves S (leg h s) (graphInverse A) := by
  intro m n v
  have hgraph : Graph (A.power m) (graphInverse A m v) v := (graphInverse_iff ha m _ _).mpr rfl
  filter_upwards [hg m _ _ hgraph n] with k hk
  have hpos := add_pos_of_pos_of_nonneg one_pos (leg_sum_nonneg hh hs k)
  rw [Real.rpow_natCast] at hk
  rw [hk, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hpos.ne'))]

theorem joint_nonnegative (hh : 0 < h) (hs : 0 ≤ s) : (S.jointEnergy h s).nonnegative := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_eq_zero (S.fock h)
  intro n
  filter_upwards [(shellEnergy h s).spectral_event S _ measurableSet_Iio n v] with k hk
  have hn : (shellEnergy h s).value n k ∉ Set.Iio 0 := not_lt.mpr (leg_sum_nonneg hh hs k)
  exact hk.trans (ite_eq_right hn)

theorem jointScale (hh : 0 < h) (hs : 0 ≤ s) : PowerScale S h (S.jointEnergy h s) := by
  have ha := S.joint_nonnegative hh hs
  refine ⟨ha, fun hp => S.joint_power_core hh hs hp, s, hs, S.inverse_waves ha hh hs ?_⟩
  intro m v w
  exact ((shellEnergy h s).spectral_graph S (f := fun x => (((1+x)^(m:ℝ) : ℝ) : ℂ))
    (by fun_prop) v w).mp

theorem energyScale (hh : 0 < h) : PowerScale S h (S.fock h).energy := by
  have ha := (freeOrbit (S.fock h) hh).positive
  refine ⟨ha, fun hp => S.energy_power_core hh hp, 0, le_rfl,
    S.inverse_waves ha hh le_rfl ?_⟩
  intro m v w hg
  have he := (S.energy_graph (hbar := h) (f := fun x => (((1+x)^(m:ℝ) : ℝ) : ℂ))
    (by fun_prop) v w).mp hg
  simpa only [leg, add_zero, freeTotal_time] using he

theorem vacuum_annular (h : ℝ) : S.vac ∈ S.annularSpan h := by
  have hz : BoundedLabel h 0 :=
    ⟨commutingShift_zero_label, 0, fun _ _ => by rw [amplitude_zero_label]; rfl⟩
  exact Submodule.subset_span ⟨0, hz, congrArg S.expVec (amplitude_zero_label h)⟩

end Sectors

variable {S : Sectors H} {A : Spectrum H} {ι : Type} [TopologicalSpace ι]

theorem PowerScale.vacuum (ha : PowerScale S h A) : SmoothFamily A (fun _ : ι => S.vac) := by
  intro m
  obtain ⟨y,hy⟩ := graphExists.mp ((ha.core (Nat.cast_nonneg m)).1 (S.vacuum_annular h))
  exact ⟨fun _ => y, continuous_const, fun _ => hy⟩

end QG.Boson
