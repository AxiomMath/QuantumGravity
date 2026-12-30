import QG.Scalar.Scattering.DatedPackets.DatedRotationPair
import QG.Scalar.Scattering.DatedPackets.DatedFlightExpansion

/-! The triangular colour sum has the correct joint support for the
second placement test after inverse flight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Spectral

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

open Finset
open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree

theorem DatedDegree.free {n d : ℕ} {v : x.H.E} (h : DatedDegree S n d v)
    (hF : x.F = S.fock c.hbar) (t : ℝ) : DatedDegree S n d (x.F.free t v) := by
  intro m hm
  refine h m (fun hz => hm ?_)
  have he : orderedCount S m = x.F.number.P {(m : ℝ)} := by rw [hF]; rfl
  rw [he] at hz ⊢
  rw [delay_number_free_commute _ (measurableSet_singleton _), hz, map_zero]

/-- Both supports for the triangular sum, at all dates. -/
theorem DatedRotation.cut (h : DatedRotation x S Z Γ) (n d k : ℕ)
    (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, DatedDegree S n d v → boundedEnergy x (c.hbar * (1/L)) v →
      ∀ t, let y := x.F.free (-t) (datedColourSum c Γ k v)
           boundedEnergy x (c.hbar * L ^ (-1+ε)) y ∧ finiteCount x (n+d+k) y ∧
           ‖x.F.free (-t) (Z v) - y‖ ≤ ((k : ℝ)+2) * ((L ^ (-1+ε))^(k+1) * ‖v‖) := by
  filter_upwards [h.remainder n d k hε,
    (eventually_all_finset (range (k+1))).mpr (fun i _ =>
      (eventually_all_finset (range (k-i+1))).mpr (fun j _ => h.pair n d i j hε))]
    with L hr hterm v hv hvE t
  dsimp only
  refine ⟨lowerClock_free_boundedEnergy _ ?_,(field_count_iff S hF).mp ?_,?_⟩
  · rw [datedColourSum, boundedEnergy, map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_sum]
    exact sum_congr rfl fun j hj => (hterm i hi j hj v hv hvE).2.1
  · rw [datedColourSum, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hdeg := (hterm i hi j hj v hv hvE).1.free hF (-t)
    exact orderedLow_mono S
      (by have := mem_range.mp hi; have := mem_range.mp hj; omega) hdeg.low
  · rw [← map_sub, free_norm]
    exact hr v hv hvE

end QG.Scalar.Scattering
