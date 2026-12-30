import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitFit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightEntry

/-! A common subsequence for the restart data and signed wait dates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open QG.Scalar.Geometry (xNorm_eq_of_ae)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- At a fixed wait index, the exact and fitted restarts converge to the
same smooth datum in all weighted norms along a subsequence on which the
signed wait date also converges. -/
theorem orbit_step_limit {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {L : ℕ → ℝ} {d h : ℕ → History} {a : ℕ → Amp}
    (he : OrbitStability e) (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (i : ℕ)
    (ha : OrbitFit c L a (fun n => Canonical.restart e (h n) i)) :
    ∃ (φ : ℕ → ℕ) (u : Amp) (t : ℝ), StrictMono φ ∧ SmoothEnergy u ∧
      xNorm 6 u ≤ e.bound * e.small ∧
      (∀ m, Tendsto (fun n => xNorm m (Canonical.restart e (h (φ n)) i - u)) atTop (𝓝 0)) ∧
      (∀ m, Tendsto (fun n => xNorm m (a (φ n) - u)) atTop (𝓝 0)) ∧
      Tendsto (fun n => waitTime (h (φ n)) i) atTop (𝓝 t) := by
  choose k hk hRead using fun n => marked_restart e (regular_of_goodFamily e hU (hd n)) (hm n) i
  have hFit : OrbitFit c L a (fun n => Canonical.follow e (k n)) :=
    ⟨ha.fitted, fun m => (ha.close m).congr fun n =>
      xNorm_eq_of_ae m (EventuallyEq.rfl.sub (hRead n).symm)⟩
  obtain ⟨φ, u, hφ, hu, hSize, hExact, hFitted⟩ := hFit.limit he hU hd hk
  obtain ⟨B, hB⟩ := orbit_wait_bounded e hU i
  have hDate (n : ℕ) : waitTime (h (φ n)) i ∈ Icc (-B) B :=
    abs_le.mp (hB _ (hd (φ n)) _ (hm (φ n)))
  obtain ⟨t, _, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq hDate
  refine ⟨φ ∘ ψ, u, t, hφ.comp hψ, hu, hSize, ?_,
    fun m => (hFitted m).comp hψ.tendsto_atTop, ht⟩
  intro m
  refine ((hExact m).comp hψ.tendsto_atTop).congr fun n => ?_
  exact xNorm_eq_of_ae m ((hRead (φ (ψ n))).sub EventuallyEq.rfl)

end QG.Scalar.Dynamics.Einstein
