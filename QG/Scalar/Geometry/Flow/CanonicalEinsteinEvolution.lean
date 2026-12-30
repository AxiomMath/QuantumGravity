import QG.Scalar.Geometry.Flow.EinsteinBuffer
import QG.Scalar.Geometry.Flow.EinsteinHistory

/-! A common smaller slab for the canonical evolution, reconstruction and
the two-sided history derivative. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants} (F : EinsteinFlow c)

private theorem buffer_mono {d d' τ τ' : ℝ}
    (h : TangentBuffer.Flow c F.radius d τ F.gradient.grad F.base.lift F.flow)
    (hd : d' ≤ d) (ht : τ' ≤ τ) :
    TangentBuffer.Flow c F.radius d' τ' F.gradient.grad F.base.lift F.flow := by
  constructor
  intro n z O p δ hO hp hz he hδ
  obtain ⟨N⟩ := h.near n z O p δ hO hp hz he ⟨hδ.1,hδ.2.trans hd⟩
  exact ⟨⟨N.domain, N.openDomain, N.centre, N.contained, N.size, N.sizeBuffer,
    N.horizon, (div_le_div_of_nonneg_right ht hδ.1.le).trans_lt N.timeBuffer,
    N.equation, N.planes⟩⟩

private theorem wait_derivative_mono {d d' τ τ' K : ℝ}
    (h : WaitDerivative c F.flow d τ K) (hd : d' ≤ d) (ht : τ' ≤ τ) :
    WaitDerivative c F.flow d' τ' K :=
  fun {_} {_} {_} hδ hy he hs =>
    h ⟨hδ.1, hδ.2.trans hd⟩ hy he (hs.trans (div_le_div_of_nonneg_right ht hδ.1.le))

/-- Construction on one capped slab. The same selected energy, flow and
lift determine the two-sided tangent across every regular history. -/
theorem canonical_evolution_of_geometry {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hR : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d₀ →
      RegularSlices.Reconstructs c F.base.lift (F.flow y) (F.time / δ))
    (hE : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d₀ →
      ∀ t, |t| ≤ F.time / δ → ∀ x,
        fieldEq c (metricPath c F.base.lift (F.flow y)) (scalarPath (F.flow y)) (t,x) = 0) :
    ∃ e : Canonical.Evolution (einsteinChart c),
      e.flow = F.flow ∧ e.lift = F.base.lift ∧ e.small ≤ d₀ ∧ e.time ≤ F.time ∧
      ∃ K ≥ 1, ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ h, Canonical.Regular e h → TangentBound (K ^ h.length) (S h) := by
  obtain ⟨dB, hdB, hdBF, τB, hτB, hτBF, hB⟩ := F.tangent_buffer_of_reconstructs_below hd₀ hR
  obtain ⟨dD, hdD, _, τD, hτD, _, K, hK, hD⟩ := F.wait_derivative
  let d := min dB (min dD d₀)
  let τ := min τB τD
  have hd : 0 < d := lt_min hdB (lt_min hdD hd₀)
  have hτ : 0 < τ := lt_min hτB hτD
  have hdB' : d ≤ dB := min_le_left _ _
  have hdD' : d ≤ dD := (min_le_right _ _).trans (min_le_left _ _)
  have hd' : d ≤ d₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hdF := hdB'.trans hdBF
  have hτB' : τ ≤ τB := min_le_left _ _
  have hτF := hτB'.trans hτBF
  have hcap := (mul_le_mul_of_nonneg_left hdF
    (zero_le_one.trans (F.bound_ge_one.trans F.sizes.2.2.1))).trans_lt F.sizes.2.2.2
  let e := F.toHamiltonianBranch.evolution ⟨hd, hτ, F.sizes.2.2.1, hcap⟩
    (F.buffer_mono hB hdB' hτB') (fun y δ hy hs hδ t ht => by
      have htF := ht.trans (div_le_div_of_nonneg_right hτF hδ.1.le)
      exact ⟨((F.dynamics hy hs ⟨hδ.1, hδ.2.trans hdF⟩).2.2 t htF).1,
        hE y δ hy hs ⟨hδ.1, hδ.2.trans hd'⟩ t htF⟩)
  exact ⟨e, rfl, rfl, hd', hτF, K, hK,
    canonical_linearizes_of_waitDerivative e (F.wait_derivative_mono hD hdD' (min_le_right _ _)) hK⟩

end QG.Scalar.Geometry.EinsteinFlow
