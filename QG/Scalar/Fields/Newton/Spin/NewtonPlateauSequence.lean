import QG.Scalar.Fields.Newton.Activation.NewtonActivationPlateau
import QG.Scalar.Fields.Newton.Spin.NewtonCentreLimit

/-! The activation plateau along sequences of strongly converging centers. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
  QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

theorem newton_plateau_sequence {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a)
    {y : Amp} (hy : X 2 y) (hpos : 0 < normAmp y)
    (hSmall : xNorm 2 y < Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)))
    (f : ℝ → Amp) (hX : ∀ᶠ L in atTop, X 2 (toEnergy c (f L)))
    (hlim : Tendsto (fun L => xNorm 2 (toEnergy c (f L) - y)) atTop (𝓝 0))
    {L : ℕ → ℝ} {i : ℕ → ℕ} (hLtop : Tendsto L atTop atTop) (hitop : Tendsto i atTop atTop)
    (hL : ∀ n, 0 < L n)
    (hMass : ∀ n, movingOrderedWaitTaylorMassProfile c a
      (L n / scale (i n) * normAmp (toEnergy c (f (L n))) ^ 2) ≠ 0)
    {s : ℝ} (hs : 0 < s) (hRatio : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s)) :
    ∀ᶠ n in atTop,
      newtonActivationValue d F a (i n) (trialOrderedExteriorTaper d.windows (i n))
        (f (L n)) (L n) = 1 := by
  obtain ⟨hNear, _, hBound⟩ := newton_centre_limit c hy hSmall f hX hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLtop.eventually (hX.and hBound))
  have hShift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hTail := newton_activation_plateau d F ha
    (i := fun n => i (n + N)) (L := fun n => L (n + N)) (f := fun n => f (L (n + N)))
    (hitop.comp hShift) (fun n => hL (n + N)) hs (hRatio.comp hShift)
    (fun n => (hN (n + N) (by omega)).1)
    (fun n => (hN (n + N) (by omega)).2.1)
    (fun n => hMass (n + N)) (amplitude_norm_of_X hy).1 hpos ((hNear.comp hLtop).comp hShift)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hTail
  refine eventually_atTop.mpr ⟨K + N, ?_⟩
  intro n hn
  simpa only [Nat.sub_add_cancel (show N ≤ n by omega)] using hK (n - N) (by omega)

end QG.Scalar.Fields
