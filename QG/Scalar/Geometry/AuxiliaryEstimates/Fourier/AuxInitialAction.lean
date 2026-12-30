import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialFinite
import QG.Scalar.Geometry.Dirichlet.FirstVariationAction

/-! Compact-plane action conditions at finite physical regularity. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

/-- With C² auxiliary fields, the compact weak identity gives the actual
critical equation. The action is finite and C² on each compact test plane. -/
theorem zeroSource_action_conditions_of_compact_weak {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hm : ∀ x, (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x)
    (hf : Energy.finite c y 0 a)
    (hweak : ∀ v : Aux, QG.ScalarModel.variation v → weakVariation c y a v = 0) :
    (∀ v : Aux, QG.ScalarModel.variation v →
      HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v)) 0 0) ∧
      ∀ v w : Aux, QG.ScalarModel.variation v → QG.ScalarModel.variation w →
        let plane := fun p : ℝ × ℝ => a + p.1 • v + p.2 • w
        (∀ᶠ p in 𝓝 0, Energy.finite c y 0 (plane p)) ∧
          ContDiffAt ℝ 2 (Energy.action c y 0 ∘ plane) 0 := by
  have hr := regularPoint_of_contDiff_two_fields hy ha hm
  refine ⟨fun v hv => ?_, fun v w hv hw => zeroSource_planes_of_contDiff_two hr hy ha hf hv hw⟩
  have h : HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v)) (weakVariation c y a v) 0 :=
    zeroSource_action_firstVariation_of_contDiff_two hr hy ha hf hv
  simpa only [hweak v hv] using h

/-- The priced carrier fixed point at order at least two satisfies the
actual zero-source variational equations and the compact test-plane clauses. -/
theorem exists_initialCarrierFourierADM_action {s : ℕ} (hs₂ : 2 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ f ∈ auxFields (a t), ContDiff ℝ s f ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
            (∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det ∧
            (spatialMetric c y (a t) x).PosDef ∧ 0 < 1 + (a t).2.1 x ∧
            (spatialBlock (liftMetric c y (a t) x + (0 : Space3 → Tensor) x)).PosDef ∧
            (liftMetric c y (a t) x + (0 : Space3 → Tensor) x).det < 0) ∧
          Energy.finite c y 0 (a t) ∧
          (∀ v : Aux, QG.ScalarModel.variation v →
            HasDerivAt (fun p : ℝ => Energy.action c y 0 (a t + p • v)) 0 0) ∧
          ∀ v w : Aux, QG.ScalarModel.variation v → QG.ScalarModel.variation w →
            let plane := fun p : ℝ × ℝ => a t + p.1 • v + p.2 • w
            (∀ᶠ p in 𝓝 0, Energy.finite c y 0 (plane p)) ∧
              ContDiffAt ℝ 2 (Energy.action c y 0 ∘ plane) 0 := by
  obtain ⟨L, hL, h⟩ := exists_initialCarrierFourierADM_finite ((by decide : 1 ≤ 2).trans hs₂) hs c B hB
  refine ⟨L, hL, h.mono fun S hS Q u hu => ?_⟩
  obtain ⟨z, hReal, hnorm, hprice, ht⟩ := hS Q u hu
  refine ⟨z, hReal, hnorm, hprice, fun t => ?_⟩
  obtain ⟨y, hy, hread, hreg, hm, hf, hweak⟩ := ht t
  have h := zeroSource_action_conditions_of_compact_weak hy
    (fun f hf => (hreg f hf).1.of_le (by exact_mod_cast hs₂))
    (fun x => ⟨(hm x).2.1, (hm x).2.2.1⟩) hf hweak
  exact ⟨y, hy, hread, hreg, hm, hf, h⟩

end QG.Scalar.Geometry.AuxiliaryPrice
