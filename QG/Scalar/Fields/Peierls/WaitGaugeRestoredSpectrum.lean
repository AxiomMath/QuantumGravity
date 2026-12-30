import QG.Scalar.Fields.Peierls.WaitGaugeRestoredSlots
import QG.Scalar.Fields.Peierls.WaitRestoredMomentumSpectrum

/-! On-shell restoration with physical angular momentum spectra. -/

noncomputable section

open Matrix MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open QG.Geometry (traceFree)

/-- The background rate jets are available at every interior date on a
single source-independent entrance subball. -/
theorem EinsteinFlow.wait_hamiltonianRateJetBounds {c : Constants} (F : EinsteinFlow c) :
    ∃ a > 0, a ≤ F.base.radius ∧ ∀ {x : Realized c} (e : Canonical.Background x),
      e.radius ≤ a → e.lift = F.base.lift →
      ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
      ∀ {t}, t ∈ interior d i →
        let y := Canonical.segment e d i t
        let z := Energy.data y
        let A := e.lift y
        let p := Energy.potentials A
        HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) (1 + A.2.1) A.2.2 z.pi
          (partialD z.phi) := by
  obtain ⟨s,hs,hRate⟩ := F.base.hamiltonian_rate_bounds
  obtain ⟨K,hK,hQuad⟩ := F.base.graph_quadratic
  let a := min F.base.radius (min (1/K) (s/2))
  have haB : a ≤ F.base.radius := min_le_left ..
  have haK : a ≤ 1/K := (min_le_right ..).trans (min_le_left ..)
  have has : a ≤ s/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨a,lt_min F.base.positive (lt_min (one_div_pos.mpr hK) (half_pos hs)),haB,?_⟩
  intro x e he hl d i hd hi t ht y z A p
  have hBr := segment_branch e hd hi ht
  have hN : xNorm 2 y < a := hBr.ball.2.trans_le he
  have hY : inBall F.base.radius y := ⟨hBr.ball.1,hN.trans_le haB⟩
  have hq : ‖coordinates 2 y‖ < a := (coordinates_norm_le_xNorm hBr.ball.1).trans_lt hN
  have hQ : coordinates 2 y ∈ Metric.ball 0 F.base.radius := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hq.trans_le haB
  have hKq : K * ‖coordinates 2 y‖ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hq.le.trans haK)
  have hw : ‖F.base.w (coordinates 2 y)‖ ≤ ‖coordinates 2 y‖ :=
    (hQuad _ hQ).trans (by nlinarith [norm_nonneg (coordinates 2 y)])
  have hNear : xNorm 2 y + ‖F.base.w (coordinates 2 y)‖ < s := by
    have h' := add_lt_add hN (hw.trans_lt hq)
    linarith
  simpa only [z,A,p,hl] using hRate hY hBr.smooth hNear

set_option maxHeartbeats 2500000 in
/-- On a source-independent smaller entrance ball, the same on-shell
restored variation carries the exact two flat gauges, spatial Lebesgue
regularity and the angular momentum spectra with both infrared weights. -/
theorem EinsteinFlow.wait_causalDifference_restored_momentumSpectrum {c : Constants}
    (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let y := Canonical.segment e d i
        ∀ J, CompleteSource g φ I J →
          ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
            WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
            ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
              ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
                (I ×ˢ univ) ∧
              let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
              let Z (t : ℝ) (x : Space3) := boundaryLegendreDirection c g φ W (t,x)
              (∀ p : ScalarModel.Four, p.1 ∈ I → HasDerivAt
                (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) p) 0 0) ∧
              (∀ t ∈ I, ∀ z, (Z t z).momentum.trace = 0) ∧
              (∀ t ∈ I, ∀ j z, (∑ k, partialD (fun x => traceFree (Z t x).metric j k) k z) = 0) ∧
              (∀ t ∈ I,
                (∀ j k, SpatialLpJets 2 3 (fun z => (Z t z).metric j k)) ∧
                (∀ j k, SpatialLpJets 2 2 (fun z => (Z t z).momentum j k)) ∧
                SpatialLpJets 2 2 (fun z => (Z t z).phi) ∧
                SpatialLpJets 2 1 (fun z => (Z t z).pi)) ∧
              (∀ t ∈ I, ∀ j k, let f (z : Space3) := (Z t z).momentum j k
                ∃ hf : MemLp f 2 volume,
                  MemLp (fun ξ => ‖ξ‖⁻¹ • angularFourierL2 (hf.toLp f) ξ) 2 volume ∧
                  MemLp (fun ξ => (Real.sqrt ‖ξ‖)⁻¹ • angularFourierL2 (hf.toLp f) ξ) 2 volume) ∧
              let trP := gaugeLegendreTraceRate c (waitSpatialMetric e d i) (waitLapse e d i)
                (fun k p => waitShift e d i p k) (ret.1 - adv.1)
              ∀ t ∈ I, ∀ b : TestAux, b.2 = 0 →
                HasDerivAt (fun s : ℝ => weakVariation c (y t)
                  (realizeAux (F.base.w (coordinates 2 (y t)) + s • ((0,u t) : Auxiliary 2)))
                  (testAux (ellipticAux b)))
                  (∑ k : AuxiliarySlot, ∫ z, flatGaugeDefectCoefficient
                    (causalDifferenceSpatialMetric ret adv) trP k (t,z) *
                    testSlot k (ellipticAux b) z) 0 := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_flatGauge F
  obtain ⟨s,hs,_,hRate⟩ := EinsteinFlow.wait_hamiltonianRateJetBounds F
  refine ⟨min r s,lt_min hr hs,(min_le_left ..).trans hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hsmall ht d i hd hi I g φ y J hJ
  obtain ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,hTr,hDiv,hTests⟩ :=
    hSolve e (he.trans (min_le_left ..)) hf hl hsmall ht hd hi J hJ
  have hJets {t : ℝ} (ht : t ∈ I) := hRate e (he.trans (min_le_right ..)) hl hd hi ht
  refine ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,hTr,hDiv,?_,?_,hTests⟩
  · intro t ht
    exact wait_causalDifferenceRestored_spatialJets e hd hi hrg hag hrc hac hOrbit ht (hJets ht)
  · intro t ht
    exact wait_restoredMomentumSpectrum e hd hi hrg hag hrc hac hOrbit ht (hJets ht)

end QG.Scalar.Fields
