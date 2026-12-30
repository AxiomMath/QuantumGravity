import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCompact
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeApprox
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeRegular
import QG.Scalar.Measurements.Stations.Waves.StationWaveWard

/-! Unrestricted label measurements of a single odd mode of the positive inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson
open Barriers (modes)
open private stationFluxAffine_image from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationProbeWronskian_congr {l r : ℝ} (h : l ≤ r) {A B : ℝ → ℝ}
    (he : EqOn A B (Ioo l r)) (f : ℝ → ℝ) :
    (∫ s in l..r, f s * deriv A s - deriv f s * A s) =
      ∫ s in l..r, f s * deriv B s - deriv f s * B s := by
  apply intervalIntegral.integral_congr_Ioo_of_le h
  intro s hs
  have hab : A =ᶠ[𝓝 s] B := (isOpen_Ioo.eventually_mem hs).mono he
  simp only [hab.eq_of_nhds,hab.deriv_eq]

theorem StationWaveReading.congr {C : ℝ} {D : Diamond e b z} {H : Harmonics}
    {V : Inverse H D true C} {F G : Label → Profile} (h : StationWaveReading V F)
    (he : ∀ w m, m.type = .odd → EqOn (F w m) (G w m) (Ioo 0 D.B)) :
    StationWaveReading V G := by
  intro w m hm f hf hs
  exact (stationProbeWronskian_congr D.regular.2.2.2.2.2.2.1.le (he w m hm) f).symm.trans
    (h w m hm f hf hs)

theorem StationOddReading.congr {C : ℝ} {D : Diamond e b z} {H : Harmonics}
    {V : Inverse H D true C} {I : Band} {F G : Label → Profile} (h : StationOddReading V I F)
    (he : ∀ w m, m.type = .odd → EqOn (F w m) (G w m) I.range) :
    StationOddReading V I G := by
  intro w m hm f hf hs
  have hI : I.A ≤ I.B := by
    unfold Band.A Band.B
    linarith only [I.inside.1]
  exact (stationProbeWronskian_congr hI (he w m hm) f).symm.trans (h w m hm f hf hs)

/-- Physical odd projection of the incoming derivative, in the marked affine clock. -/
def stationProbeFace (D : Diamond e b z) (w : Label) (m : ModeIndex) (t : ℝ) : ℝ :=
  oddProfile D modes (faceWardVariation D w).1 m (Function.invFunOn D.affine (Icc 0 D.rim) t)

theorem stationProbeFace_eval (D : Diamond e b z) (w : Label) (m : ModeIndex)
    {r : ℝ} (hr : r ∈ Icc 0 D.rim) :
    stationProbeFace D w m (D.affine r) = oddProfile D modes (faceWardVariation D w).1 m r := by
  rw [stationProbeFace, D.affineClock.2.1.injOn.leftInvOn_invFunOn hr]

/-- All smooth interior tests against the actual odd trace. The same inverse
and source family work for every choice of the incident label. -/
theorem stationProbeReading {C : ℝ} (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (hd : Canonical.Regular e (stripHistory z τ)) :
    let D := P.realize hχ hz
    FacePolarCertified D → StationConeControl D →
    ∀ (W : StationEnergyFamily D true)
      (U : ∀ J : StationCompactSource D, SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab)),
      (∀ J, W.read modes J.val = (U J).read modes) →
      ∀ V : Inverse modes D true C, V.read = W.read modes →
        StationWaveReading V (stationProbeFace D) := by
  intro D hCert hc W U hRead V hV w m hm f hf hs
  obtain ⟨K,R,A,hR,hA,hW⟩ := W.toStationEquatorFamily.probeGreen w
  obtain ⟨g,hg,hMatch⟩ := P.stationProbeRegular hχ hz hR hA modes m hm
  rw [hW] at hMatch
  have hG : EqOn (stationProbeFace D w m) g (Ioo 0 D.B) := by
    rw [← stationFluxAffine_image D]
    rintro _ ⟨r,hr,rfl⟩
    rw [stationProbeFace_eval D w m (Ioo_subset_Icc_self hr), hMatch r (Ioo_subset_Ioc_self hr)]
  rw [stationProbeWronskian_congr D.regular.2.2.2.2.2.2.1.le hG f]
  let F : Profile := fun j => if j = m then f else 0
  obtain ⟨hF,J,hOnly,hT⟩ := stationProbeApprox P hχ hz V.strict hc W modes U hRead m hm f hf hs
  have hFm : F m = f := ite_eq_left rfl
  have hStep (n : ℕ) :
      let X := W.read modes (J n).val
      (∫ s in (0:ℝ)..D.B, X m s * deriv g s - deriv (X m) s * g s) =
        2 * (pairAmp (amplitude c.hbar w) (V.f X)).im := by
    intro X
    have hPair := stationProbeCompact P hχ hz hd V.strict hCert hc W (J n) (U (J n))
      (hRead _) w m hm (hOnly n) hg (fun r hr => hMatch r (Ioo_subset_Ioc_self hr))
    have hDual := (W.dual (J n).slab w).symm.trans ((V.trace _ (J n).property).2.2 w)
    rw [hV] at hDual
    have he : (pairAmp (amplitude c.hbar w) (W.incident (J n))).im =
        (pairAmp (amplitude c.hbar w) (V.f X)).im :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero c.quantum.ne') hDual
    exact hPair.trans (congrArg (2 * ·) he)
  have h := stationWaveReadLimit V w m hg (F := F) (T := fun n => W.read modes (J n).val)
    hF (fun n => W.read_energy modes (J n)) hT hStep
  rw [hFm] at h
  exact h

end QG.Scalar.Measurements.Stations
