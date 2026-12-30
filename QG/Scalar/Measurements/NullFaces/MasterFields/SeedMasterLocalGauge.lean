import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeMomentum
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterProjectionAdd

/-! Local gauge invariance of the non-odd master read at a positive sphere. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Measurements.Stations
open QG.Canonical.Null (Diamond tangentBlock tangentMix)
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarM seedHighPolarW seedHighPolarY from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private radialSliceDeriv angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem seedMasterLocalLie_of_germs (D : Diamond e b z) {p : QuotientPoint}
    (hp : p ∈ D.patch) {W : Source} {ξ : Four → Four}
    (hSmooth : ∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap D.q p n.val))
    (hLie : ∀ n : Angle, ∀ᶠ q in 𝓝 (radialMap D.q p n.val),
      W.1 q = lie D.g ξ q ∧ W.2 q = fderiv ℝ D.field q (ξ q))
    (hBondi : ∀ᶠ a in 𝓝 p, ∀ n : Angle,
      let q := radialMap D.q a n.val
      let t := polarFrame D.q a n.val (0,1) 0
      metricPair (W.1 q) t t = 0 ∧ (∀ i, tangentMix D W.1 a n.val (0,1) i = 0) ∧
        (tangentBlock D W.1 a n.val).trace = 0) :
    seedMasterLocalLie D W ξ p := by
  have hNear := seedMaster_sphere_eventually hp (Q := fun q =>
    ContDiffAt ℝ 2 ξ q ∧ W.1 q = lie D.g ξ q ∧ W.2 q = fderiv ℝ D.field q (ξ q))
    fun n => ((hSmooth n).eventually (by decide)).and (hLie n)
  unfold seedMasterLocalLie
  filter_upwards [D.chart.1.mem_nhds hp,hNear,hBondi] with a ha h hb
  exact ⟨ha,fun n => ⟨(h n).1,(h n).2.1,(h n).2.2,hb n⟩⟩

/-- A local Bondi Lie variation has zero non-odd master read at the same
positive sphere, with the pivot used by the corresponding physical mode. -/
theorem SeedDiamondRawInputs.seedMaster_localGaugeWave
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (positive : Bool) (H : Harmonics) (j : ModeIndex) (hj : j.type ≠ .odd)
    {p : QuotientPoint} {ξ : Four → Four} {W : Source}
    (hNear : seedMasterLocalLie (P.realize hχ hz) W ξ p)
    (hFlat : positive = false ∧ j.degree < 2 →
      ∃ φ₀ : ℝ, P.fields.φ =ᶠ[𝓝 p] fun _ => φ₀)
    (hMono : ¬(positive = false ∧ j.degree < 2) → j.degree = 0 → monopoleG P p ≠ 0)
    (hPolar : ¬(positive = false ∧ j.degree < 2) → j.degree ≠ 0 →
      IsUnit (seedHighPolarM P (angular j) p).det) :
    seedMasterBondiWave P hχ hz positive H W j p = 0 := by
  let D := P.realize hχ hz
  let v := SeedMasterAmplitude.project D H j W
  let X := P.polarLieCoordinate ξ
  let α := seedPolarLieAlpha H j X p
  let β := seedPolarLieBeta H j X p
  let g := monopoleG P p
  have hψ : v.scalar p = angularSliceDeriv P.fields.φ p * α + radialSliceDeriv P.fields.φ p * β :=
    P.seedMaster_localGaugeScalar hχ hz hNear H j
  simp only [seedMasterBondiWave,hj,ite_false]
  change v.evenColumn P positive j p _ / Real.sqrt c.hbar = 0
  suffices hZero : v.evenColumn P positive j p = 0 by simp [hZero]
  have hDuo : (![0,0] : Duo) = 0 := by funext i; fin_cases i <;> rfl
  by_cases hFlatLow : positive = false ∧ j.degree < 2
  · obtain ⟨φ₀,hφ⟩ := hFlat hFlatLow
    have hu : angularSliceDeriv P.fields.φ p = 0 := by
      have hSection : ContinuousAt (fun u : ℝ => (u,p.2)) p.1 :=
        (continuous_id.prodMk continuous_const).continuousAt
      have h := hφ.comp_tendsto hSection
      change (fun u : ℝ => P.fields.φ (u,p.2)) =ᶠ[𝓝 p.1] (fun _ => φ₀) at h
      simp only [angularSliceDeriv,h.deriv_eq,deriv_const]
    have hr : radialSliceDeriv P.fields.φ p = 0 := by
      have hSection : ContinuousAt (fun r : ℝ => (p.1,r)) p.2 :=
        (continuous_const.prodMk continuous_id).continuousAt
      have h := hφ.comp_tendsto hSection
      change (fun r : ℝ => P.fields.φ (p.1,r)) =ᶠ[𝓝 p.2] (fun _ => φ₀) at h
      simp only [radialSliceDeriv,h.deriv_eq,deriv_const]
    rw [SeedMasterAmplitude.evenColumn,ite_eq_left hFlatLow,hψ,hu,hr]
    simpa only [zero_mul,add_zero,mul_zero] using hDuo
  obtain ⟨hH,hN⟩ := P.seedMaster_localGaugeMomentum hχ hz hNear H j
  rw [SeedMasterAmplitude.evenColumn,ite_eq_right hFlatLow]
  by_cases hDegree : j.degree = 0
  · rw [ite_eq_left hDegree]
    have ha : angular j = 0 := by simp [angular,hDegree]
    have hβ : β = 0 := by
      have h := (P.seedMaster_localGaugeProjected hχ hz hNear H j).self_of_nhds.2.2.2
      simpa [β,ha] using h
    have hMon : seedMasterMonopoleMomentum P v.scalar v.lapse v.clock p = g^2*α := by
      have h := congrArg (fun q : Duo => q 1) hN
      simpa [v,g,α,X,ha,seedMasterReducedMomentum,seedMasterReducedH,seedMasterReducedP₀,
        seedMasterMonopoleMomentum,seedHighPolarM,seedHighPolarW,seedHighPolarY,polarEntries,Matrix.mulVec,
        dotProduct,Fin.sum_univ_two] using h
    have hZ : p.2*v.scalar p = g*α := by
      rw [hψ,hβ]
      simp only [monopoleG,g,mul_zero,add_zero]
      ring
    rw [hMon,hZ]
    have hg : g ≠ 0 := hMono hFlatLow hDegree
    have hCancel : g*α-g*(g^2*α/g^2) = 0 := by
      field_simp [hg]
      ring
    change (![0,g*α-g*(g^2*α/g^2)] : Duo) = 0
    rw [hCancel]
    exact hDuo
  · rw [ite_eq_right hDegree]
    change seedMasterReducedH c (angular j) v.shear v.scalar p -
      seedHighPolarB P (angular j) p *ᵥ ((seedHighPolarM P (angular j) p)⁻¹ *ᵥ
        seedMasterReducedMomentum P (angular j) v.shear v.scalar v.shift v.lapse v.clock p) = 0
    rw [hN,mulVec_mulVec,mulVec_mulVec,mul_assoc,
      nonsing_inv_mul _ (hPolar hFlatLow hDegree),mul_one,hH,sub_self]

end QG.Scalar.Laboratory
