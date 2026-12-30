import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowEquation
import QG.Scalar.Measurements.Stations.Variation.StationLiftAnnulus
import QG.Scalar.Measurements.Stations.Optics.StationLowAxis
import QG.Scalar.Measurements.Stations.Optics.StationLowRemainder
import QG.Scalar.Measurements.Stations.Optics.StationLowSwitch
import QG.Scalar.Measurements.Stations.Rays.StationPolarConformal

/-! The two curved scalar equations on a conformal cone in the signed rank domain. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationLift_residual from QG.Scalar.Measurements.Stations.Variation.StationLiftAnnulus
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Potential in the physical conformal variables before separating the centrifugal term. -/
def stationLowPotential (P : SeedDiamondRawInputs e z τ b)
    (Q : QuotientPoint → QuotientPoint) (j : ModeIndex) (p : QuotientPoint) : ℝ :=
  -(stationPolarRho Q p * stationPolarKappa Q p) *
    (if j.degree = 0 then seedMonopolePotential P (Q p)
     else seedMasterPolarPotential P 2 (Q p) 1 1)

variable {P : SeedDiamondRawInputs e z τ b} {d t : ℝ}
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}

/-- The two regular parts are continuous through the axis. The bound is common to
every position on the closed cone and every monopole and dipole slot. -/
theorem StationProbeChart.lowBounds (h : StationProbeChart P d t Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z) (L : SeedMasterLowChart P)
    (hMap : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 → Q p ∈ L.U ×ˢ L.I) :
    let K := {p : QuotientPoint | t ≤ p.1 ∧ p.1+p.2 ≤ d ∧ 0 ≤ p.2}
    ∃ C ≥ (1:ℝ), ∀ j : ModeIndex, j.degree < 2 →
      let n := (order true j : ℝ)
      ∃ R : QuotientPoint → ℝ, ContinuousOn R K ∧
        ∀ p ∈ K, |R p| ≤ C ∧ (0 < p.2 →
          stationLowPotential P Q j p = n*(n+1)*(1+p.2^2*u p)/p.2^2 + R p) := by
  intro K
  have hK : IsCompact K := by
    have hClosed : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
    refine (isCompact_Icc (a := t) (b := d) |>.prod
      (isCompact_Icc (a := 0) (b := d-t))).of_isClosed_subset hClosed ?_
    rintro p ⟨ht,hd,hr⟩
    exact ⟨⟨ht,by linarith⟩,hr,by linarith⟩
  have hC (p : QuotientPoint) (hp : p ∈ K) : ContDiffAt ℝ 1 Q p := by
    obtain ⟨ht,hd,hr⟩ := hp
    rcases eq_or_lt_of_le hr with he|hPos
    · have hAxis := (h.axis p.1 ⟨ht,by linarith⟩).1
      rwa [show p = (p.1,0) from Prod.ext rfl he.symm]
    · exact (h.interior _ ht hd hPos).1.of_le (by norm_num)
  let rate := fun p => stationPolarRho Q p * stationPolarKappa Q p
  have hs : ContinuousOn rate K := by
    intro p hp
    have hD := (hC p hp).continuousAt_fderiv one_ne_zero
    have hA : ContinuousAt (stationPolarRho Q) p :=
      (hD.clm_apply (continuousAt_const (y := ((1,1) : QuotientPoint)))).fst.neg.div_const 2
    have hB : ContinuousAt (stationPolarKappa Q) p :=
      (hD.clm_apply (continuousAt_const (y := ((1,-1) : QuotientPoint)))).snd.neg
    exact (hA.mul hB).continuousWithinAt
  have hRate (p : QuotientPoint) (hp : p ∈ K) (hr : 0 < p.2) :
      0 < (Q p).2 ∧ (1+p.2^2*u p)/p.2^2 = rate p * P.fields.k (Q p) / (Q p).2^2 := by
    obtain ⟨_,hP,_,_,_,_,_,hAngular⟩ := h.nullRates hp.1 hp.2.1 hr
    exact ⟨hP.2.2,hAngular⟩
  obtain ⟨R₀,R₁,h₀,h₁,C,hC',hB,hZ⟩ := stationLowRemainder L hχ hz hK
    (fun p hp => (hC p hp).continuousAt.continuousWithinAt) hs
    (fun p hp => hMap p hp.1 hp.2.1 hp.2.2) hRate
  refine ⟨C,hC',?_⟩
  intro j hj n
  by_cases hz₀ : j.degree = 0
  · have hn : n*(n+1) = 2 := by norm_num [n,order,hz₀]
    refine ⟨R₀,h₀,fun p hp => ⟨(hB _ hp).1,fun hr => ?_⟩⟩
    rw [hn,stationLowPotential,ite_eq_left hz₀]
    exact (hZ p hp hr).1
  · have hj₁ : j.degree = 1 := by omega
    have hn : n*(n+1) = 12 := by norm_num [n,order,hj₁]
    refine ⟨R₁,h₁,fun p hp => ⟨(hB _ hp).2,fun hr => ?_⟩⟩
    rw [hn,stationLowPotential,ite_eq_right hz₀]
    exact (hZ p hp hr).2

/-- The same Green displacement gives the affine trace, a regular wave at the
axis and the exact inhomogeneous source for every smooth time switch. -/
theorem StationProbeChart.lowWave (h : StationProbeChart P d t Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z) (L : SeedMasterLowChart P)
    (hMap : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 → Q p ∈ L.U ×ˢ L.I)
    {B : ℝ} (hStrict : Canonical.Null.Strict (P.realize hχ hz) B true) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics)
        (j : ModeIndex), j.degree < 2 →
        let T := V.wave true H j
        let W := stationLowPotential P Q j
        (∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = T (0,r)) ∧
        ∃ Y : QuotientPoint → ℝ,
          StationWaveField d t 0 W Y (fun _ x => Y (d-x,x)) ∧
          ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
            Y =ᶠ[𝓝 p] T ∘ Q ∧ ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f p.1 →
              stationWaveResidual W (fun q => f q.1 * Y q) p =
                2 * deriv f p.1 * angularSliceDeriv Y p + deriv (deriv f) p.1 * Y p := by
  intro D J R A hR hA V H j hj T W
  have hRead := (P.seedMaster_waveLow hχ hz hStrict L hR hA V H j hj).1
  have hEq := P.seedMaster_lowEquation hχ hz hStrict L hR hA V H j hj
  obtain ⟨Y,hAxis,hY⟩ := h.lowAxis hχ hz L hMap hStrict hR hA V H j hj
  have hWave (p : QuotientPoint) (ht : t ≤ p.1) (hd : p.1+p.2 ≤ d) (hr : 0 < p.2) :
      ContDiffAt ℝ 2 Y p ∧ stationWaveResidual W Y p = 0 := by
    obtain ⟨hQ,hP,hSpeed,hρ,hConst,hOut,hIn,_⟩ := h.nullRates ht hd hr
    have hp := hMap p ht hd hr.le
    obtain ⟨hT,hLaw⟩ := hEq (Q p) ⟨hp.1,hp.2,hP.2.2⟩
    have he : Y =ᶠ[𝓝 p] T ∘ Q := hY p ht hd hr
    refine ⟨(hT.comp p hQ).congr_of_eventuallyEq he,?_⟩
    rw [(stationLift_residual (V := W) EventuallyEq.rfl he).eq_of_nhds]
    let Z := if j.degree = 0 then seedMonopolePotential P (Q p)
      else seedMasterPolarPotential P 2 (Q p) 1 1
    apply stationProbeReparam (d := monopoleD P) (V := -Z) hQ hT hSpeed hρ hConst hOut hIn
    · rw [neg_mul,sub_neg_eq_add]
      exact hLaw
    · exact (neg_mul _ _).trans (mul_neg _ _).symm
  refine ⟨hRead,Y,⟨fun p ht hd hr => (hWave p ht hd hr).1,?_,?_,?_⟩,?_⟩
  · intro p ht hd hr i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    exact (hWave p ht hd hr).2
  · intro s hs i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    exact hAxis s hs
  · intro x _ i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
  · intro p ht hd hr
    obtain ⟨hC,hW⟩ := hWave p ht hd hr
    exact ⟨hY p ht hd hr,fun _ hf => stationLowSwitch hC hW hf⟩

end QG.Scalar.Measurements.Stations
