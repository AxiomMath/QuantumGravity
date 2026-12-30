import QG.Scalar.Measurements.Stations.Optics.StationLaunchChart
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSource
import QG.Scalar.Measurements.Stations.Optics.StationLaunchZero
import QG.Scalar.Measurements.Stations.Optics.StationLaunchPush
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalBox

/-! Actual odd optical tests and their compact initial duals on the selected seed. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Boson
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b d ε : ℝ} {χ : Test} {θ : Param}

private theorem launchDual_series (P : SeedDiamondRawInputs e z τ d)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → ∀ (w : Label) {a : QuotientPoint}, a ∈ D.patch →
    ∀ {Y : Function3}, ContDiff ℝ ∞ Y →
      HasSum (fun m => stationOddColumn modes Y m *
        stationProbeCurl D modes m (faceWardVariation D w).1 a)
        (a.2^3 / Real.sqrt (c.gamma*c.hbar) *
          stationLaunchCurl D Y (faceWardVariation D w).1 a / D.k a) := by
  intro D E w a ha Y hY
  have hSmooth (n : Space3) (_ : ‖n‖ = 1) :
      ContDiffAt ℝ ∞ (faceWardVariation D w).1 (radialMap D.q a n) :=
    contDiffAt_infty.mpr fun k => ((E.ward w).1 k).1.contDiffAt
      ((D.regular.1.preimage continuous_fst).mem_nhds (P.date a ⟨ha.1,ha.2.1⟩))
  exact stationLaunchParseval D ha hSmooth (stationLaunchDipole P hχ hz E w a ha) hY

/-- One source on the common slab has the required physical locus,
zero mean, and the full optical reading for every unrestricted label.
The optical family uses the larger cone. The dual uses the marked member. -/
theorem stationLaunchDual {hχ : Completion χ} {ψ α v : QuotientPoint → ℝ}
    {F : QuotientPoint → QuotientPoint} (A : StationOpticalSlice τ ε ψ α v F)
    (D : Canonical.Null.Diamond e b z) (hD : D.slab = Ioo (-τ) τ)
    (hb : b < ε) (hd : b ≤ d) (hτ : 0 < τ)
    (hSmall : xNorm 6 (energyData c z) < stationSphericalCap e hτ)
    (hE : ∀ D' : Canonical.Null.Diamond e d z, D'.slab = Ioo (-τ) τ →
      Nonempty (StationEquatorFamily D'))
    {u v₀ : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWard : StationOpticalWard e hχ θ z τ d (-b) F u v₀ W)
    {Y : Function3} (hY : ContDiff ℝ ∞ Y)
    {f : QuotientPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ stationLaunchCone b) :
    ∃ (H : Metric4) (g : Amp), CompleteSource D.g D.field D.slab (H,0) ∧
      locus (H,0) ⊆ stationLaunchImage F (tsupport f) (tsupport Y) ∧
      Amplitude g ∧ Canonical.Null.initialDual D (H,0) g ∧ Fields.FlightZeroMean g ∧
      ∀ w : Label, 2 * (pairAmp (amplitude c.hbar w) g).im =
        ∫ p, f p * ∑' m, stationOddColumn modes Y m * W w m p := by
  obtain ⟨P,hz,Q,hProbe,hQ⟩ := hWard
  let R := P.realize hχ hz
  obtain ⟨E⟩ := hE R rfl
  have hb' : 0 < b := D.regular.2.2.2.2.1
  have hDate (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) : -b ≤ p.1 :=
    (neg_nonpos.mpr hb'.le).trans hp.1.le
  have hPatch (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) : Q p ∈ R.patch := by
    obtain ⟨_,ha,hr,_⟩ := hProbe.interior p (hDate p hp) (hp.2.2.le.trans hd) hp.2.1
    exact ⟨ha.1,ha.2,hr⟩
  have hMatch (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) :=
    hQ p (hDate p hp) (hp.2.2.le.trans hd) hp.2.1
  obtain ⟨hi,hq,hder⟩ := A.launchChart P hb (Q := Q)
    (fun p hp => ⟨(hPatch p hp).1,(hPatch p hp).2.1⟩)
    (fun p hp => (hPatch p hp).2.2) (fun p hp => (hMatch p hp).1)
  let m (a : QuotientPoint) := c.hbar * (a.2^3 / Real.sqrt (c.gamma*c.hbar) / R.k a)
  have hm (p : QuotientPoint) (hp : p ∈ stationLaunchCone b) : ContDiffAt ℝ ∞ m (Q p) := by
    have ha := hPatch p hp
    have hk : ContDiffAt ℝ ∞ R.k (Q p) :=
      P.fields.smooth.1.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ⟨ha.1,ha.2.1⟩)
    exact contDiffAt_const.mul (((contDiffAt_snd.pow 3).div_const _).div hk
      (R.chart.2.2.2 _ ha).1.ne')
  obtain ⟨k,hk,hkc,hks,hPush⟩ := stationLaunchPush (stationLaunchCone_open b) hi hq hder hm hf hc hs
  have hK : tsupport k ⊆ R.patch := hks.trans (image_subset_iff.mpr fun p hp => hPatch p (hs hp))
  obtain ⟨H,hH,hLoc,hRead⟩ := stationLaunchSource P hχ hz E hY hk hkc hK
  let J : StationSlabSource R := ⟨(H,0),hH⟩
  let g := -toAmp c (E.v J)
  have hg : Amplitude g := amplitude_neg (E.core J).2
  have hDual : Canonical.Null.initialDual D (H,0) g := E.dual J
  have hTest (w : Label) :
      c.hbar * (2 * (pairAmp (amplitude c.hbar w) g).im) =
        ∫ a, k a * stationLaunchCurl R Y (faceWardVariation R w).1 a := by
    rw [← hRead]
    change _ = sourcePair R.g J.val (faceWardVariation R w)
    exact (by rw [← mul_assoc,mul_comm c.hbar]; exact (E.dual J w).symm)
  refine ⟨H,g,by rw [hD]; exact hH,?_,hg,hDual,?_,?_⟩
  · intro y hy
    obtain ⟨a,ha,n,hn,hu,rfl⟩ := hLoc hy
    obtain ⟨p,hp,rfl⟩ := hks ha
    refine ⟨p,hp,n,hn,hu,?_⟩
    rw [radialMap,radialMap,show R.q (Q p) = F p from (hMatch p (hs hp)).1]
  · have hRot := (stationSpherical_ward e hτ).choose_spec.2 hχ hz hSmall P
    have hSupp : tsupport (fun a => c.hbar⁻¹ * k a) ⊆ R.patch :=
      tsupport_mul_subset_right.trans hK
    refine stationLaunchZero P hχ hz E hRot hg hSupp hY fun w => ?_
    simp only [mul_assoc,integral_const_mul]
    rw [← hTest w,inv_mul_cancel_left₀ c.quantum.ne']
  · intro w
    apply mul_left_cancel₀ c.quantum.ne'
    rw [hTest w,hPush,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport f
    · have hSeries := launchDual_series P hχ hz E w (hPatch p (hs hp)) hY
      have hSum : (∑' j, stationOddColumn modes Y j * W w j p) =
          (Q p).2^3 / Real.sqrt (c.gamma*c.hbar) *
            stationLaunchCurl R Y (faceWardVariation R w).1 (Q p) / R.k (Q p) := by
        rw [← hSeries.tsum_eq]
        refine tsum_congr fun j => ?_
        by_cases hj : j.type = .odd
        · rw [(hMatch p (hs hp)).2 w j hj]
        · simp [stationOddColumn,hj]
      rw [hSum]
      unfold m
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hp,zero_mul,mul_zero]

end QG.Scalar.Measurements.Stations
