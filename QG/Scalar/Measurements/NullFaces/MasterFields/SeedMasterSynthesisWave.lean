import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesisRead
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiWave

/-! Recovery of all prescribed master germs from one finite Bondi variation. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private amplitudeIndex_even SeedMasterAmplitudeFamily.extended
  SeedMasterAmplitudeFamily.evenRead SeedMasterAmplitudeFamily.oddShift
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesisRead
open private seedMasterEvenColumn_congr seedMasterEvenColumn_zero
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiWave
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

private theorem column_entry {k : ModeIndex} (hk : k.type ≠ .odd)
    (c : Constants) (p : QuotientPoint) :
    seedMasterBackColumn c (seedMasterAmplitudeIndex k) Y p
      (if k.type = .polar then 0 else 1) / Real.sqrt c.hbar = Y k p := by
  have hs : Real.sqrt c.hbar ≠ 0 := (Real.sqrt_pos.mpr c.quantum).ne'
  by_cases ht : k.type = .polar
  · have hd : 2 ≤ (seedMasterAmplitudeIndex k).degree :=
      (amplitudeIndex_even hk).2.1.symm ▸ k.high (by simp [ht])
    have hmk : seedMasterMate (seedMasterAmplitudeIndex k) = k := by
      rw [seedMasterAmplitudeIndex,ite_eq_left ht,seedMasterMate_apply_apply]
    rw [seedMasterBackColumn,ite_eq_left ht,ite_eq_left hd,hmk]
    simp [hs]
  · have h : k.type = .scalar := by cases he : k.type <;> simp_all
    simp [seedMasterBackColumn,seedMasterAmplitudeIndex,h,hs]

namespace SeedMasterAmplitudeFamily

private theorem evenColumn (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) {k : ModeIndex} (hk : k.type ≠ .odd)
    {r : ℝ} (hr : r ∈ Ioo 0 P.rim) {p : QuotientPoint}
    (hp : p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let j := seedMasterAmplitudeIndex k
    let v := SeedMasterAmplitudeFamily.extended U j
    let u := SeedMasterAmplitude.project D H k (U.physical H)
    u.evenColumn P positive k p = v.evenColumn P positive j p := by
  intro D j v u
  have h (q : QuotientPoint) (hq : q ∈ D.patch) :=
    SeedMasterAmplitudeFamily.evenRead U H hk hr hq
  obtain ⟨hψ,hℓ,hw,_,hs⟩ := h p hp
  have hU (hd : 0 < k.degree) : u.shift =ᶠ[𝓝 p] v.shift := by
    filter_upwards [D.chart.1.mem_nhds hp] with q hq
    exact (h q hq).2.2.2.1.trans (ite_eq_left hd)
  have he : u.evenColumn P positive k p = v.evenColumn P positive k p :=
    seedMasterEvenColumn_congr hψ hℓ hw hU (fun hd => hs.trans (ite_eq_left hd))
  rw [he]
  have hd : j.degree = k.degree := (amplitudeIndex_even hk).2.1
  simp only [SeedMasterAmplitude.evenColumn,angular,hd]

private theorem oddWave (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) {k : ModeIndex} (hk : k.type = .odd)
    {p : QuotientPoint}
    (hp : p ∈ (P.realize hχ hz).patch) :
    seedMasterBondiWave P hχ hz positive H (U.physical H) k p =
      SeedMasterAmplitude.oddScale c (angular k) *
        seedMasterOddQ (P.realize hχ hz) (SeedMasterAmplitudeFamily.extended U k).shift p / p.2 := by
  have hU : seedMasterReadOddShift (P.realize hχ hz) H k (U.physical H).1 =ᶠ[𝓝 p]
      (SeedMasterAmplitudeFamily.extended U k).shift := by
    filter_upwards [(P.realize hχ hz).chart.1.mem_nhds hp] with q hq
    exact SeedMasterAmplitudeFamily.oddShift U H hk hq
  simp only [seedMasterBondiWave,hk,ite_true,seedMasterOddField,SeedMasterAmplitude.oddScale,
    seedMasterOddQ,seedMasterReduced_radial_congr hU]

/-- The exact normalized read on every open graph germ, for all indices
irrespective of membership of the physical column in the finite family. -/
theorem wave (U : SeedMasterAmplitudeFamily P hχ hz positive s Y) (H : Harmonics)
    (A : SeedMasterAnnularChart P hχ hz positive s O) (k : ModeIndex)
    (r : ℝ) (hr : r ∈ Ioo 0 P.rim) :
    seedMasterBondiWave P hχ hz positive H (U.physical H) k =ᶠ[𝓝 (s*(P.rim-r),r)] Y k := by
  have hNear := (P.realize hχ hz).chart.1.eventually_mem (A.patch (A.graph r hr).1)
  have hz₀ (h : seedMasterAmplitudeIndex k ∉ U.modes) : Y k = 0 :=
    not_ne_iff.mp fun hn => h (U.covers k hn)
  by_cases ho : k.type = .odd
  · by_cases hm : k ∈ U.modes
    · filter_upwards [hNear,(U.realizes k hm r hr).1] with p hp h
      have ht := h.2
      rw [ite_eq_left ho] at ht
      rw [U.oddWave H ho hp,SeedMasterAmplitudeFamily.extended,ite_eq_left hm]
      exact ht.2
    · have hZ := hz₀ (by simpa [seedMasterAmplitudeIndex,ho] using hm)
      filter_upwards [hNear] with p hp
      rw [U.oddWave H ho hp,SeedMasterAmplitudeFamily.extended,ite_eq_right hm,hZ]
      simp [seedMasterOddQ,radialSliceDeriv]
  let j := seedMasterAmplitudeIndex k
  have hj : j.type ≠ .odd := by rw [show j.type = .scalar from (amplitudeIndex_even ho).1]; decide
  by_cases hm : j ∈ U.modes
  · filter_upwards [hNear,(U.realizes j hm r hr).1] with p hp h
    have ht := h.2
    rw [ite_eq_right hj] at ht
    simp only [seedMasterBondiWave,ite_eq_right ho,U.evenColumn H ho hr hp]
    rw [SeedMasterAmplitudeFamily.extended,ite_eq_left hm,ht.2]
    exact column_entry ho c p
  · filter_upwards [hNear] with p hp
    simp only [seedMasterBondiWave,ite_eq_right ho,U.evenColumn H ho hr hp]
    rw [SeedMasterAmplitudeFamily.extended,ite_eq_right hm,seedMasterEvenColumn_zero,hz₀ hm]
    simp

end SeedMasterAmplitudeFamily

end QG.Scalar.Measurements.Stations
