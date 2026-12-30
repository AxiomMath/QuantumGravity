import QG.Scalar.Measurements.Survey.Apparatus.PilotSingletonTangent
import QG.Scalar.Geometry.Flow.StrongTransport

/-! Strong inverse continuity on the signed singleton strip. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (TangentBound boundedReal_congr)
open Geometry.DifferenceProof (mapValid normCongr)
open private tangent_inverse_continuousOn from QG.Scalar.Geometry.Flow.StrongTransport

set_option autoImplicit false

private theorem stationVaryStrong_bound {P Q : Tangent} {K : ℝ}
    (hQ : TangentBound K Q) (hDirect : ∀ a, Amplitude a → P.direct a =ᵐ[volume] Q.direct a) :
    TangentBound K P := by
  refine ⟨hQ.1, fun a ha => ?_⟩
  let b := Q.inverse a
  have hb : Amplitude b := mapValid Q.continuous.2 ha
  have hImage : P.direct b =ᵐ[volume] a := (hDirect b hb).trans (Q.onto a ha).1
  have hInv : P.inverse a =ᵐ[volume] Q.inverse a :=
    (boundedReal_congr P.continuous.2 (mapValid P.continuous.1 hb) ha hImage).symm.trans
      (P.onto b hb).2
  have hNorm := hQ.2 a ha
  exact ⟨(normCongr (hDirect a ha)).trans_le hNorm.1, (normCongr hInv).trans_le hNorm.2⟩

/-- Match the two closed halves at zero. The same direct path is used
for the inverse continuity and the derivative on the energy core. -/
theorem stationVary_signed {c : Constants} (F : Geometry.EinsteinFlow c)
    {C : Chart c} {e : Canonical.Evolution C} {S : History → Tangent} {K : ℝ}
    (hK : 1 ≤ K)
    (hMatch : ∀ {z : Label} {T : ℝ}, Canonical.Regular e [(z, T)] →
      ∃ R : ℝ → Tangent,
        (∀ t ∈ uIcc (0 : ℝ) T, TangentBound K (R t) ∧
          (∀ a, Amplitude a → (S [(z, t)]).direct a =ᵐ[volume] (R t).direct a) ∧
          (∀ v, Geometry.AmpCore c v → (S [(z, t)]).direct (toAmp c v) =ᵐ[volume]
            toAmp c (F.tangent (energyData c z) v t))) ∧
        ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((S [(z, t)]).direct a)) (uIcc 0 T))
    {z : Label} {r : ℝ} (hr : 0 < r) (hLeft : Canonical.Regular e [(z, -r)])
    (hRight : Canonical.Regular e [(z,r)]) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
    (∀ᶠ s in 𝓝 t, TangentBound K (S [(z,s)])) ∧
    (∀ a, Amplitude a → ContinuousAt (fun s => ampLp ((S [(z,s)]).inverse a)) t) ∧
    ∀ᶠ s in 𝓝 t, ∀ v, Geometry.AmpCore c v →
      (S [(z,s)]).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent (energyData c z) v s) := by
  obtain ⟨_, hNeg, hNegCont⟩ := hMatch hLeft
  obtain ⟨_, hPos, hPosCont⟩ := hMatch hRight
  have hZero : -r ≤ 0 := neg_nonpos.mpr hr.le
  rw [uIcc_of_ge hZero] at hNeg hNegCont
  rw [uIcc_of_le hr.le] at hPos hPosCont
  have hUnion : Icc (-r) 0 ∪ Icc 0 r = Icc (-r) r := Icc_union_Icc_eq_Icc hZero hr.le
  let P (s : ℝ) := S [(z,s)]
  have hBound (s : ℝ) (hs : s ∈ Icc (-r) r) : TangentBound K (P s) := by
    rw [← hUnion] at hs
    rcases hs with hs | hs
    · exact stationVaryStrong_bound (hNeg s hs).1 (hNeg s hs).2.1
    · exact stationVaryStrong_bound (hPos s hs).1 (hPos s hs).2.1
  have hDirect (a : Amp) (ha : Amplitude a) :
      ContinuousOn (fun s => ampLp ((P s).direct a)) (Icc (-r) r) := by
    rw [← hUnion]
    exact (hNegCont a ha).union_of_isClosed (hPosCont a ha) isClosed_Icc isClosed_Icc
  have hNear : ∀ᶠ s in 𝓝 t, s ∈ Icc (-r) r :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  refine ⟨hNear.mono hBound, fun a ha => ?_, ?_⟩
  · exact (tangent_inverse_continuousOn hK hBound hDirect ha t
      (Ioo_subset_Icc_self ht)).continuousAt hNear
  filter_upwards [hNear] with s hs
  rw [← hUnion] at hs
  rcases hs with hs | hs
  · exact (hNeg s hs).2.2
  · exact (hPos s hs).2.2

/-- Strong inverse continuity from the small matched Einstein slab. -/
theorem stationVary_strong {c : Constants} (F : Geometry.EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {x : Realized c} (e : Canonical.Background x), e.flow = F.flow →
        e.small ≤ d → e.time ≤ τ →
        ∀ (S : History → Tangent), Canonical.Linearizes e S →
        ∀ {z : Label} {r : ℝ}, 0 < r → Canonical.Regular e [(z, -r)] →
          Canonical.Regular e [(z,r)] →
        ∀ t ∈ Ioo (-r) r,
          (∀ᶠ s in 𝓝 t, Geometry.TangentBound K (S [(z,s)])) ∧
          ∀ a, Amplitude a → ContinuousAt (fun s => ampLp ((S [(z,s)]).inverse a)) t := by
  obtain ⟨d, hd, hdSize, τ, hτ, hτTime, K, hK, hMatch⟩ :=
    QG.Scalar.Laboratory.NativePilotAdmission.matchedEinstein_singleton_direct F
  refine ⟨d, hd, hdSize, τ, hτ, hτTime, K, hK, ?_⟩
  intro x e hFlow hSmall hTime S hS z r hr hLeft hRight t ht
  have h := stationVary_signed F (S := S) hK (hMatch e hFlow hSmall hTime S hS)
    hr hLeft hRight t ht
  exact ⟨h.1,h.2.1⟩

end QG.Scalar.Measurements.Stations
