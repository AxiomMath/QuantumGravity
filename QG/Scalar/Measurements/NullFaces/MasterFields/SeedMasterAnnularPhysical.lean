import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularSolve
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedScalar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedPolar

/-! Compact annular solutions of the literal scalar and high-polar equations. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false

/-- The scalar identity frame yields the literal master equation near the
positive tilted graph, with compact support and the prescribed graph data. -/
theorem seedMasterAnnularScalar {O : Set QuotientPoint} (hO : IsOpen O)
    {d Z : QuotientPoint → ℝ} (hd : ContDiffOn ℝ ∞ d O) (hZ : ContDiffOn ℝ ∞ Z O)
    {s R : ℝ} (hs : 0 < s) (hChart : ∀ r ∈ Ioo 0 R, (s*(R-r),r) ∈ O ∧ s*d (s*(R-r),r) < 2)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hSupp : tsupport f ⊆ Ioo 0 R) :
    let γ (r : ℝ) : QuotientPoint := (s*(R-r),r)
    ∃ W : QuotientPoint → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ O ∧
      (∀ r ∈ Ioo 0 R, ∀ᶠ p in 𝓝 (γ r),
        2*radialSliceDeriv (angularSliceDeriv W) p =
          radialSliceDeriv (fun q => d q*radialSliceDeriv W q) p + Z p*W p) ∧
      ∀ r, W (γ r) = f r ∧ radialSliceDeriv W (γ r) = deriv f r ∧
        angularSliceDeriv W (γ r) = 0 ∧ (f =ᶠ[𝓝 r] 0 → W =ᶠ[𝓝 (γ r)] 0) := by
  intro γ
  obtain ⟨M,P,V,hM,hP,hV,hCoeffs⟩ := seedMasterMixedScalar hZ d
  obtain ⟨W,hW,hCompact,hSupport,hEq,hData⟩ :=
    seedMasterAnnularSolve hO hd hM hP hV hs hChart
      (fun p _ w => ⟨(hCoeffs p w).1,(hCoeffs p w).2.1⟩) f hf hSupp
  refine ⟨W,hW,hCompact,hSupport,?_,hData⟩
  intro r hr
  filter_upwards [hEq r hr] with p hp
  simpa only [seedMasterSystem,(hCoeffs p (radialSliceDeriv W p)).2.2.1,
    (hCoeffs p (W p)).2.2.2,add_zero,smul_eq_mul] using hp

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The high-polar frame yields the physical connection and potential of
the master equation on an annulus, with the prescribed graph data. -/
theorem seedMasterAnnularPolar (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 6 ≤ a)
    {O : Set QuotientPoint} (hO : IsOpen O) (hSub : O ⊆ (E.realize hχ hz).patch)
    {s R : ℝ} (hs : 0 < s)
    (hChart : ∀ r ∈ Ioo 0 R, (s*(R-r),r) ∈ O ∧ s*monopoleD E (s*(R-r),r) < 2)
    (f : ℝ → Duo) (hf : ContDiff ℝ ∞ f) (hSupp : tsupport f ⊆ Ioo 0 R) :
    let γ (r : ℝ) : QuotientPoint := (s*(R-r),r)
    ∃ W : QuotientPoint → Duo, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ O ∧
      (∀ r ∈ Ioo 0 R, ∀ᶠ p in 𝓝 (γ r),
        (2 : ℝ) • (radialSliceDeriv (angularSliceDeriv W) p +
          seedMasterPolarConnection E a p *ᵥ radialSliceDeriv W p) =
            radialSliceDeriv (fun q => monopoleD E q • radialSliceDeriv W q) p +
              seedMasterPolarPotential E a p *ᵥ W p) ∧
      ∀ r, W (γ r) = f r ∧ radialSliceDeriv W (γ r) = deriv f r ∧
        angularSliceDeriv W (γ r) = 0 ∧ (f =ᶠ[𝓝 r] 0 → W =ᶠ[𝓝 (γ r)] 0) := by
  intro γ
  obtain ⟨hd,M,P,V,hM,hP,hV,hCoeffs⟩ := seedMasterMixedPolar E hχ hz ha
  obtain ⟨W,hW,hCompact,hSupport,hEq,hData⟩ :=
    seedMasterAnnularSolve hO (hd.mono hSub) (hM.mono hSub) (hP.mono hSub) (hV.mono hSub) hs hChart
      (fun p hp w => ⟨(hCoeffs p (hSub hp) w).1,(hCoeffs p (hSub hp) w).2.1⟩) f hf hSupp
  refine ⟨W,hW,hCompact,hSupport,?_,hData⟩
  intro r hr
  have hγO : γ r ∈ O := (hChart r hr).1
  filter_upwards [hEq r hr,hO.mem_nhds hγO] with p hp hpO
  have hConn := (hCoeffs p (hSub hpO) (radialSliceDeriv W p)).2.2.2.2.1
  have hPot := (hCoeffs p (hSub hpO) (W p)).2.2.2.2.2
  simpa only [seedMasterSystem,hConn,hPot] using hp

end QG.Scalar.Laboratory
