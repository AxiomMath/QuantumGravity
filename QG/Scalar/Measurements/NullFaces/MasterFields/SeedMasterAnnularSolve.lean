import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedLocal
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularPiece
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularSplit

/-! Compact annular master solutions with prescribed tilted-graph data. -/

noncomputable section

open Filter Set
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- Compactly supported configurations in the open radial interval admit
compact master solutions on the whole tilted graph. -/
theorem seedMasterAnnularSolve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {O : Set QuotientPoint} (hO : IsOpen O)
    {d : QuotientPoint → ℝ} {M P Z : QuotientPoint → E →L[ℝ] E}
    (hd : ContDiffOn ℝ ∞ d O) (hM : ContDiffOn ℝ ∞ M O)
    (hP : ContDiffOn ℝ ∞ P O) (hZ : ContDiffOn ℝ ∞ Z O) {s R : ℝ}
    (hs : 0 < s) (hChart : ∀ r ∈ Ioo 0 R, (s*(R-r),r) ∈ O ∧ s*d (s*(R-r),r) < 2)
    (hInv : ∀ p ∈ O, ∀ w : E, P p (M p w) = w ∧ M p (P p w) = w)
    (f : ℝ → E) (hf : ContDiff ℝ ∞ f) (hfSupport : tsupport f ⊆ Ioo 0 R) :
    let γ (r : ℝ) : QuotientPoint := (s*(R-r),r)
    let A (p : QuotientPoint) := (P p).comp
      (angularSliceDeriv M p - (d p/2) • radialSliceDeriv M p)
    ∃ W : QuotientPoint → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ O ∧
      (∀ r ∈ Ioo 0 R, ∀ᶠ p in 𝓝 (γ r), seedMasterSystem d A Z W p) ∧
      ∀ r, W (γ r) = f r ∧ radialSliceDeriv W (γ r) = deriv f r ∧
        angularSliceDeriv W (γ r) = 0 ∧ (f =ᶠ[𝓝 r] 0 → W =ᶠ[𝓝 (γ r)] 0) := by
  classical
  intro γ A
  have hγ : Continuous γ :=
    (continuous_const.mul (continuous_const.sub continuous_id)).prodMk continuous_id
  have hγO : MapsTo γ (Ioo 0 R) O := fun r hr => (hChart r hr).1
  have hPatch (r : Ioo (0 : ℝ) R) :=
    seedMasterMixedLocal hO hd hM hP hZ hs r.property.1
      (hChart r r.property).1 (hChart r r.property).2 hInv
  choose G hG hCenter hSub hLocal using hPatch
  let U (r : Ioo (0 : ℝ) R) := γ ⁻¹' G r
  have hU (r : Ioo (0 : ℝ) R) : IsOpen (U r) := (hG r).preimage hγ
  have hCover (r : ℝ) (hr : r ∈ tsupport f) : ∃ i, r ∈ U i :=
    ⟨⟨r,hfSupport hr⟩,hCenter ⟨r,hfSupport hr⟩⟩
  have hCompact (v : ℝ → E) (hv : tsupport v ⊆ tsupport f) : HasCompactSupport v :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport v)
      (hv.trans (hfSupport.trans Ioo_subset_Icc_self))
  obtain ⟨n,i,g,hg,hSum⟩ := seedMasterAnnularSplit hf (hCompact f Subset.rfl) U hU hCover
  choose T hT hEq hData using (fun j : Fin n => hLocal (i j) (g j) (hg j).1)
  have hMaps (j : Fin n) : MapsTo γ (tsupport (g j)) (G (i j)) :=
    fun _ hr => ((hg j).2 hr).2
  have hPiece (j : Fin n) :=
    seedMasterAnnularPiece hγ (hG (i j)) (hCompact (g j) (fun _ hr => ((hg j).2 hr).1))
      (hMaps j) (hT j) (hg j).1 (d := d) (A := A) (Z := Z) (hEq j) (hData j)
  choose W hW hWCompact hWSupport hWSystem hWData using hPiece
  exact seedMasterAnnularSum hO hd hγO g W (fun j => (hg j).1)
    (fun j r hr => ((hg j).2 hr).1) hSum hW hWCompact
    (fun j => (hWSupport j).trans (hSub (i j)))
    (fun j r _ => hWSystem j r) hWData

end QG.Scalar.Laboratory
