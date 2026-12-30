import QG.Scalar.Measurements.Stations.Ward.StationWardCutList
import QG.Scalar.Measurements.Stations.Ward.StationWardSignalList
import QG.Scalar.Measurements.Stations.Ward.StationWardMoveTests

/-! One actual Ward cut reads both quadratures of the advanced tests. -/

noncomputable section

open Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators Classical ContDiff InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open Barriers (modes)

theorem StationRankBox.advancedRead (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {T h : ℝ} (ht : 0 < T) (htb : T < b) (hh : h < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ)
    {F : Tangent} {K : StationWardColumns} (sig : C.WardSignals T ψ F K)
    (I : Finset (ModeIndex × ℤ)) (y : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (hy : ∀ i, StationWaveAnnular (y i))
    (w : ModeIndex → QuotientPoint → ℂ)
    (hw : ∀ j t, ⇑(stationWavePolynomial T (stationWaveFrequencies I j)
      (fun n => y (j,n)) t) =ᵐ[volume] fun r => w j (t,r))
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    (split : ∀ F : ModeIndex → ℝ, Function.support F ⊆ ↑(I.image Prod.fst) →
      ∑ j ∈ (I.image Prod.fst), F j = (∑ j ∈ S, F j) +
        ∑ m ∈ P, ∑ i, F (seedMasterHighPair m.1.property m.2 i)) :
    let f := fun j => stationWaveLoad ψ (Complex.re ∘ w j)
    let g := fun j => stationWaveLoad ψ (Complex.im ∘ w j)
    ∀ (Y : StationWardAdvanced C h f) (Z : StationWardAdvanced C h g),
    (∀ j, ContDiff ℝ 1 (f j)) →
    (∀ j, ∀ q ∈ tsupport (f j),
      0 < q.1 ∧ q.1 < T ∧ 0 < q.2 ∧ q.1+q.2 < b) →
    (∀ j ∉ I.image Prod.fst, f j = 0) →
    (∀ j, ContDiff ℝ 1 (g j)) →
    (∀ j, ∀ q ∈ tsupport (g j),
      0 < q.1 ∧ q.1 < T ∧ 0 < q.2 ∧ q.1+q.2 < b) →
    (∀ j ∉ I.image Prod.fst, g j = 0) →
    ∀ u : Amp, Annular u →
      let A := ∑ i ∈ I, K i (y i)
      let D' := ∑ i ∈ I, K (i.1,-i.2) (stationWaveConj (y i))
      ∃ X : StationCutList b S P, C.CutRead u X ∧
        X.form (Y.cut S P) = (⟪ampLp (F.direct u), A+D'⟫_ℂ).im ∧
        X.form (Z.cut S P) = (⟪ampLp (F.direct u), -Complex.I • (A-D')⟫_ℂ).im := by
  intro f g Y Z hf hs hoff hg hgs hgoff u hu A D'
  obtain ⟨v, hv, J, Ret, Adv, hRet, hAdv, hVariation, V, hWard⟩ := C.ward u hu
  obtain ⟨X, hMatch⟩ := C.wardField hRet hAdv V
  let U (j : ModeIndex) (q : QuotientPoint) := V.wave true modes j (D.bondi θ b q)
  have hMaster : C.MasterRead u U :=
    ⟨v, hv, J, Ret, Adv, hRet, hAdv, hVariation, V, rfl⟩
  obtain ⟨hReal, hImag⟩ := sig.list ht htb cut I y hy w hw hu hMaster
  refine ⟨X.cut S P, ⟨v, hv, J, Ret, Adv, hRet, hAdv, hVariation, V, X, rfl, hWard⟩, ?_, ?_⟩
  · exact (R.masterList hθ C ht htb hh Y (I.image Prod.fst) S P ho split
      hf hs hoff X U hMatch).trans hReal.symm
  · exact (R.masterList hθ C ht htb hh Z (I.image Prod.fst) S P ho split
      hg hgs hgoff X U hMatch).trans hImag.symm

end QG.Scalar.Measurements.Stations
