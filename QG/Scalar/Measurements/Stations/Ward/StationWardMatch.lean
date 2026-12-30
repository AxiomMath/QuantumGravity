import QG.Scalar.Measurements.Stations.Ward.StationShiftResponse
import QG.Scalar.Measurements.Stations.Rays.StationShiftCuts
import QG.Scalar.Measurements.Stations.Ward.StationWardField
import QG.Scalar.Measurements.Stations.Rays.StationCutRead

/-! The two physical cuts of a single incoming perturbation. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null Fields
open Barriers (modes)
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ a b d : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p} {Z : SeedBox e hχ d τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B} {T : Amp → FaceAffineL2 (Z.D θ).B}

/-- Every angular list on the smaller cone sees the restriction of
the same regular position and canonical momentum. Both cuts retain the
integral identity against their original physical Ward densities. -/
theorem StationRankBox.wardMatch (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (R₀ : StationRankBox D Z) (hθ₀ : θ ∈ closedBall p Z.r)
    (C₀ : StationRankCone D Z θ (fun q => R₀.u (θ,q)) (fun q => R₀.v (θ,q)) T)
    (hd : d ≤ b) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) (f : Amp) (hf : Annular f) :
    ∃ q r : StationCutSlot S P → ℝ → ℝ,
      (∀ i, StationCutRegular b (q i) (r i)) ∧
      C.CutRead f (stationCauchyCut b true q r) ∧
      C₀.CutRead f (stationCauchyCut d true q r) := by
  obtain ⟨w,hw,J,F,A,hF,hA,source,V,read⟩ := C.ward f hf
  obtain ⟨w₀,hw₀,J₀,F₀,A₀,hF₀,hA₀,source₀,V₀,read₀⟩ := C₀.ward f hf
  obtain ⟨Y,waves⟩ := C.wardField hF hA V
  obtain ⟨Y₀,waves₀⟩ := C₀.wardField hF₀ hA₀ V₀
  let y := rimStrengthToAmplitude c θ
  let s := D.K (y,d) - D.K (y,b)
  have hShift (q : QuotientPoint) :
      D.bondi θ b q = ((D.bondi θ d q).1+s,(D.bondi θ d q).2) := by
    simp only [StationLowDomain.bondi,s,y,Prod.mk.injEq,and_true]
    ring
  have hChart (a : QuotientPoint) : C₀.P.q =ᶠ[𝓝 a] fun t => C.P.q (t.1+s,t.2) := by
    filter_upwards with t
    rw [C₀.raw t,C.raw]
    simp only [s,y]
    ring_nf
  have same : Z.z θ = B.z θ :=
    (Z.label θ (Z.covers hθ₀)).trans (B.label θ (B.covers hθ)).symm
  have matchAt (q : QuotientPoint) (ht : 0 ≤ q.1) (hr : q.1+q.2 ≤ d) (hx : 0 < q.2) :
      (∀ j, V₀.wave true modes j (D.bondi θ d q) = V.wave true modes j (D.bondi θ b q)) ∧
      ∀ l, stationPolarConnection C₀.P (D.bondi θ d) l q =
        stationPolarConnection C.P (D.bondi θ b) l q := by
    have low := C₀.inside q ht hr hx.le
    have hLow : D.bondi θ d q ∈ C₀.L.positive :=
      ⟨low.1,low.2,(C₀.chart.interior q ht hr hx).2.2.1⟩
    have hPatch := (C.chart.nullRates ht (hr.trans hd) hx).2.1
    obtain ⟨hWave,hCon⟩ := stationShiftResponse C₀.P C.P hχ C₀.hz C.hz same C₀.L
      q hShift (hChart _) hLow hPatch hF₀ hA₀ hF hA (hw₀.trans hw.symm) source₀ source V₀ V
    exact ⟨hWave modes,hCon⟩
  have eq (q : QuotientPoint) (ht : 0 ≤ q.1) (hr : q.1+q.2 ≤ d) (hx : 0 < q.2) :
      (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 → Y₀.scalar j q = Y.scalar j q) ∧
      ∀ m, Y₀.polar m q = Y.polar m q := by
    obtain ⟨small,smallPair⟩ := waves₀ q ht hr hx
    obtain ⟨large,largePair⟩ := waves q ht (hr.trans hd) hx
    have h := (matchAt q ht hr hx).1
    exact ⟨fun j hj => (small j hj).trans ((h j).trans (large j hj).symm),
      fun m => funext fun i => (smallPair m i).trans ((h _).trans (largePair m i).symm)⟩
  have con (x : ℝ) (hx : x ∈ Ioo 0 d) (m : StationPolarIndex) :
      stationPolarConnection C₀.P (D.bondi θ d) m.eigen (0,x) =
      stationPolarConnection C.P (D.bondi θ b) m.eigen (0,x) :=
    (matchAt (0,x) le_rfl (by simpa using hx.2.le) hx.1).2 m.eigen
  obtain ⟨q,r,reg,big,small⟩ := R.matchFields hθ C R₀ hθ₀ C₀ hd Y Y₀ eq con S P ho
  exact ⟨q,r,reg,⟨w,hw,J,F,A,hF,hA,source,V,Y,big.symm,read⟩,
    ⟨w₀,hw₀,J₀,F₀,A₀,hF₀,hA₀,source₀,V₀,Y₀,small.symm,read₀⟩⟩

end QG.Scalar.Measurements.Stations
