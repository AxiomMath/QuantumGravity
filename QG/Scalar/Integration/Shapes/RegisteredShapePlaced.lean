import QG.Scalar.Integration.Shapes.RegisteredShapeInner
import QG.Canonical.BlackHoles.EmissionSpace

/-! Read a physical column with a tensor coefficient on its original chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPolygonRead (IsOccupied orderedWave coordinatesOnly chart_factor_pos
  chart_pull_ae ordered_sampling jacobianWeight)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (Admitted ReadsTT ScalarClockBand sample_screen)
open QG.Scalar.Microscopic.PhysicalPolygonPackedColumn (branch)
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding (shiftedSectors OrderedCarrier orderedRaw orderedRaw_insert
  polygonSector polygonSector_read polygonCoefficient polygonCoefficient_insert
  polygon_factor_eq symmetricCarrier)
open QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly (ShiftedSupport)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave (selectedRealized selectedRealized_wave)
open private shiftedSectors_support total_at from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly
open private allPermuted fockSections occupied_relabel from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private rawBranch coordinates_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
  {shape : Shape41 → Order} {A : Chart s μ shape}

private theorem support_occupied {d : ℕ}
    {admitted : ∀ n, Shell (d+n) → Spins (d+n) → Prop}
    (hOcc : ∀ n p σ, admitted n p σ → Occupied A c p σ)
    {N : ℕ} {p : Shell N} {σ : Spins N} (h : ShiftedSupport d admitted p σ) :
    Occupied A c p σ := by
  obtain ⟨n, e, π, hπ⟩ := h
  subst N
  exact occupied_relabel A c π (hOcc _ _ _ hπ)

private theorem lab_ae_of_shell (A : Chart s μ shape) (c : Constants) {odd : Bool} {n : ℕ}
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    {Q : Shell (16 + scalarCount odd + n) → Prop} (h : ∀ᵐ p ∂volume, Q p) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ᵐ k : Shell n ∂volume, Q (insertMomenta c odd (A.momenta a) k) :=
  chart_pull_ae A hJ (Measure.ae_ae_of_ae_prod ((ordered_sampling c odd n _).ae h))

variable {x : Realized c} [IsProbabilityMeasure μ] {z : Slot}
  {U : Lp x.H.E 2 (polygonMeasure μ)} {v : x.H.E}

private theorem column_occupied (h : Column x A z U v) : IsOccupied A v := by
  intro N
  have hs odd := shiftedSectors_support (fun n => h.ordered odd n) N
  filter_upwards [h.wave N, hs false, hs true] with k hk he ho σ hn
  rw [congrFun hk σ] at hn
  simp only [QG.Scalar.Microscopic.PhysicalPolygonPackedColumn.total, Pi.add_apply] at hn
  by_cases hz : shiftedSectors (branch A (selectedRealized x) z (sectionOf x μ) false U) N k σ = 0
  · rw [hz, zero_add] at hn
    exact support_occupied (fun n _ _ => QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen.occupied A c true n) (ho _ hn)
  · exact support_occupied (fun n _ _ => QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen.occupied A c false n) (he _ hz)

private theorem column_ordered (h : Column x A z U v)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hTT : ReadsTT A) (hBand : ScalarClockBand A) (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
    ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      A.factor c odd n a • orderedWave odd n v (A.momenta a) k j τ =
      if A.armAt a.shape = arm z then
        A.profile odd a τ • x.F.wave n (U (coordinatesOnly a)) k j else 0 := by
  let V := sectionOf x μ
  let X := selectedRealized x
  let g := polygonCoefficient A c odd n (x := X) z (V U)
  let raw := rawBranch A X z V odd n U
  have hraw : OrderedCarrier (Admitted A c odd n) raw := h.ordered odd n
  have hw := lab_ae_of_shell A c (hJ odd) (h.wave (16 + scalarCount odd + n))
  have ho := lab_ae_of_shell A c (hJ odd) (shiftedSectors_support (fun n => h.ordered (!odd) n)
    (16 + scalarCount odd + n))
  have hp := lab_ae_of_shell A c (hJ odd) (allPermuted hraw)
  have hr := polygonSector_read A c odd n hraw (hJ odd)
  filter_upwards [hw, ho, hp, hr] with a ha ho hp hr hd
  have hv := selectedRealized_wave x n (V U (coordinatesOnly a))
  filter_upwards [ha hd, ho hd, hp hd, hr hd, hv] with k hw ho hp hr hv j τ
  let p := insertMomenta c odd (A.momenta a) k
  let σ := insertSpins odd τ j
  obtain ⟨hAlign, hParity⟩ := sample_screen A c hTT hBand hd k j τ
  have hz : shiftedSectors (branch A X z V (!odd) U) (16 + scalarCount odd + n) p σ = 0 :=
    not_ne_iff.mp fun hn => hParity (ho _ hn)
  have he : orderedWave odd n v (A.momenta a) k j τ = polygonSector A c odd n g p σ := by
    calc
      _ = QG.Scalar.Microscopic.PhysicalPolygonPackedColumn.total A X z V (16 + scalarCount odd + n) U p σ := congrFun hw σ
      _ = _ := total_at A X z V U odd n p σ hz
  have hg : g σ (a,k) = if A.armAt a.shape = arm z then
        A.profile odd a τ • x.F.wave n (U (coordinatesOnly a)) k j else 0 := by
    calc
      _ = if A.armAt a.shape = arm z then
          (A.profile odd a τ : ℂ) * X.F.wave n (V U (coordinatesOnly a)) k j else 0 :=
            polygonCoefficient_insert A (x := X) c odd n z (V U) a k τ j
      _ = _ := by rw [congrFun hv j]; rfl
  by_cases hAdmitted : Admitted A c odd n p σ
  · rw [he]
    exact (hr _ hAdmitted).trans hg
  · have hzero (π : Equiv.Perm (Fin (16 + scalarCount odd + n))) :
        raw (p ∘ π) (σ ∘ π) = 0 :=
      not_ne_iff.mp fun hn => hAdmitted (hAlign π ((hp π).1 _ hn))
    have hWave : polygonSector A c odd n g p σ = 0 := by
      change symmetricCarrier raw p σ = 0
      simp [symmetricCarrier, symmetrize, hzero]
    have hCoef : g σ (a,k) = 0 := by
      have h := hzero 1
      change orderedRaw A c odd n (g σ) p = 0 at h
      rw [orderedRaw_insert A c odd n hd] at h
      have hf := (chart_factor_pos (c := c) A hd n).ne'
      rw [polygon_factor_eq A c odd n hd] at hf
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero_iff.mp hf).2))
    rw [he, hWave, ← hg, hCoef, smul_zero]

/-- The tensor representative of a physical column gives the occupied and ordered reads of
`EmissionSpace.Placed` on the same chart. -/
theorem Column.placed (h : Column x A z U v)
    (V : Mat3 × Space3 → x.H.E) (wave : ℝ → Shape41 → ℂ)
    (hU : ⇑U =ᵐ[polygonMeasure μ] fun y => wave y.2.2.1 y.2.2.2 • V (y.1, y.2.1))
    (hArm : ∀ᵐ q : ℝ × Shape41 ∂(volume.prod volume), wave q.1 q.2 ≠ 0 → A.armAt q.2 = arm z)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hTT : ReadsTT A) (hBand : ScalarClockBand A) : EmissionSpace.Placed x A wave V v := by
  refine ⟨column_occupied h, fun odd => ?_⟩
  have hUp := (coordinates_qmp (μ := μ) odd).ae hU
  let radialShapeMeasure := (volume : Measure ℝ).prod (volume : Measure Shape41)
  have hRegroup : MeasurePreserving
      (fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base => ((y.1, y.2.1), y.2.2))
      (polygonMeasure μ) ((μ.prod (volume : Measure Space3)).prod radialShapeMeasure) :=
    (measurePreserving_prodAssoc μ (volume : Measure Space3) radialShapeMeasure).symm
  have hAp := hRegroup.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_snd
    (μ := μ.prod (volume : Measure Space3))).ae hArm)
  have hAp' := (coordinates_qmp (μ := μ) odd).ae hAp
  filter_upwards [hUp, hAp', ae_all_iff.mpr (column_ordered h hJ hTT hBand odd)] with a hU hA ha hd n
  have hh := (fockSections x).wave_smul n (wave a.energy a.shape) (V (a.frame, a.momentum))
  filter_upwards [ha n hd, hh] with k hk hh σ τ
  change A.factor c odd n a • orderedWave odd n v (A.momenta a) k σ τ = _
  change U (coordinatesOnly a) = wave a.energy a.shape • V (a.frame, a.momentum) at hU
  have hh' : x.F.wave n (wave a.energy a.shape • V (a.frame, a.momentum)) k σ =
      wave a.energy a.shape * x.F.wave n (V (a.frame, a.momentum)) k σ := congrFun hh σ
  rw [hk σ τ, hU, hh']
  by_cases hz : wave a.energy a.shape = 0
  · simp [hz]
  · exact ite_eq_left (show A.armAt a.shape = arm z from hA hz)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
