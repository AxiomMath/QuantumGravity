import QG.Scalar.Integration.Shapes.RegisteredShapeRawBudget
import QG.Scalar.Integration.Shapes.RegisteredShapeRawSpatial
import QG.Scalar.Integration.Shapes.RegisteredShapeRawMomentum
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilPrecutSupport

/-! The original age and momentum cut passes through both travelling
legs before restoration. It controls the sum of the carrier and body
momenta at every guarded radial read. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S) (T : PartnerWalk.Data Y P)
    (exit : Option ℕ → Op x.H)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

open QG.Scalar.Microscopic.PhysicalOrderedLowResidual (TotalMomentum)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (recoil_commute_compLp)
open QG.Scalar.Microscopic.PhysicalRecoilPrecutSupport (precut_radius_le)

variable {b : Radius} {p : Body.Calibration b} {τ C : ℝ}
    {axis : ∀ j, Fin (dimension d j) → x.H.E}
    {large : ∀ j, 0 < j → threshold s < mass s j →
      BodyPlacement.Large x p s d.partner (mass s j) τ C (axis j)}
    (W : PartnerBody.Data x p d D τ C axis large)

variable (hexit : ∀ i, Body.project (exit i))

variable {s₀ : Schedule} (B : RegisteredClockBlocks.LineFlights x s₀)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : B.openingMeasurable s μ)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)
local notation "old" => B.openingComponent s h rows
local notation "signal" =>
  B.openingSignal s h rows (rawResponse A T exit hexit C axis W.axis)

local notation "R" => QG.Scalar.Microscopic.RecoilTransform.canonical x.H

/-- The original old cut retains the translating window before either
leg travels. Its transform is the canonical transform on the line. -/
theorem openingComponent_momentum (j : Fin n) (u : Lp x.H.E 2 release) :
    ∀ᵐ q ∂(volume : Measure Four), r s.1 ^ (1 / 4 : ℝ) < ‖q.2‖ →
      (R).fourier (old j u) q = 0 := by
  let D := B.openingPrecut s
  let w := B.openingOld s h rows j u
  let v := Precut.retainFourier s ((R).fourier (D.guarded w))
  have cut : old j u = D.fibre.compLp ((R).fourier.symm v) := B.openingCut_apply s w
  rw [cut, recoil_commute_compLp, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [D.fibre.coeFn_compLp v,
    Precut.retainFourier_ae s ((R).fourier (D.guarded w))] with q hq hv hlarge
  have out : q ∉ Precut.translatingWindow s := fun hq => (not_le_of_gt hlarge) hq.1
  rw [hq, hv, Set.indicator_of_notMem out, map_zero]

/-- All old labels and carried coordinates on a fixed original frame
share the same external Fourier cut. -/
theorem openingSignal_momentum (floor : 8 ≤ s.1) (z : Slot) (a : Signs)
    (u : Lp x.H.E 2 release) :
    ∀ᵐ q ∂ν, TotalMomentum x s q.2.2 (frameFourier x L.μ R (signal z a u) q) := by
  let : IsProbabilityMeasure L.μ := L.uniform.1
  apply frameFourier_totalMomentum x L.μ R _ (0.02 * r s.1)
  filter_upwards [Measure.ae_ae_of_ae_prod (openingSignal_continued A T exit W hexit B h rows z a u)]
    with g hg
  let K := {y : Space3 | ‖y‖ ≤ r s.1 ^ (1 / 4 : ℝ)}
  have hK : MeasurableSet K := measurableSet_le continuous_norm.measurable measurable_const
  have terms (j : Fin n) :=
    exists_rawBareResponse A T exit hexit C axis W.axis z a j g (old j u) R K hK
      ((openingComponent_momentum B h rows j u).mono fun _ hq hOut => hq (lt_of_not_ge hOut))
  choose v hrestore hsupport using terms
  refine ⟨∑ j, v j, ?_, ?_⟩
  · filter_upwards [hg, Lp.coeFn_fun_finsetSum Finset.univ v, ae_all_iff.mpr hrestore]
      with q hq hsum hv
    rw [hq, hsum, map_sum]
    exact (responseKernel_sum A T exit C axis W.axis g a z q (fun j => old j u q)).symm.trans
      (Finset.sum_congr rfl fun j _ => (hv j).symm)
  · rw [map_sum]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => (R).fourier (v j)),
      ae_all_iff.mpr hsupport] with q hsum hv hlarge
    rw [hsum]
    exact Finset.sum_eq_zero fun j _ => hv j (not_le_of_gt ((precut_radius_le s.1 floor).trans_lt hlarge))

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
