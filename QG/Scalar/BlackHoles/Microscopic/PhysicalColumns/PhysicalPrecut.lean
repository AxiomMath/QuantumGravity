import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBandFock
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedOldSeparation

/-! The selected age guard, original translating Fourier mask and the
three commuting old-fibre projections on the actual Fock space. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson
open QG.Canonical.Precut
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPrecut

open PhysicalOldBand (oldBand bandProjection expBand keep keepRange keepOrthogonal
  energy_commutes number_commutes)

variable {c : Constants} (x : Realized c) (H : Null.Harmonics)
  (s : IdleLaw.Setting) (price : ℝ) (L : Finset Multiplet)

private theorem energyEvent_measurable :
    MeasurableSet {E : ℝ | |E / c.mass - price| ≤ (r s.1) ^ (1 / 4 : ℝ)} :=
  measurableSet_le ((continuous_id.div_const _).sub continuous_const).abs.measurable
    measurable_const

private theorem event_project {K : Hilbert} (A : Spectrum K) {B : Set ℝ}
    (hB : MeasurableSet B) : Body.project (A.P B) :=
  ⟨A.symm _ hB, (A.inter _ _ hB hB).symm.trans (congrArg A.P (inter_self _))⟩

private theorem project_mul {K : Hilbert} {P Q : Op K}
    (hP : Body.project P) (hQ : Body.project Q) (h : Commute P Q) : Body.project (P * Q) := by
  refine ⟨?_, IsIdempotentElem.mul_of_commute h hP.2 hQ.2⟩
  rw [isSelfAdjoint_iff, star_mul, hP.1.star_eq, hQ.1.star_eq, h.eq]

theorem numberProjection : Body.project (numberCut x s) :=
  event_project x.F.number measurableSet_Icc

theorem energyProjection : Body.project (energyCut x s price) :=
  event_project x.F.energy (energyEvent_measurable s price)

private theorem energy_number_commutes {E N : Set ℝ} (hE : MeasurableSet E) (hN : MeasurableSet N) :
    Commute (x.F.energy.P E) (x.F.number.P N) := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  rw [x.F.totalEnergy E hE]
  filter_upwards [x.F.particles (Prod.fst ⁻¹' E) (measurable_fst hE) n (x.F.number.P N v),
    x.F.particles (Prod.fst ⁻¹' E) (measurable_fst hE) n v,
    x.F.count N hN n (x.F.charge.P (Prod.fst ⁻¹' E) v), x.F.count N hN n v]
    with k hEN hEv hNE hNv
  change x.F.wave n (x.F.charge.P (Prod.fst ⁻¹' E) (x.F.number.P N v)) k =
    x.F.wave n (x.F.number.P N (x.F.charge.P (Prod.fst ⁻¹' E) v)) k
  rw [hEN, hNE, hEv, hNv]
  split_ifs <;> rfl

theorem fibreProjection : Body.project (energyCut x s price * numberCut x s * oldBand x H s L) := by
  have hE := energyEvent_measurable (c := c) s price
  have hN : MeasurableSet (Icc 0 (r s.1 ^ (17 / 8 : ℝ))) := measurableSet_Icc
  have hEN : Commute (energyCut x s price) (numberCut x s) := energy_number_commutes x hE hN
  have hEO : Commute (energyCut x s price) (oldBand x H s L) := (energy_commutes x H s L hE).symm
  have hNO : Commute (numberCut x s) (oldBand x H s L) := (number_commutes x H s L hN).symm
  exact project_mul (project_mul (energyProjection x s price) (numberProjection x s) hEN)
    (bandProjection x H s L) (hEO.mul_left hNO)

/-- Construct the canonical precut with the actual recoil transform and
the exact angular and frequency tests at the given setting. -/
def data {radial : ℝ → ℝ} {h : ℝ} (guard : ageing s h radial) : Data x H s radial price L where
  guardSmooth := guard.1
  guardBounds := guard.2.1
  fourier := (RecoilTransform.canonical x.H).fourier
  kernel := RecoilTransform.precut_kernel x.H
  keep := keep c H s L
  keepRange _ := keepRange c H s L
  keepOrthogonal _ hf _ _ := keepOrthogonal c H s L hf
  oldBand := oldBand x H s L
  bandProjection := bandProjection x H s L
  expBand _ := expBand x H s L
  fibreProjection := fibreProjection x H s price L

section Opening

variable {x}
variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}

/-- This uses the selected opening's very guard, stopped price, and
original old multiplet list, with no extra hypothesis on the opening. -/
def openingData (P : QG.Canonical.BH.IdleLaw.Opening B s) :
    Data x B.H s P.radial (QG.Canonical.BH.IdleLaw.stopped B s) (B.designs.design s.2.1).list :=
  data x B.H s _ _ P.guard

/-- On the original plateau separation, the selected precut maps into
the zero-clock fibre almost everywhere in the recoil measure. -/
theorem openingData_clockFree (P : QG.Canonical.BH.IdleLaw.Opening B s) (v : Space x.H)
    (hband : ∀ t ∈ oldFrequency s, t < r s.1 ^ (54 / 100 : ℝ)) :
    ∀ᵐ q ∂(volume : Measure Four),
      PhysicalPolygonResidualSupport.ClockFree x s ((openingData P).apply v q) :=
  PhysicalOrderedOldSeparation.precut_clockFree (openingData P) hband v

end Opening
end QG.Scalar.Microscopic.PhysicalPrecut
