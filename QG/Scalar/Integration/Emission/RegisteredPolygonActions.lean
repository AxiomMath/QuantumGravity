import QG.Scalar.Integration.Emission.RegisteredPolygonSlots
import QG.Scalar.Integration.Emission.RegisteredSlotActions
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedMomentum
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation

/-! The physical actions on the elementary signed polygon slots. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical Canonical.PolygonView
open QG.Scalar.Binding (vacancyFock_wave_mate)
open QG.Scalar.Microscopic.PhysicalPolygonRead (jacobianWeight orderedWave ordered_sampling chart_pull_ae)
open QG.Scalar.Microscopic.PhysicalPolygonMate (reflect_rows density_reflect_ae factor_reflect_of_density profile_reflect)
open private placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private cutResidual residual_cut placed_cut from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedMomentum
open private mateResidual residual_mate signed_mate signResidual residual_sign placed_sign from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries
open private ChartRotation physicalChart_rotation rotatedResidual residual_rotate placed_rotate from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private shellNeg_preserving reflect_involutive insert_reflect from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Mate

variable {c : Constants} {x : Realized c} {s : ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape} {p : Packed s}

/- The support and ordered-wave arguments of the placed mate proof only use the chart and
its measure. Work with these data before an Opening. -/

private theorem occupied_neg (A : Chart s μ shape) {n : ℕ}
    {k : Shell n} {σ : Spins n} (h : Occupied A c k σ) : Occupied A c (-k) σ := by
  obtain ⟨i, l, a, ha, hTT, hScalar, hClock⟩ := h
  refine ⟨i, l, reflect A.mirror a, (A.reflected _ _ ha).1, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hTT j).1, by
      rw [QG.Scalar.Microscopic.PhysicalPolygonMate.momenta_reflect A ha]
      change c.length • (-k (i j)) = -((A.momenta a).1 j)
      rw [smul_neg, (hTT j).2]⟩
  · cases l with
    | none =>
        change -a.scalar = 0
        rw [hScalar, neg_zero]
    | some l =>
        refine ⟨hScalar.1, ?_⟩
        change c.length • (-k l) = -a.scalar
        rw [smul_neg, hScalar.2]
  · have he : clockParticles c (r s.1) (-k) σ = clockParticles c (r s.1) k σ := by
      unfold clockParticles
      exact Finset.filter_congr (fun j _ => by simp only [Pi.neg_apply, frequency, norm_neg])
    rw [he]
    exact hClock

private theorem wave_mate_ordered [SFinite μ]
    (hJ : ∀ odd, AEMeasurable (jacobianWeight A)
      ((rows μ odd).restrict (A.domain odd))) (u : x.H.E) (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ᵐ k : Shell n ∂volume, ∀ j τ,
        orderedWave odd n (mate x u) (A.momenta (reflect A.mirror a)) (-k) j τ =
        conj (orderedWave odd n u (A.momenta a) k j τ) := by
  have h := ((shellNeg_preserving (16 + scalarCount odd + n)).quasiMeasurePreserving.ae
    (vacancyFock_wave_mate x.F x.θ.boundary.symmetry u (16 + scalarCount odd + n)))
  have h := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae h)
  filter_upwards [chart_pull_ae A (hJ odd) h] with a ha hd
  filter_upwards [ha hd] with k hk j τ
  unfold orderedWave
  rw [insert_reflect A hd]
  exact (congrFun hk (insertSpins odd τ j)).trans (by simp [QG.Boson.mateSector])

private theorem placed_mate [IsProbabilityMeasure μ]
    (hJ : ∀ odd, AEMeasurable (jacobianWeight A)
      ((rows μ odd).restrict (A.domain odd)))
    {M : Shapes A p} {d : Mesh s} {z : ScalarModel.BH.IdleLaw.Slot}
    {e : PartnerFrame.Signs} {j : Fin p.n} {rev : Bool}
    {F : Mat3 × Space3 → x.H.E} {v : x.H.E}
    (hv : EmissionSpace.Placed x A (EmissionSpace.signed M d z e j rev) F v) :
    EmissionSpace.Placed x A (EmissionSpace.signed M d z e j (!rev))
      (mateResidual F) (mate x v) := by
  refine ⟨QG.Scalar.Microscopic.PhysicalPolygonInstalledGram.supported_mate (fun _ _ _ h => by
    simpa only [neg_neg] using occupied_neg A h) hv.1, ?_⟩
  intro odd
  have hWave := ae_all_iff.mpr (wave_mate_ordered hJ v odd)
  have hDen := (ae_restrict_iff' (A.measurableDomain odd)).mp (density_reflect_ae A odd (hJ odd))
  have hRows : ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        A.factor c odd n (reflect A.mirror a) •
          orderedWave odd n (mate x v) (A.momenta (reflect A.mirror a)) (-k) σ τ =
        A.profile odd (reflect A.mirror a) τ •
          (EmissionSpace.signed M d z e j (!rev) (reflect A.mirror a).energy (reflect A.mirror a).shape *
            x.F.wave n (mateResidual F ((reflect A.mirror a).frame, (reflect A.mirror a).momentum)) (-k) σ) := by
    filter_upwards [hv.2 odd, hWave, hDen] with a hSource hWave hDen hd n
    have hRes := (shellNeg_preserving n).quasiMeasurePreserving.ae
      (vacancyFock_wave_mate x.F x.θ.boundary.symmetry (F (a.frame, a.momentum)) n)
    filter_upwards [hSource hd n, hWave n hd, hRes] with k hs hw hr σ τ
    have hres : x.F.wave n (mateResidual F ((reflect A.mirror a).frame, (reflect A.mirror a).momentum))
        (-k) σ = conj (x.F.wave n (F (a.frame, a.momentum)) k σ) := by
      simpa only [mateResidual, reflect, Row.frame, Row.momentum, neg_neg, QG.Boson.mateSector, mate]
        using congrFun hr σ
    rw [factor_reflect_of_density A hd (hDen hd), profile_reflect A hd, hw σ τ, hres]
    change _ = A.profile odd a τ •
      (EmissionSpace.signed M d z e j (!rev) a.energy (A.mirror a.shape) *
        conj (x.F.wave n (F (a.frame, a.momentum)) k σ))
    rw [signed_mate]
    simpa only [Complex.real_smul, map_mul, Complex.conj_ofReal, orderedWave] using congrArg conj (hs σ τ)
  have hRows := (ae_restrict_iff' (A.measurableDomain odd)).mpr hRows
  have hRows := (ae_restrict_iff' (A.measurableDomain odd)).mp
    ((reflect_rows A odd).quasiMeasurePreserving.ae hRows)
  filter_upwards [hRows] with a ha hd n
  have hk := (shellNeg_preserving n).quasiMeasurePreserving.ae (ha hd n)
  simpa only [reflect_involutive A a, neg_neg, orderedWave] using hk

end Mate

variable {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
  (D : RawCopies x IZ C₀ N)

/-- Measurable spatial momentum cuts preserve each signed slot and commute with its copy. -/
theorem slots_momentum (U : Set Space3) (hU : MeasurableSet U) :
    slot_action IZ D.slots (x.F.charge.P (Prod.snd ⁻¹' U)) := by
  rintro d j v ⟨q, hq, F, hF, z, i, rev, hv⟩
  have hR := residual_cut hU hF
  have hP := placed_cut (D.ordered q) hU hv
  refine ⟨⟨q, hq, cutResidual U F, hR, z, i, rev, hP⟩, ?_⟩
  exact placed_unique (D.ordered q) ((D.copies q).step _ hR d z i.1 i.2 rev _ hP)
    (placed_cut (D.ordered q) hU ((D.copies q).step F hF d z i.1 i.2 rev v hv))

/-- The scalar sign preserves each signed slot and commutes with its copy. -/
theorem slots_sign : slot_action IZ D.slots x.θ.boundary.symmetry.sign := by
  rintro d j v ⟨q, hq, F, hF, z, i, rev, hv⟩
  have hR := residual_sign i.1.2 hF
  have hP := placed_sign (D.ordered q) hv
  refine ⟨⟨q, hq, signResidual i.1.2 F, hR, z, i, rev, hP⟩, ?_⟩
  exact placed_unique (D.ordered q) ((D.copies q).step _ hR d z i.1 i.2 rev _ hP)
    (placed_sign (D.ordered q) ((D.copies q).step F hF d z i.1 i.2 rev v hv))

/-- The Fock mate reverses the signed slot's orientation and commutes with its copy. -/
theorem slots_mate : slot_action IZ D.slots x.θ.boundary.symmetry.mate := by
  rintro d j v ⟨q, hq, F, hF, z, i, rev, hv⟩
  let : IsProbabilityMeasure (D.μ q) := (D.uniform q).1
  have hR := residual_mate hF
  have hP := placed_mate (D.ordered q).jacobianMeasurable hv
  refine ⟨⟨q, hq, mateResidual F, hR, z, i, !rev, hP⟩, ?_⟩
  exact placed_unique (D.ordered q) ((D.copies q).step _ hR d z i.1 i.2 (!rev) _ hP)
    (placed_mate (D.ordered q).jacobianMeasurable ((D.copies q).step F hF d z i.1 i.2 rev v hv))

/-- Rest-frame rotations preserve each signed slot and commute with its copy. -/
theorem slots_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    slot_action IZ D.slots (x.F.boost L) := by
  rintro d j v ⟨q, hq, F, hF, z, i, rev, hv⟩
  have hA : ChartRotation (D.chart q) := by
    obtain ⟨ι, hι, P, a, hw, hChart⟩ := D.physical q
    let : Countable ι := hι
    rw [hChart]
    exact physicalChart_rotation P a hw (D.uniform q)
  have hR := residual_rotate (D.uniform q) L hL hF
  have hP := placed_rotate hA (D.uniform q) (D.ordered q) L hL hv
  refine ⟨⟨q, hq, rotatedResidual L hL F, hR, z, i, rev, hP⟩, ?_⟩
  exact placed_unique (D.ordered q) ((D.copies q).step _ hR d z i.1 i.2 rev _ hP)
    (placed_rotate hA (D.uniform q) (D.ordered q) L hL
      ((D.copies q).step F hF d z i.1 i.2 rev v hv))

end QG.Scalar.Integration.RegisteredEmission.RawCopies
