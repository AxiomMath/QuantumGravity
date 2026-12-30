import QG.Scalar.Laboratory.Dials.DialPacketCore
import QG.Scalar.Laboratory.Dials.LabCirclePulse
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Ordinary amplitudes orthogonal to both clock copies act on the spectator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing Canonical.InstalledSupply QG.Scalar.Microscopic
open private visitRemainderSubmodule from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {c : Constants} {x : Realized c} {w : Field x} {r : ℕ} {κ : Type}

private theorem dialRemainder_closed (S : Sectors x.H) (e : κ → Amp) :
    IsClosed (dialOrthogonalCoherentSpan S e : Set x.H.E) :=
  Submodule.isClosed_topologicalClosure _

private theorem dialRemainder_displacement (S : Sectors x.H) (e : κ → Amp)
    {f : Amp} (hf : Amplitude f) (hOrth : ∀ i, Amplitude (e i) ∧ pairAmp (e i) f = 0)
    {v : x.H.E} (hv : v ∈ dialOrthogonalCoherentSpan S e) :
    S.displacement f v ∈ dialOrthogonalCoherentSpan S e := by
  let Z := dialOrthogonalCoherentSpan S e
  let U := S.displacement f
  let Z' := Z.comap U.toLinearEquiv.toLinearMap
  have hClosed : IsClosed (Z' : Set x.H.E) :=
    (dialRemainder_closed S e).preimage U.continuous
  have hSpan : Submodule.span ℂ (Set.range (fun g : RemainderAmplitude e => S.expVec g.val.val)) ≤ Z' := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change U (S.expVec g.val.val) ∈ Z
    rw [S.ordinary hf g.val.property]
    apply Z.smul_mem
    let p : RemainderAmplitude e :=
      ⟨⟨f + g.val.val, amplitude_add hf g.val.property⟩, fun i => by
        rw [pair_add_right hf g.val.property (hOrth i).1, (hOrth i).2, g.property, add_zero]⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self p))
  have h := closure_minimal hSpan hClosed hv
  exact h

private theorem dialStarProjection_commute {H : Hilbert}
    (Z : Submodule ℂ H.E) [Z.HasOrthogonalProjection] (U : Unitary H H)
    (hU : ∀ v ∈ Z, U v ∈ Z) (hInv : ∀ v ∈ Z, U.symm v ∈ Z) :
    Commute Z.starProjection (unitaryOp U) := by
  apply ContinuousLinearMap.ext
  intro v
  change Z.starProjection (U v) = U (Z.starProjection v)
  apply Z.eq_starProjection_of_mem_orthogonal (hU _ (Z.starProjection_apply_mem v))
  rw [← map_sub]
  apply (Submodule.mem_orthogonal _ _).2
  intro z hz
  rw [show z = U (U.symm z) from (U.apply_symm_apply z).symm, U.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).1 (Z.sub_starProjection_mem_orthogonal v) _
    (hInv z hz)

private theorem dialProjector_eq_starProjection (S : Sectors x.H) (e : κ → Amp)
    {α : Type} (T : Columns x.H (α → ℕ))
    (hZ : range (T.V 0) = (dialOrthogonalCoherentSpan S e : Set x.H.E)) :
    let : CompleteSpace (dialOrthogonalCoherentSpan S e) :=
      (dialRemainder_closed S e).completeSpace_coe
    projector (T.V 0) = (dialOrthogonalCoherentSpan S e).starProjection := by
  let Z := dialOrthogonalCoherentSpan S e
  let : CompleteSpace Z := (dialRemainder_closed S e).completeSpace_coe
  let W := (T.V 0).toContinuousLinearMap
  apply ContinuousLinearMap.ext
  intro v
  change W (W.adjoint v) = Z.starProjection v
  symm
  apply Z.eq_starProjection_of_mem_orthogonal
  · change T.V 0 (W.adjoint v) ∈ (Z : Set x.H.E)
    rw [← hZ]
    exact mem_range_self _
  · apply (Submodule.mem_orthogonal _ _).2
    intro z hz
    change z ∈ (Z : Set x.H.E) at hz
    rw [← hZ] at hz
    obtain ⟨u, rfl⟩ := hz
    change ⟪T.V 0 u, v - T.V 0 (W.adjoint v)⟫_ℂ = 0
    rw [inner_sub_right, (T.V 0).inner_map_map, W.adjoint_inner_right]
    exact sub_self _

/-- Every ordinary displacement orthogonal to both dial copies commutes
with the projection onto the same ladder family's zero-clock column. -/
theorem dialZeroClock_displacement_commutes (S : Sectors x.H) (e : κ → Amp)
    {α : Type} (T : Columns x.H (α → ℕ))
    (hZ : range (T.V 0) = (dialOrthogonalCoherentSpan S e : Set x.H.E))
    {f : Amp} (hf : Amplitude f) (hOrth : ∀ i, Amplitude (e i) ∧ pairAmp (e i) f = 0) :
    Commute (projector (T.V 0)) (unitaryOp (S.displacement f)) := by
  let : CompleteSpace (dialOrthogonalCoherentSpan S e) :=
    (dialRemainder_closed S e).completeSpace_coe
  rw [dialProjector_eq_starProjection S e T hZ]
  apply dialStarProjection_commute
  · intro v hv
    exact dialRemainder_displacement S e hf hOrth hv
  · intro v hv
    rw [S.displacement_symm hf]
    exact dialRemainder_displacement S e (amplitude_neg hf) (fun i =>
      ⟨(hOrth i).1, by rw [← neg_one_smul ℂ f, pair_smul_right, (hOrth i).2, mul_zero]⟩) hv

private theorem dialSpectral_commute_of_reflection (S : Spectrum x.H) (U : ℝ → Unitary x.H x.H)
    (hS : Stone S U) (Z : Submodule ℂ x.H.E) [Z.HasOrthogonalProjection]
    (hQ : ∀ t, Commute Z.starProjection (unitaryOp (U t)))
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute Z.starProjection (S.bounded f) := by
  let R := Z.reflection
  have hR (t : ℝ) (v : x.H.E) : U t (R v) = R (U t v) := by
    have h := DFunLike.congr_fun (hQ t).eq v
    change Z.starProjection (U t v) = U t (Z.starProjection v) at h
    simp only [R, Submodule.reflection_apply, map_sub, map_nsmul, h]
  have hLaw (v : x.H.E) : S.law (R v) = S.law v := by
    exact Fields.stone_law hS hS R hR v
  let D := S.bounded f
  let E := (unitaryOp R.symm).comp (D.comp (unitaryOp R))
  have hE : E = D := by
    suffices hh : E.toLinearMap = D.toLinearMap by
      exact ContinuousLinearMap.ext (fun v => congrArg (fun f : x.H.E →ₗ[ℂ] x.H.E => f v) hh)
    apply (ext_inner_map _ _).mp
    intro v
    change ⟪R.symm (D (R v)), v⟫_ℂ = ⟪D v, v⟫_ℂ
    rw [← R.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    have h : ⟪R v, D (R v)⟫_ℂ = ⟪v, D v⟫_ℂ := by
      change ⟪R v, S.bounded f (R v)⟫_ℂ = ⟪v, S.bounded f v⟫_ℂ
      rw [boundedDiag S hf, boundedDiag S hf, hLaw]
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h
  have hRD (v : x.H.E) : R (D v) = D (R v) := by
    have h : R.symm (D (R v)) = D v := DFunLike.congr_fun hE v
    rw [← h, LinearIsometryEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro v
  change Z.starProjection (D v) = D (Z.starProjection v)
  have hh := hRD v
  simp only [R, Submodule.reflection_apply, map_sub, map_nsmul, sub_left_inj] at hh
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at hh
  exact smul_right_injective x.H.E (by norm_num : (2 : ℂ) ≠ 0) hh

/-- Orthogonality to the same dial amplitudes implies exact commutation
with every bounded Borel clip of the ordinary Stone generator. -/
theorem dialZeroClock_bounded_commutes (S : Sectors x.H) (e : κ → Amp)
    {α : Type} (T : Columns x.H (α → ℕ))
    (hZ : range (T.V 0) = (dialOrthogonalCoherentSpan S e : Set x.H.E))
    {f : Amp} (hf : Amplitude f) (hOrth : ∀ i, Amplitude (e i) ∧ pairAmp (e i) f = 0)
    {X : Spectrum x.H} (hX : Stone X (fun t => S.displacement (t • f)))
    {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    Commute (projector (T.V 0)) (X.bounded g) := by
  let : CompleteSpace (dialOrthogonalCoherentSpan S e) :=
    (dialRemainder_closed S e).completeSpace_coe
  rw [dialProjector_eq_starProjection S e T hZ]
  apply dialSpectral_commute_of_reflection X _ hX _ _ hg
  intro t
  rw [← dialProjector_eq_starProjection S e T hZ]
  exact dialZeroClock_displacement_commutes S e T hZ (amplitude_smul (t : ℂ) hf) (fun i =>
    ⟨(hOrth i).1, by
      change pairAmp (e i) ((t : ℂ) • f) = 0
      rw [pair_smul_right, (hOrth i).2, mul_zero]⟩)

private theorem dialInstalled_zero_range (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (B : Canonical.Timing.DialBank x r) (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i) :
    range (T.V 0) = (dialOrthogonalCoherentSpan S (clockAmp B) : Set x.H.E) := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  have he (i : Clock r) := (clockAmp_valid B i).1
  apply dialLadder_zero_range S T (clockAmp B) he _ _ _ hL
  · intro i j
    have h := clockAmp_pair B i j
    by_cases hij : i = j <;> simpa [hij] using h
  · intro i
    exact Fields.field_ordinary x a S b hx w (amplitude_smul _ (he i))
  · intro i
    exact Fields.field_ordinary x a S b hx w (amplitude_smul _ (he i))

/-- Both working quadrature lines commute with the projection on the
ordinary zero-clock column, for every real line parameter. -/
theorem dialWorking_lines_commute {ι : Type} {A : OscFrame w ι}
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (B : Canonical.Timing.DialBank x r) (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (hOrth : ∀ j i, pairAmp (clockAmp B j) (A.q i) = 0 ∧
      pairAmp (clockAmp B j) (A.p i) = 0) :
    ∀ i (t : ℝ), Commute (projector (T.V 0)) (unitaryOp (S.displacement (t • A.q i))) ∧
      Commute (projector (T.V 0)) (unitaryOp (S.displacement (t • A.p i))) := by
  have hZ := dialInstalled_zero_range a S b hx B T hL
  intro i t
  have line (f : Amp) (hf : Amplitude f) (ho : ∀ j, pairAmp (clockAmp B j) f = 0) :
      Commute (projector (T.V 0)) (unitaryOp (S.displacement (t • f))) := by
    apply dialZeroClock_displacement_commutes S (clockAmp B) T hZ (amplitude_smul (t : ℂ) hf)
    exact fun j => ⟨(clockAmp_valid B j).1, by rw [pair_smul_right, ho j, mul_zero]⟩
  exact ⟨line _ (A.skew.1 i).1 (fun j => (hOrth j i).1),
    line _ (A.skew.1 i).2 (fun j => (hOrth j i).2)⟩

/-- The original clipped working momenta preserve the same clock factor. -/
theorem dialWorking_clips_commute {ι : Type} {A : OscFrame w ι}
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (B : Canonical.Timing.DialBank x r) (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (hOrth : ∀ j i, pairAmp (clockAmp B j) (A.p i) = 0) {M : ℝ} (hM : 0 < M) :
    ∀ i, Commute (projector (T.V 0)) ((w.freeΦ (A.p i)).bounded
      (fun u => (labMomentumClip M u : ℂ))) := by
  have hZ := dialInstalled_zero_range a S b hx B T hL
  have hc : Continuous (fun u => (labMomentumClip M u : ℂ)) :=
    Complex.continuous_ofReal.comp (labMomentumClip_smooth M 0).continuous
  have hs : HasCompactSupport (fun u => (labMomentumClip M u : ℂ)) := by
    refine (labMomentumClip_valid hM).2.1.mono ?_
    intro u hu
    exact fun h => hu (by
      change (labMomentumClip M u : ℂ) = 0
      rw [h, Complex.ofReal_zero])
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  intro i
  exact dialZeroClock_bounded_commutes S (clockAmp B) T hZ (A.skew.1 i).2
    (fun j => ⟨(clockAmp_valid B j).1, hOrth j i⟩)
    (Fields.field_ordinary x a S b hx w (A.skew.1 i).2) ⟨hc.measurable, C, hC⟩

end QG.Scalar.Laboratory
