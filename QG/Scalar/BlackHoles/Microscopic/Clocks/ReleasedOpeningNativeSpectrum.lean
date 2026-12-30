import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningSpectrum
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreActions

/-! The signed native release carries its literal key–age resolution.
The unused orthogonal complement has the same-dyad inactive label. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.OpeningInactiveStore

open ClockAnalysisDilation (ClockLabel coefficientSpectral)
open ReleasedClockResolution
open QG.Scalar.Binding.RowMate (mateOp)
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private mateConjugate mateConjugate_apply mateConjugate_adj mate_twice
  signed_apart signed_apart'
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

local notation "M" => mateOp x.θ.boundary.symmetry
local notation "Q" => signedReleasedProject a hj
local notation "P₊" => signedLateProjection B true j
local notation "P₋" => signedLateProjection B false j
local notation "pos" => physicalNativeKeyCut a hj

private theorem pos_supported {U : Set ClockLabel} (hU : MeasurableSet U) :
    P₊ * pos hU = pos hU := by
  ext v
  rw [mul_apply_eq_comp, physicalNativeKeyCut_apply, physicalReleased_positive]

private theorem neg_supported {U : Set ClockLabel} (hU : MeasurableSet U) :
    P₋ * mateConjugate (pos hU) = mateConjugate (pos hU) := by
  ext v
  simp only [mul_apply_eq_comp, mateConjugate_apply]
  exact (PhysicalClockResolution.mate_positive B j (pos hU (M v))).symm.trans
    (congrArg M (DFunLike.congr_fun (pos_supported (a := a) (hj := hj) hU) (M v)))

private theorem pos_star {U : Set ClockLabel} (hU : MeasurableSet U) :
    IsSelfAdjoint (pos hU) :=
  (physicalNativeKeyCut_project hU).1

private theorem neg_star {U : Set ClockLabel} (hU : MeasurableSet U) :
    IsSelfAdjoint (mateConjugate (pos hU)) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  rw [mateConjugate_adj, (pos_star (a := a) (hj := hj) hU).adjoint_eq]

private theorem pos_absorbed {U : Set ClockLabel} (hU : MeasurableSet U) :
    pos hU * P₊ = pos hU := by
  have h := congrArg star (pos_supported (a := a) (hj := hj) hU)
  simpa only [star_mul, (pos_star hU).star_eq, (signedLateProjection_project B true j).1.star_eq] using h

private theorem neg_absorbed {U : Set ClockLabel} (hU : MeasurableSet U) :
    mateConjugate (pos hU) * P₋ = mateConjugate (pos hU) := by
  have h := congrArg star (neg_supported (a := a) (hj := hj) hU)
  simpa only [star_mul, (neg_star hU).star_eq, (signedLateProjection_project B false j).1.star_eq] using h

private theorem pos_neg {U V : Set ClockLabel} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    pos hU * mateConjugate (pos hV) = 0 := by
  calc
    _ = (pos hU * P₊) * (P₋ * mateConjugate (pos hV)) := by rw [pos_absorbed, neg_supported]
    _ = 0 := by rw [mul_assoc, ← mul_assoc P₊, signed_apart', zero_mul, mul_zero]

private theorem neg_pos {U V : Set ClockLabel} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    mateConjugate (pos hU) * pos hV = 0 := by
  have h := congrArg star (pos_neg (a := a) (hj := hj) hV hU)
  simpa only [star_mul, (pos_star hV).star_eq, (neg_star hU).star_eq, star_zero] using h

private theorem pos_inter {U V : Set ClockLabel} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    pos (hU.inter hV) = pos hU * pos hV := by
  ext v
  simp only [mul_apply_eq_comp, physicalNativeKeyCut_apply, ambientNativeLateRead_released]
  congr 1
  apply Subtype.ext
  apply Lp.ext
  let g := (ambientNativeLateRead a hj v).val
  change nativeMask a j (hU.inter hV) g =ᵐ[_] nativeMask a j hU (nativeMask a j hV g)
  filter_upwards [nativeMask_ae a j (hU.inter hV) g, nativeMask_ae a j hV g,
    nativeMask_ae a j hU (nativeMask a j hV g)] with p huv hv hu
  by_cases h₁ : nativeLabel p ∈ U <;> by_cases h₂ : nativeLabel p ∈ V <;>
    simp [huv, hu, hv, h₁, h₂]

private theorem mateConjugate_mul (S T : Op x.H) :
    mateConjugate (S * T) = mateConjugate S * mateConjugate T := by
  ext v
  simp only [mateConjugate_apply, mul_apply_eq_comp, mate_twice]

private def liveCut {U : Set ClockLabel} (hU : MeasurableSet U) : Op x.H :=
  pos hU + mateConjugate (pos hU)

private theorem liveCut_inter {U V : Set ClockLabel} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    liveCut (a := a) (hj := hj) (hU.inter hV) =
      liveCut (a := a) (hj := hj) hU * liveCut (a := a) (hj := hj) hV := by
  unfold liveCut
  rw [pos_inter (a := a) (hj := hj) hU hV, mateConjugate_mul]
  simp only [add_mul, mul_add, pos_neg, neg_pos, add_zero, zero_add]

private theorem positive_liveCut {U : Set ClockLabel} (hU : MeasurableSet U) :
    Commute P₊ (liveCut (a := a) (hj := hj) hU) := by
  have hp : Commute P₊ (pos hU) :=
    (pos_supported (a := a) (hj := hj) hU).trans (pos_absorbed hU).symm
  have hn : Commute P₊ (mateConjugate (pos hU)) := by
    show P₊ * mateConjugate (pos hU) = mateConjugate (pos hU) * P₊
    calc
      _ = P₊ * (P₋ * mateConjugate (pos hU)) := by rw [neg_supported]
      _ = 0 := by rw [← mul_assoc, signed_apart', zero_mul]
      _ = (mateConjugate (pos hU) * P₋) * P₊ := by rw [mul_assoc, signed_apart, mul_zero]
      _ = _ := by rw [neg_absorbed]
  exact hp.add_right hn

private def events : Events x.H ClockLabel where
  P U := if hU : MeasurableSet U then
    liveCut (a := a) (hj := hj) hU + if inactiveLabel j ∈ U then 1 - Q else 0
    else 0
  unit := by
    simp only [dite_eq_left MeasurableSet.univ, mem_univ, ite_true]
    change Q + (1 - Q) = 1
    abel
  symm U hU := by
    simp only [dite_eq_left hU]
    have hLive : IsSelfAdjoint (liveCut (a := a) (hj := hj) hU) :=
      (pos_star hU).add (neg_star hU)
    split
    · exact hLive.add (signedReleasedProject_star (a := a) (hj := hj)).one_sub.isSelfAdjoint
    · exact hLive.add (by simp)
  inter U V hU hV := by
    simp only [dite_eq_left hU, dite_eq_left hV, dite_eq_left (hU.inter hV)]
    let A := liveCut (a := a) (hj := hj) hU
    let D := liveCut (a := a) (hj := hj) hV
    have hright : A * (1 - Q) = 0 := by
      rw [mul_sub, mul_one]
      apply sub_eq_zero.mpr
      change liveCut (a := a) (hj := hj) hU =
        liveCut (a := a) (hj := hj) hU * liveCut (a := a) (hj := hj) MeasurableSet.univ
      rw [← liveCut_inter (a := a) (hj := hj) hU MeasurableSet.univ]
      congr 1
      exact (inter_univ U).symm
    have hleft : (1 - Q) * D = 0 := by
      rw [sub_mul, one_mul]
      apply sub_eq_zero.mpr
      change liveCut (a := a) (hj := hj) hV =
        liveCut (a := a) (hj := hj) MeasurableSet.univ * liveCut (a := a) (hj := hj) hV
      rw [← liveCut_inter (a := a) (hj := hj) MeasurableSet.univ hV]
      congr 1
      exact (univ_inter V).symm
    have hcompl : (1 - Q) * (1 - Q) = 1 - Q :=
      (signedReleasedProject_star (a := a) (hj := hj)).one_sub.isIdempotentElem.eq
    rw [liveCut_inter (a := a) (hj := hj) hU hV]
    have hMem : (inactiveLabel j ∈ U ∩ V) ↔
        (inactiveLabel j ∈ U ∧ inactiveLabel j ∈ V) := Iff.rfl
    by_cases hu : inactiveLabel j ∈ U <;> by_cases hv : inactiveLabel j ∈ V
    · simp only [hMem, hu, hv, and_self, ite_true, add_mul, mul_add, hright, hleft,
          hcompl, add_zero, zero_add, A, D] at *
    · simp only [hMem, hu, hv, and_false, ite_true, ite_false, add_zero, add_mul, hleft, A, D] at *
    · simp only [hMem, hu, hv, false_and, ite_true, ite_false, add_zero, mul_add, hright, A, D] at *
    · simp only [hMem, hu, hv, and_self, ite_false, add_zero]

private theorem events_apply {U : Set ClockLabel} (hU : MeasurableSet U) (v : x.H.E) :
    (events (a := a) (hj := hj)).P U v =
      pos hU v + M (pos hU (M v)) + if inactiveLabel j ∈ U then v - Q v else 0 := by
  change (if hu : MeasurableSet U then liveCut (a := a) (hj := hj) hu +
    (if inactiveLabel j ∈ U then 1 - Q else 0) else 0) v = _
  rw [dite_eq_left hU, add_apply, liveCut, add_apply, mateConjugate_apply]
  split <;> simp

variable [SFinite (a.released.placement (r j)).labelMeasure]

private theorem pos_hasSum (D : ℕ → Set ClockLabel) (hD : ∀ n, MeasurableSet (D n))
    (hApart : Pairwise fun n m => Disjoint (D n) (D m)) (v : x.H.E) :
    HasSum (fun n => pos (hD n) v) (pos (MeasurableSet.iUnion hD) v) := by
  let _ : MeasurableSpace.CountablyGenerated Front.Fine := by
    let _ : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
    let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
      MeasurableSpace.instCountablyGeneratedProd
    exact MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated (ℝ × Space3) :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated (Front.Fine × (ℝ × Space3)) :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : MeasurableSpace x.H.E := borel _
  let _ : BorelSpace x.H.E := ⟨rfl⟩
  let _ : SecondCountableTopology (Native a j) := by
    unfold Native
    infer_instance
  let K : Hilbert := { E := Native a j }
  obtain ⟨S, hRead, _⟩ := coefficientSpectral (H := x.H) (K := K)
    (LinearIsometryEquiv.refl ℂ K.E)
    nativeLabel nativeLabel_measurable
  let g := (ambientNativeLateRead a hj v).val
  have hMask {U : Set ClockLabel} (hU : MeasurableSet U) :
      S.P U g = nativeMask a j hU g :=
    Lp.ext ((hRead U hU g).trans (nativeMask_ae a j hU g).symm)
  let T := (lateIso B.clock j).toContinuousLinearMap.comp (lateRead a hj).adjoint
  have h := (S.add D hD hApart g).mapL T
  convert h using 1
  · funext n
    rw [hMask (hD n)]
    rfl
  · rw [hMask (MeasurableSet.iUnion hD)]
    rfl

private theorem events_hasSum (D : ℕ → Set ClockLabel) (hD : ∀ n, MeasurableSet (D n))
    (hApart : Pairwise fun n m => Disjoint (D n) (D m)) (v : x.H.E) :
    HasSum (fun n => (events (a := a) (hj := hj)).P (D n) v)
      ((events (a := a) (hj := hj)).P (⋃ n, D n) v) := by
  have hAtom : HasSum (fun n => if inactiveLabel j ∈ D n then v - Q v else 0)
      (if inactiveLabel j ∈ ⋃ n, D n then v - Q v else 0) := by
    by_cases hu : inactiveLabel j ∈ ⋃ n, D n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
      rw [ite_eq_left hu]
      have hSingle : HasSum (fun m => if inactiveLabel j ∈ D m then v - Q v else 0)
          (if inactiveLabel j ∈ D n then v - Q v else 0) := by
        apply hasSum_single n
        intro m hmn
        exact ite_eq_right (fun hm => (Set.disjoint_left.mp (hApart hmn)) hm hn)
      simpa only [ite_eq_left hn] using hSingle
    · have hz (n : ℕ) : inactiveLabel j ∉ D n := fun hn => hu (mem_iUnion.mpr ⟨n, hn⟩)
      simpa only [ite_eq_right hu, ite_eq_right (hz _)] using
        (hasSum_zero : HasSum (fun _ : ℕ => (0 : x.H.E)) 0)
  have hMate := (pos_hasSum (a := a) (hj := hj) D hD hApart (M v)).map (mateOp x.θ.boundary.symmetry).toLinearMap.toAddMonoidHom
    (mateOp x.θ.boundary.symmetry).continuous
  change HasSum (fun n => M (pos (hD n) (M v)))
    (M (pos (MeasurableSet.iUnion hD) (M v))) at hMate
  simpa only [events_apply (hD _), events_apply (MeasurableSet.iUnion hD)] using
    ((pos_hasSum (a := a) (hj := hj) D hD hApart v).add hMate).add hAtom

omit [SFinite (a.released.placement (r j)).labelMeasure] in
private theorem events_empty : (events (a := a) (hj := hj)).P ∅ = 0 := by
  have hz (v : x.H.E) : pos MeasurableSet.empty v = 0 := by
    rw [physicalNativeKeyCut_apply]
    have h : lateMask MeasurableSet.empty (ambientNativeLateRead a hj v) = 0 := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [nativeMask_ae a j MeasurableSet.empty (ambientNativeLateRead a hj v).val,
        Lp.coeFn_zero (E := x.H.E) (p := 2)
          (μ := QG.Canonical.IncidentCalibration.TerminalDecoder.sectionMeasure a (r j))]
        with p hp hq
      change nativeMask a j MeasurableSet.empty (ambientNativeLateRead a hj v).val p =
        (0 : Native a j) p
      rw [hp, hq, preimage_empty, indicator_empty, Pi.zero_apply]
    rw [h]
    exact nativePhysicalEmbedding.map_zero
  ext v
  rw [events_apply MeasurableSet.empty, hz, hz, map_zero, ite_eq_right (notMem_empty _),
    zero_add, add_zero, zero_apply]

/-- The projection-valued measure acts on both native signs and assigns
the physical unused part a single inactive setting on the same dyad. -/
def nativeOpeningSpectral : Spectral x.H ClockLabel := by
  let E := events (a := a) (hj := hj)
  let hAdd := events_hasSum (a := a) (hj := hj)
  let law := fun v => (scalarLaw E events_empty hAdd v).choose
  exact PVM.spectral ⟨E, hAdd, law, fun v => (scalarLaw E events_empty hAdd v).choose_spec.1,
    fun v => (scalarLaw E events_empty hAdd v).choose_spec.2⟩

theorem nativeOpeningSpectral_apply {U : Set ClockLabel} (hU : MeasurableSet U) (v : x.H.E) :
    (nativeOpeningSpectral (a := a) (hj := hj)).P U v =
      pos hU v + M (pos hU (M v)) + if inactiveLabel j ∈ U then v - Q v else 0 :=
  events_apply hU v

omit [SFinite (a.released.placement (r j)).labelMeasure] in
private theorem pos_dyad_compl (v : x.H.E) :
    pos ((measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const
      (g := fun _ : ClockLabel => j)).compl) v = 0 := by
  let g := ambientNativeLateRead a hj v
  let U : Set ClockLabel := {s | s.1.1 ≠ j}
  have hU : MeasurableSet U := (measurableSet_eq_fun
    (measurable_fst.comp measurable_fst) measurable_const).compl
  change pos hU v = 0
  rw [physicalNativeKeyCut_apply]
  have hzero : lateMask hU g = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [nativeMask_ae a j hU g.val, nativeLate_dyad g,
      Lp.coeFn_zero (E := x.H.E) (p := 2)
        (μ := QG.Canonical.IncidentCalibration.TerminalDecoder.sectionMeasure a (r j))]
      with p hp hd h0
    change nativeMask a j hU g.val p = (0 : Native a j) p
    rw [hp, h0]
    by_cases h : p ∈ nativeLabel ⁻¹' U
    · exact (indicator_of_mem h _).trans (hd (show p.1.1.1 ≠ j from h))
    · exact indicator_of_notMem h _
  rw [hzero]
  exact nativePhysicalEmbedding.map_zero

/-- The opening read is constructed directly on the original completed
release. Its unused labels have zero activation and need no all-key fill. -/
def nativeReleasedRead : ReleasedRead a hj where
  spectral := nativeOpeningSpectral (a := a) (hj := hj)
  masks U hU g := by
    rw [nativeOpeningSpectral_apply hU, signedReleasedProject_onReleased, sub_self,
      physicalNativeKeyCut_apply, ambientNativeLateRead_released]
    have hn : mateConjugate (pos hU) (physicalReleased g) = 0 := by
      rw [← neg_absorbed (a := a) (hj := hj) hU, mul_apply_eq_comp]
      have hh := congrArg (fun T : Op x.H => T (physicalReleased g)) (signed_apart (B := B) (j := j))
      simp only [mul_apply_eq_comp, physicalReleased_positive, zero_apply] at hh
      rw [hh, map_zero]
    change M (pos hU (M (physicalReleased g))) = 0 at hn
    rw [hn, add_zero]
    split <;> rw [add_zero]
  mate U hU v := by
    change (nativeOpeningSpectral (a := a) (hj := hj)).P U (M v) =
      M ((nativeOpeningSpectral (a := a) (hj := hj)).P U v)
    rw [nativeOpeningSpectral_apply hU, nativeOpeningSpectral_apply hU,
      mate_twice, map_add, map_add, mate_twice]
    have hm : Q (M v) = M (Q v) := signedReleasedProject_mate v
    rw [hm]
    by_cases h : inactiveLabel j ∈ U
    · rw [ite_eq_left h, ite_eq_left h, map_sub, add_comm (pos hU (M v))]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, add_comm (pos hU (M v))]
  positive U hU := by
    change Commute P₊ (if hu : MeasurableSet U then liveCut (a := a) (hj := hj) hu +
      (if inactiveLabel j ∈ U then 1 - Q else 0) else 0)
    rw [dite_eq_left hU]
    have hQ : Commute P₊ Q := positive_liveCut (a := a) (hj := hj) MeasurableSet.univ
    apply (positive_liveCut (a := a) (hj := hj) hU).add_right
    split
    · exact (Commute.one_right _).sub_right hQ
    · exact Commute.zero_right _
  dyad v := by
    let U : Set ClockLabel := {s | s.1.1 ≠ j}
    have hU : MeasurableSet U := (measurableSet_eq_fun
      (measurable_fst.comp measurable_fst) measurable_const).compl
    apply ae_iff.mpr
    apply (lawZero (nativeOpeningSpectral (a := a) (hj := hj)) hU v).mpr
    rw [nativeOpeningSpectral_apply hU, pos_dyad_compl, pos_dyad_compl, map_zero,
      zero_add, ite_eq_right (by simp [U, inactiveLabel]), add_zero]

end QG.Scalar.Microscopic.OpeningInactiveStore
