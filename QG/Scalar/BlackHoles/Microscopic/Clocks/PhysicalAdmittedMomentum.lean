import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryInsertionMomentum
import QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

/-! The ordinary momentum events on the admitted polygon-copy chain. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live Table)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalAdmittedMomentum

set_option autoImplicit false

open QG.Scalar.Binding
open PhysicalPolygonRead (OrderedCoordinates ordered_sampling chart_pull_ae)
open PhysicalAllowedSamples (inserted_momentum)
open PhysicalStationaryInsertionMomentum (residualEvent residualEvent_measurable)
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum
open private jointEvent_empty jointEvent_compl from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

/-- A measurable family of sections of one spectral event acts measurably
on an almost-everywhere strongly measurable family of vectors. -/
private theorem spectralSection_measurable {H : Hilbert} {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (S : Spectral H Y) {μ : Measure X} {v : X → H.E}
    (hv : AEStronglyMeasurable v μ) {D : Set (X × Y)} (hD : MeasurableSet D) :
    AEStronglyMeasurable (fun q => S.P (Prod.mk q ⁻¹' D) (v q)) μ := by
  induction D, hD using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    simpa only [preimage_empty, jointEvent_empty, zero_apply] using
      (aestronglyMeasurable_const (b := (0 : H.E)) (μ := μ))
  | basic D hD =>
    obtain ⟨U, hU, V, _, rfl⟩ := hD
    have h (q : X) : S.P (Prod.mk q ⁻¹' (U ×ˢ V)) (v q) =
        U.indicator (fun p => S.P V (v p)) q := by
      rw [Set.mk_preimage_prod_right_eq_if]
      by_cases hq : q ∈ U
      · rw [ite_eq_left hq, indicator_of_mem hq]
      · rw [ite_eq_right hq, jointEvent_empty, zero_apply, indicator_of_notMem hq]
    simpa only [h] using (((S.P V).continuous.comp_aestronglyMeasurable hv).indicator hU)
  | compl D hD ih =>
    have h (q : X) : S.P (Prod.mk q ⁻¹' Dᶜ) (v q) =
        v q - S.P (Prod.mk q ⁻¹' D) (v q) := by
      rw [preimage_compl, jointEvent_compl S (measurable_prodMk_left hD),
        sub_apply, one_apply_eq_self]
    simp_rw [h]
    exact hv.sub ih
  | iUnion D hdisj hD ih =>
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
      (f := fun I q => ∑ n ∈ I, S.P (Prod.mk q ⁻¹' D n) (v q))
    · intro I
      have he : (∑ n ∈ I, fun q => S.P (Prod.mk q ⁻¹' D n) (v q)) =
          (fun q => ∑ n ∈ I, S.P (Prod.mk q ⁻¹' D n) (v q)) := by
        funext q
        rw [Finset.sum_apply]
      rw [← he]
      exact Finset.aestronglyMeasurable_sum I fun n _ => ih n
    · apply ae_of_all
      intro q
      rw [preimage_iUnion]
      exact S.add (fun n => Prod.mk q ⁻¹' D n) (fun n => measurable_prodMk_left (hD n))
        (hdisj.mono fun _ _ => Disjoint.preimage _) (v q)

variable {c : Constants} {x : Realized c} {b : Radius} {s : ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
  {price : Body.Calibration b} {initial : ℕ} {energy τ C : ℝ}

private def cutResidual (U : Set Space3) (F : Mat3 × Space3 → x.H.E) :
    Mat3 × Space3 → x.H.E :=
  fun q => RowMomentum.cut x (residualEvent c U q.2) (F q)

private theorem cutResidual_memLp {U : Set Space3} (hU : MeasurableSet U)
    {F : Mat3 × Space3 → x.H.E} (hF : MemLp F 2 (μ.prod volume)) :
    MemLp (cutResidual U F) 2 (μ.prod volume) := by
  let D : Set ((Mat3 × Space3) × Space3) :=
    (fun q => (c.hbar / c.length) • (q.1.2 + q.2)) ⁻¹' U
  have hD : MeasurableSet D := hU.preimage (by fun_prop)
  have hm := spectralSection_measurable (momentumSpectral x) hF.aestronglyMeasurable hD
  refine hF.of_le hm ?_
  apply ae_of_all
  intro q
  let Q := RowMomentum.cut x (residualEvent c U q.2)
  have hQ : ‖Q‖ ≤ 1 :=
    IsStarProjection.norm_le Q (RowMomentum.cut_projection x (residualEvent_measurable hU q.2))
  change ‖Q (F q)‖ ≤ ‖F q‖
  exact Q.le_of_opNorm_le hQ _ |>.trans_eq (one_mul _)

private theorem supported_cut {U : Set Space3} (hU : MeasurableSet U) {v : x.H.E}
    {P : ∀ n, Shell n → Spins n → Prop} (hv : BodyPlacement.Supported x v P) :
    BodyPlacement.Supported x (RowMomentum.cut x U v) P := by
  intro n
  filter_upwards [hv n, RowMomentum.cut_wave x hU n v] with k hk hw σ hn
  apply hk σ
  intro hz
  apply hn
  rw [hw]
  split_ifs
  · exact hz
  · rfl

private theorem residual_cut {U : Set Space3} (hU : MeasurableSet U)
    {F : Mat3 × Space3 → x.H.E} (hF : EmissionSpace.Residual x price s μ initial energy τ C F) :
    EmissionSpace.Residual x price s μ initial energy τ C (cutResidual U F) :=
  ⟨cutResidual_memLp hU hF.1, hF.2.mono fun q hq =>
    supported_cut (residualEvent_measurable hU q.2) hq⟩

private theorem placed_cut (chart : OrderedCoordinates (c := c) (x := x) A)
    {U : Set Space3} (hU : MeasurableSet U) {radial : ℝ → Shape41 → ℂ}
    {F : Mat3 × Space3 → x.H.E} {v : x.H.E} (hv : EmissionSpace.Placed x A radial F v) :
    EmissionSpace.Placed x A radial (cutResidual U F) (x.F.charge.P (Prod.snd ⁻¹' U) v) := by
  let V : Set Space3 := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U
  have hV : MeasurableSet V := (measurable_const_smul (c.hbar / c.length)) hU
  rw [← BindingFirstCopies.momentum_cut_eq x U]
  refine ⟨supported_cut hV hv.1, ?_⟩
  intro odd
  have hc (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
      (RowMomentum.cut_wave x hV (16 + scalarCount odd + n) v))
  have hc := chart_pull_ae A (chart.jacobianMeasurable odd) (ae_all_iff.mpr hc)
  filter_upwards [hv.2 odd, hc] with a hplaced hout ha n
  filter_upwards [hplaced ha n, hout ha n, RowMomentum.cut_wave x
    (residualEvent_measurable hU a.momentum) n (F (a.frame, a.momentum))]
    with k hplaced hout hrest σ τ
  change _ = A.profile odd a τ • (radial a.energy a.shape *
    x.F.wave n (RowMomentum.cut x (residualEvent c U a.momentum) (F (a.frame, a.momentum))) k σ)
  have he : a.momentum + Body.momentum c k ∈ V ↔
      Body.momentum c k ∈ residualEvent c U a.momentum := Iff.rfl
  rw [hout, hrest, inserted_momentum A ha k, he]
  by_cases hm : Body.momentum c k ∈ residualEvent c U a.momentum
  · rw [ite_eq_left hm, ite_eq_left hm]
    exact hplaced σ τ
  · rw [ite_eq_right hm, ite_eq_right hm]
    simp only [Pi.zero_apply, smul_zero, mul_zero]

section Admitted

open PhysicalAdmittedDepths (Apart Transport admittedLevels admitted_local level level_project level_range)
open private dyadElementary placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private on_space from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries

variable {w : Field x} {f : Factors x} {J : ℝ} {bar : Barrier}
  {B : QG.Canonical.BH.System w f J bar} {T : Table B}
  {feed : ∀ q : Live B, Feed price (T.atKey q)} {IZ : Iso x.H x.H}
  (copies : ∀ q : Live B, EmissionSpace.Copies price (T.atKey q).initial
    (feed q).bodies.τ (feed q).bodies.C (T.atKey q).d (T.atKey q).polygonShapes IZ)
  (chart : ∀ q : Live B, OrderedCoordinates (c := c) (x := x) (T.atKey q).polygonChart)

include chart

private theorem cut_on_elementary {U : Set Space3} (hU : MeasurableSet U)
    (d j : ℕ) {v : x.H.E} (hv : v ∈ dyadElementary copies d j) :
    x.F.charge.P (Prod.snd ⁻¹' U) v ∈ dyadElementary copies d j ∧
      IZ (x.F.charge.P (Prod.snd ⁻¹' U) v) = x.F.charge.P (Prod.snd ⁻¹' U) (IZ v) := by
  obtain ⟨q, hq, F, hF, z, i, rev, hv⟩ := hv
  have hR := residual_cut hU hF
  have hP := placed_cut (chart q) hU hv
  refine ⟨⟨q, hq, cutResidual U F, hR, z, i, rev, hP⟩, ?_⟩
  exact placed_unique (chart q) ((copies q).step _ hR d z i.1 i.2 rev _ hP)
    (placed_cut (chart q) hU ((copies q).step F hF d z i.1 i.2 rev v hv))

/-- Every measurable ordinary spatial charge event intertwines the
admitted polygon projectors and their actual copy successors. -/
theorem momentum_local (apart : Apart copies) (transport : Transport copies)
    (U : Set Space3) (hU : MeasurableSet U) :
    (admittedLevels copies apart transport).LocalIntertwining (x.F.charge.P (Prod.snd ⁻¹' U)) := by
  let L := x.F.charge.P (Prod.snd ⁻¹' U)
  have H (d j : ℕ) := on_space copies chart L d j (fun _ hv => cut_on_elementary copies chart hU d j hv)
  apply admitted_local copies apart transport _ ?_ (fun d j u hu => (H d j u hu).2)
  intro d j v
  let Q := level copies d j
  have h : Q * (L * Q) = L * Q := by
    ext u
    change Q (L (Q u)) = L (Q u)
    apply (PhysicalAdmittedDepths.level_fixed_iff copies d j _).mpr
    have hu : Q u ∈ Q.range := ⟨u, rfl⟩
    change Q u ∈ (level copies d j).range at hu
    rw [level_range] at hu
    exact (H d j (Q u) hu).1
  have hL : star L = L := (x.F.charge.symm _ (measurable_snd hU)).star_eq
  have hQ : star Q = Q := (level_project copies d j).1.star_eq
  have h' : (Q * L) * Q = Q * L := by
    simpa only [star_mul, hQ, hL] using congrArg star h
  exact congrArg (fun P : Op x.H => P v) (h'.symm.trans ((mul_assoc Q L Q).trans h))

end Admitted

end QG.Scalar.Microscopic.PhysicalAdmittedMomentum
