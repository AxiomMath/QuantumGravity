import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Scalar.Fields.Energy.Contact.RelativeEntryDomain
import QG.Scalar.Fields.Peierls.WaitMarkedTangent
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! Exact Cauchy coordinates on the fixed vacuum mark, on both support slots. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Labels
open QG.Scalar.Geometry QG.Scalar.Fields QG.Scalar.Geometry.DifferenceProof
open private l2Limit_unique from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {S : History → Tangent}

private theorem start_eq {y : Amp} {δ : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) :
    e.flow y 0 =ᵐ[volume] y :=
  (e.evolution y δ hy hsize hδ).1.1

private theorem flatMark_tangent_label (hS : QG.Canonical.Linearizes e S) (z : Label) :
    (S [(0, 0)]).direct (amplitude c.hbar z) =ᵐ[volume] amplitude c.hbar z := by
  let δ := e.small
  have hδ : δ ∈ Ioc 0 e.small := ⟨e.positive.2.1, le_rfl⟩
  have hZero : SmoothEnergy (0 : Amp) := fun k => x_zero k
  have hReg : QG.Canonical.Regular e [(0, 0)] := by
    intro i
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hr : QG.Canonical.restart e [(0, 0)] i.val = 0 := by
      simp [QG.Canonical.restart, QG.Canonical.follow]
    refine ⟨hr ▸ hZero, δ, hδ.1, ?_, ?_, ?_⟩
    · rw [hr, xNorm_zero]
      exact hδ.1.le
    · simpa using hδ.2
    · simpa [hi] using e.positive.2.2.1.le
  have hz := QG.Canonical.CarrierLabels.smoothLabels c z
  have hNear : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| * xNorm 6 (energyData c z) < δ := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have hCont : Continuous (fun t : ℝ => |t| * xNorm 6 (energyData c z)) :=
      continuous_abs.mul continuous_const
    exact hCont.continuousAt.eventually (gt_mem_nhds (by simpa using hδ.1))
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      toAmp c (t⁻¹ • (QG.Canonical.follow e [(0, 0)] (t • energyData c z) -
        QG.Canonical.follow e [(0, 0)])) =ᵐ[volume] amplitude c.hbar z := by
    filter_upwards [hNear, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)]
      with t ht ht₀
    have htne : t ≠ 0 := ht₀
    have hs : xNorm 6 (t • energyData c z) ≤ δ := by
      rw [xNorm_smul t (hz 6)]
      exact ht.le
    have hBase := start_eq (e := e) hZero (by simpa using hδ.1.le) hδ
    have hVar := start_eq (e := e) (fun k => x_smul t (hz k)) hs hδ
    have hQuot :
        t⁻¹ • (e.flow (t • energyData c z) 0 - e.flow 0 0) =ᵐ[volume] energyData c z := by
      filter_upwards [hBase, hVar] with k hk₀ hk
      simp only [Pi.smul_apply, Pi.sub_apply, hk₀, hk, Pi.zero_apply, sub_zero,
        smul_smul, inv_mul_cancel₀ htne, one_smul]
    refine (EventuallyEq.trans ?_ (energy_toAmp_ae c z))
    filter_upwards [hQuot] with k hk
    simp [QG.Canonical.follow, toAmp, weightedAmp, hk]
  have hfz := amplitude_valid c.quantum z
  have hLimit : L2Limit (𝓝[≠] (0 : ℝ))
      (fun t => toAmp c (t⁻¹ • (QG.Canonical.follow e [(0, 0)] (t • energyData c z) -
        QG.Canonical.follow e [(0, 0)]))) (amplitude c.hbar z) := by
    refine ⟨hfz, he.mono (fun _ ht => amplitude_congr ht.symm hfz), ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with t ht
    rw [norm_congr (ht.sub EventuallyEq.rfl), sub_self, normAmp_zero]
  exact l2Limit_unique (hS _ hReg z).2 hLimit

/-- Linearization of the single zero-date, zero-addition history on every
ordinary amplitude. This is the history in the literal fixed-mark algebra. -/
theorem flatMark_tangent_direct (hS : QG.Canonical.Linearizes e S)
    {f : Amp} (hf : Amplitude f) :
    (S [(0, 0)]).direct f =ᵐ[volume] f := by
  obtain ⟨z, hz⟩ := label_approx c.quantum hf
  have ha (n : ℕ) := amplitude_valid c.quantum (z n)
  have hLimit : L2Limit atTop (fun n => amplitude c.hbar (z n)) f :=
    ⟨hf, Eventually.of_forall ha, (ampLp_tendsto ha hf).mp hz⟩
  exact l2Limit_unique (boundedReal_limit (S [(0, 0)]).continuous.1 hLimit)
    (by
      have he (n : ℕ) := flatMark_tangent_label hS (z n)
      have hv (n : ℕ) := mapValid (S [(0, 0)]).continuous.1 (ha n)
      refine ⟨hf, Eventually.of_forall hv, (ampLp_tendsto hv hf).mp ?_⟩
      exact hz.congr (fun n => (ampLp_congr (hv n) (ha n) (he n)).symm))

private theorem support_scaled_test {f g : Test} {L : ℝ} {O : Set Space3}
    (hf : tsupport f ⊆ O) {a : ℝ} (hg : ∀ r, g r = a * f (L • r)) :
    tsupport g ⊆ (fun r : Space3 => L • r) ⁻¹' O := by
  have hclosed : IsClosed ((fun r : Space3 => L • r) ⁻¹' tsupport f) :=
    (isClosed_tsupport f).preimage (by fun_prop)
  have hs : tsupport g ⊆ (fun r : Space3 => L • r) ⁻¹' tsupport f := by
    apply closure_minimal _ hclosed
    intro r hr
    apply subset_closure
    exact fun hz => hr (by rw [hg, hz, mul_zero])
  exact hs.trans (preimage_mono hf)

/-- Pull back both physical slots by the dilation, without changing the
Weyl amplitude after transport to the original mark. -/
theorem flatMark_label_pullback {L : ℝ} (hL : 0 < L) {O : Set Space3}
    (z : Label) (hz : pairSupport O z) :
    ∃ u : Label, pairSupport ((fun r : Space3 => L • r) ⁻¹' O) u ∧
      amplitude c.hbar u = dilate L⁻¹ (amplitude c.hbar z) := by
  let u : Label := L • scoreRescaleLabel hL z
  have hu : amplitude c.hbar u = dilate L⁻¹ (amplitude c.hbar z) := by
    rw [show u = L • scoreRescaleLabel hL z from rfl, amplitude_smul_label]
    have he : amplitude c.hbar (scoreRescaleLabel hL z) =
        L⁻¹ • dilate L⁻¹ (amplitude c.hbar z) := by
      simpa only [inv_inv] using relativeEntry_amplitude_rescale c.quantum (inv_pos.mpr hL) z
    rw [he, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hq (a : Component) (r : Space3) :
      sliceComponent a u.1 r = L * sliceComponent a z.1 (L • r) := by
    change sliceComponent a (L • (scoreRescaleLabel hL z).1) r = _
    rw [map_smul]
    change L * sliceComponent a (scoreRescaleLabel hL z).1 r = _
    rw [(scoreRescaleLabel_apply hL z a r).1]
  have hp (a : Component) (r : Space3) :
      sliceComponent a u.2 r = (L * L) * sliceComponent a z.2 (L • r) := by
    change sliceComponent a (L • (scoreRescaleLabel hL z).2) r = _
    rw [map_smul]
    change L * sliceComponent a (scoreRescaleLabel hL z).2 r = _
    rw [(scoreRescaleLabel_apply hL z a r).2, mul_assoc]
  use u
  refine ⟨⟨⟨support_scaled_test hz.1.1 (hq sc),
      fun i j => support_scaled_test (hz.1.2 i j) (hq (tt i j))⟩,
    ⟨support_scaled_test hz.2.1 (hp sc),
      fun i j => support_scaled_test (hz.2.2 i j) (hp (tt i j))⟩⟩, hu⟩

/-- Inverse Cauchy coordinates on the open exterior, with the precise
rescaled radius at the fixed flat mark. -/
theorem flatMark_exterior_coordinates (hS : QG.Canonical.Linearizes e S) {L d : ℝ}
    (hL : 0 < L) (z : Label) (hz : pairSupport {r | d < ‖r‖} z) :
    ∃ u : Label, pairSupport {r | d / L < ‖r‖} u ∧
      flatMarkedAmplitude S L (amplitude c.hbar u) =ᵐ[volume] amplitude c.hbar z := by
  obtain ⟨u, huSupport, hu⟩ := flatMark_label_pullback (c := c) hL z hz
  have hpre : (fun r : Space3 => L • r) ⁻¹' {r | d < ‖r‖} = {r | d / L < ‖r‖} := by
    ext r
    change d < ‖L • r‖ ↔ d / L < ‖r‖
    rw [norm_smul, Real.norm_of_nonneg hL.le, div_lt_iff₀ hL, mul_comm L]
  rw [hpre] at huSupport
  refine ⟨u, huSupport, ?_⟩
  exact (dilate_congr_amp hL (flatMark_tangent_direct hS (amplitude_valid c.quantum u))).trans
    (EventuallyEq.of_eq (by rw [hu, dilate_inverse hL]))

open QG.Canonical.Null QG.ScalarModel.Null

/-- It suffices to realize the Ward switch at the undilated equator.
The switch then supplies the exact label required on every physical ball
of radius `c.length * B`, including its support in both slots. -/
theorem flatMark_insideSwitch_of_equator {b B C : ℝ} {H : Harmonics} {D : Diamond e b 0}
    (V : Inverse H D false C) (hS : QG.Canonical.Linearizes e S) (hB : 0 < B)
    (switch : ∀ u, pairSupport (Metric.ball 0 b) u →
      ∃ J : Source, completeIn D J ∧ V.f (V.read J) =ᵐ[volume] amplitude c.hbar u)
    (z : Label) (hz : pairSupport (Metric.ball 0 (c.length * B)) z) :
    ∃ J : Source, completeIn D J ∧
      flatMarkedAmplitude S (B*c.length/b) (V.f (V.read J)) =ᵐ[volume] amplitude c.hbar z := by
  let L := B*c.length/b
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hlength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hL : 0 < L := div_pos (mul_pos hB hlength) hb
  have hRadius : c.length * B = L * b := by dsimp [L]; field_simp
  have hpre : (fun r : Space3 => L • r) ⁻¹' Metric.ball 0 (c.length * B) = Metric.ball 0 b := by
    ext r
    change dist (L • r) 0 < c.length * B ↔ dist r 0 < b
    rw [dist_zero_right, dist_zero_right, hRadius, norm_smul, Real.norm_of_nonneg hL.le,
      mul_lt_mul_iff_right₀ hL]
  obtain ⟨u, hU, hu⟩ := flatMark_label_pullback (c := c) hL z hz
  rw [hpre] at hU
  obtain ⟨J, hJ, he⟩ := switch u hU
  have hv := (V.norm _ (V.trace J hJ).1.1).1
  refine ⟨J, hJ, ?_⟩
  exact (dilate_congr_amp hL ((flatMark_tangent_direct hS hv).trans he)).trans
    (EventuallyEq.of_eq (by rw [hu, dilate_inverse hL]))

end QG.Scalar.Laboratory
