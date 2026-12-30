import QG.Scalar.Laboratory.Communication.Offers.GateSpectator
import QG.Scalar.Laboratory.Communication.Offers.ResetCoverage
import QG.Scalar.Laboratory.Controls.LabOpeningGaugePilots
import QG.Scalar.Fields.Operators.Translate
import QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

/-! The simultaneous dated pilot shift on ordinary and gauge-carried columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open private amplitude_finset_sum pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection
open private physicalSectors physicalWeyl_eq physicalWeyl_mul
  from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private pilot_gain_resolution_lower graph_hasSum occupation_raise_injective
  norm_sq_of_orthogonal_hasSum from QG.Scalar.Laboratory.Communication.Offers.ResetCoverage

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {L₀ : Pilot ι}

section Shift

variable [Fintype ι]

/-- This is the actual displacement label of the dated momentum drive.
At date -1 its ordinary Weyl is the specified clock preparation shift. -/
def datedPilotLabel (A : OscFrame w ι) (y : Means ι) (t : ℝ) : Amp :=
  ∑ i, (-y i t) • A.p i

theorem datedPilotLabel_valid (A : OscFrame w ι) (y : Means ι) (t : ℝ) :
    Amplitude (datedPilotLabel A y t) :=
  amplitude_finset_sum _ _ fun i _ => amplitude_smul ((-y i t : ℝ) : ℂ) (A.skew.1 i).2

/-- The sign and normalization are fixed by the original canonical pairing. -/
theorem datedPilotLabel_center (A : OscFrame w ι) (y : Means ι) (t : ℝ) (i : ι) :
    2 * (pairAmp (datedPilotLabel A y t) (A.q i)).im = y i t := by
  let f (j : ι) : Amp := (-y j t) • A.p j
  change 2 * (pairAmp (∑ j, f j) (A.q i)).im = y i t
  rw [← pair_conj (A.q i), Complex.conj_im,
    pair_finset_sum f _ (A.skew.1 i).1 (fun j _ => amplitude_smul ((-y j t : ℝ) : ℂ) (A.skew.1 j).2)]
  have hImag (j : ι) :
      (pairAmp (A.q i) (f j)).im = -(y j t * (pairAmp (A.q i) (A.p j)).im) := by
    change (pairAmp (A.q i) (((-y j t : ℝ) : ℂ) • A.p j)).im = _
    rw [pair_smul_right]
    simp [Complex.mul_im]
  simp only [Complex.im_sum, hImag, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  calc
    _ = ∑ j, y j t * (2 * (pairAmp (A.q i) (A.p j)).im) :=
      Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = y i t := by
      simp only [(A.skew.2 i _).2.2, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

private theorem fock_displacement_zero (v : x.H.E) : x.F.D 0 v = v := by
  rw [physicalWeyl_eq x.F zero_amplitude, (physicalSectors x.F).displacement_zero]

/-- The full finite momentum displacement intertwines under the same
working-plane gauge used for the individual lines. -/
theorem datedPilotLabel_gauge (A : OscFrame w ι) {J : Unitary x.H x.H}
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (y : Means ι) (t : ℝ) (v : x.H.E) :
    w.W (datedPilotLabel A y t) (J v) = J (x.F.D (datedPilotLabel A y t) v) := by
  let f (i : ι) : Amp := (-y i t) • A.p i
  have hf (i : ι) : Amplitude (f i) := amplitude_smul ((-y i t : ℝ) : ℂ) (A.skew.1 i).2
  have hSum (s : Finset ι) : Amplitude (∑ i ∈ s, f i) :=
    amplitude_finset_sum f s fun i _ => hf i
  have h (s : Finset ι) (u : x.H.E) :
      w.W (∑ i ∈ s, f i) (J u) = J (x.F.D (∑ i ∈ s, f i) u) := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      simp only [Finset.sum_empty, fock_displacement_zero]
      apply (w.W 0).injective
      simpa [ordinaryPhase, pairAmp] using
        QG.Scalar.Laboratory.fixed_mark_weyl w zero_amplitude zero_amplitude (J u)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply smul_right_injective x.H.E (Complex.exp_ne_zero _ :
        ordinaryPhase (f i) (∑ j ∈ s, f j) ≠ 0)
      change ordinaryPhase (f i) (∑ j ∈ s, f j) • w.W (f i + ∑ j ∈ s, f j) (J u) =
        ordinaryPhase (f i) (∑ j ∈ s, f j) • J (x.F.D (f i + ∑ j ∈ s, f j) u)
      rw [← QG.Scalar.Laboratory.fixed_mark_weyl w (hf i) (hSum s), ← map_smul,
        ← physicalWeyl_mul x.F (hf i) (hSum s), ih]
      exact (hJ i (-y i t) _).2
  exact h Finset.univ v

/-- The two centered Stone graphs of a dated ordinary pilot shift.
The untouched oscillator occupations and spectator remain arbitrary. -/
theorem datedPilotLabel_ordinary_graphs (D : Ordinary A) (y : Means ι) (t : ℝ) (i : ι)
    {v : x.H.E} (hv : v ∈ zeroOccupation D.toColumns i) :
    let Q := w.freeΦ (A.q i)
    let V := x.F.D (datedPilotLabel A y t)
    ∃ a b, Graph (Q.mult fun e => ((e - y i t : ℝ) : ℂ)) (V v) a ∧
      Graph (Q.mult fun e => ((e - y i t : ℝ) : ℂ)) a b ∧ ‖b‖ ^ 2 ≤ 9 * ‖v‖ ^ 2 := by
  dsimp only
  let Q := w.freeΦ (A.q i)
  let g := datedPilotLabel A y t
  let V := x.F.D g
  have hf := (A.skew.1 i).1
  have hg := datedPilotLabel_valid A y t
  obtain ⟨z, hz⟩ := (mem_zeroOccupation_iff D.toColumns i v).mp hv
  obtain ⟨a, b, ha, hb, hNorm⟩ := reset_occupation_graphs D.toColumns Q i
    (fun l u => (D.ladder i l u).1) z hz
  have hMap {u l : x.H.E} (hu : Graph Q.operator u l) :
      Graph (Q.mult fun e => ((e - y i t : ℝ) : ℂ)) (V u) (V l) := by
    have hTranslated := Fields.weyl_graph
      (W := x.F.D) (fun ha hb v => physicalWeyl_mul x.F ha hb v) fock_displacement_zero
      (w.ordinary _ hf) hf hg hu
    rw [show 2 * (pairAmp g (A.q i)).im = y i t from datedPilotLabel_center A y t i] at hTranslated
    have hGraph := (Spectral.shiftGraph Q (-y i t) (V u) (V (l + y i t • u))).mpr hTranslated
    rw [map_add, map_real_smul V V.continuous, neg_smul, add_neg_cancel_right] at hGraph
    exact hGraph
  exact ⟨V a, V b, hMap ha, hMap hb, by simpa only [LinearIsometryEquiv.norm_map] using hNorm⟩

/-- The exact centre is the spectral first moment for norm-one reset
columns, and scales by the original squared mass for any column. -/
theorem datedPilot_ordinary_mean (D : Ordinary A) (y : Means ι) (t : ℝ) (i : ι)
    {v : x.H.E} (hv : v ∈ zeroOccupation D.toColumns i) :
    rawMean (w.freeΦ (A.q i)) (x.F.D (datedPilotLabel A y t) v) = y i t * ‖v‖ ^ 2 := by
  let Q := w.freeΦ (A.q i)
  let G := {a : ι → ℕ // a i = 0}
  let s : ℝ := (Real.sqrt 2)⁻¹
  obtain ⟨z, hz⟩ := (mem_zeroOccupation_iff D.toColumns i v).mp hv
  let V (a : G) := D.V (changeNumber a.val i 1)
  let r := ∑' a : G, V a (z a)
  have hAll : OrthogonalFamily ℂ (fun _ => D.rem.E) D.V := D.orthogonal
  have hzSq := norm_sq_of_orthogonal_hasSum (hAll.comp Subtype.val_injective) hz
  have hRaised : OrthogonalFamily ℂ (fun _ => D.rem.E) V :=
    hAll.comp (occupation_raise_injective i 1)
  have hSum : HasSum (fun a => V a (z a)) r :=
    ((hRaised.summable_iff_norm_sq_summable z).mpr hzSq.summable).hasSum
  have hFirst : Graph Q.operator v (s • r) := by
    apply graph_hasSum Q hz (hSum.const_smul s)
    intro a
    simpa only [a.property, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul, Real.sqrt_zero,
      zero_smul, add_zero, s, V] using (D.ladder i a.val (z a)).1
  have hFinite (l : Finset G) :
      ⟪∑ a ∈ l, D.V a.val (z a), ∑ a ∈ l, V a (z a)⟫_ℂ = 0 := by
    rw [sum_inner]
    simp_rw [inner_sum]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    apply D.orthogonal
    intro he
    have hi := congrFun he i
    simp [changeNumber, a.property] at hi
  have hOrth : ⟪v, r⟫_ℂ = 0 := by
    have hLim := Filter.Tendsto.inner (𝕜 := ℂ) hz hSum
    exact tendsto_nhds_unique hLim
      ((tendsto_const_nhds (x := (0 : ℂ))).congr fun l => (hFinite l).symm)
  have hMean : rawMean Q v = 0 := by
    have hDiag := graphDiag Q freqMeas hFirst
    change ⟪v, s • r⟫_ℂ = ∫ e : ℝ, (e : ℂ) ∂Q.law v at hDiag
    rw [← Complex.coe_smul, inner_smul_right, hOrth, mul_zero] at hDiag
    rw [integral_complex_ofReal (μ := Q.law v) (f := fun e : ℝ => e)] at hDiag
    simpa only [rawMean, firstMoment, id_eq, Complex.ofReal_re, Complex.zero_re]
      using (congrArg Complex.re hDiag).symm
  have h := Fields.weyl_rawMean
    (W := x.F.D) (fun ha hb v => physicalWeyl_mul x.F ha hb v) fock_displacement_zero
    (w.ordinary _ (A.skew.1 i).1) (A.skew.1 i).1 (datedPilotLabel_valid A y t) hFirst
  change rawMean Q _ = rawMean Q v + 2 * (pairAmp (datedPilotLabel A y t) (A.q i)).im * ‖v‖ ^ 2 at h
  rw [hMean, zero_add, datedPilotLabel_center] at h
  exact h

/-- At exact centering the entire read window is available for the
fourth-moment estimate on the ordinary joint meter. -/
theorem datedPilot_ordinary_tail (D : Ordinary A) (M : Spectral x.H Values)
    (hM : ∀ i s, MeasurableSet s → M.P {u | u i ∈ s} = (w.freeΦ (A.q (L₀ i))).P s)
    (y : Means ι) (t : ℝ) {n : ℕ} (hn : 2 ≤ n) (target : Values)
    (hCenter : ∀ i : Fin 10, y (L₀ i) t = gain n * target i)
    {v : x.H.E} (hv : ∀ i, v ∈ zeroOccupation D.toColumns (L₀ i)) :
    ‖M.P {u | passes n u target 1}ᶜ (x.F.D (datedPilotLabel A y t) v)‖ ^ 2 ≤
      (90 / (n : ℝ)^28) * ‖v‖ ^ 2 := by
  let V := x.F.D (datedPilotLabel A y t)
  let r := (n : ℝ)^7
  let μ := M.law (V v)
  let _ := M.finite (V v)
  let F := {u | passes n u target 1}ᶜ
  let E (i : Fin 10) := {u : Values | r < |u i - y (L₀ i) t|}
  have hF : MeasurableSet F := (QG.Scalar.Laboratory.measurableSet_passes n target 1).compl
  have hr : 0 < r := by dsimp [r]; positivity
  have hg : 0 < gain n := by unfold gain; positivity
  have hTail (i : Fin 10) : μ.real (E i) ≤ (9 * ‖v‖ ^ 2) / r^4 := by
    obtain ⟨a, b, ha, hb, hNorm⟩ := datedPilotLabel_ordinary_graphs D y t (L₀ i) (hv i)
    let B := {e : ℝ | r < |e - y (L₀ i) t|}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
    have hE : MeasurableSet (E i) := hB.preimage (measurable_pi_apply i)
    rw [show μ.real (E i) = ‖(w.freeΦ (A.q (L₀ i))).P B (V v)‖ ^ 2 by
      rw [M.mass _ _ hE]
      exact congrArg (fun T : Op x.H => ‖T (V v)‖ ^ 2) (hM i B hB)]
    exact (centered_projection_fourth_tail _ _ ha hb hr).trans
      (div_le_div_of_nonneg_right hNorm (by positivity))
  rw [← M.mass _ _ hF]
  calc
    _ ≤ μ.real (⋃ i, E i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro u hu
      by_contra hMiss
      apply hu
      intro i
      have hcut : |u i - y (L₀ i) t| ≤ r :=
        le_of_not_gt fun h => hMiss (mem_iUnion.mpr ⟨i, h⟩)
      rw [hCenter i] at hcut
      rw [one_mul, ← show (u i - gain n * target i) / gain n = u i / gain n - target i by
        field_simp, abs_div, abs_of_pos hg, div_le_iff₀ hg, mul_comm (resolution n i) (gain n)]
      exact hcut.trans (pilot_gain_resolution_lower hn i)
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin 10, (9 * ‖v‖ ^ 2) / r^4 := Finset.sum_le_sum fun i _ => hTail i
    _ = _ := by simp [r]; ring

/-- The same finite displacement and joint rejection projection pass
through the installed working gauge on the original physical column. -/
theorem datedPilot_physical_tail (D : Ordinary A) (P : QG.Scalar.Laboratory.LabJointPilotMeters A L₀)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A P.coupling) (y : Means ι) (t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (target : Values) (hCenter : ∀ i : Fin 10, y (L₀ i) t = gain n * target i) {v : x.H.E}
    (hv : ∀ i, v ∈ zeroOccupation D.toColumns (L₀ i)) :
    ‖P.physical.joint.P {u | passes n u target 1}ᶜ
      (w.W (datedPilotLabel A y t) (P.coupling v))‖ ^ 2 ≤
      (90 / (n : ℝ)^28) * ‖v‖ ^ 2 := by
  rw [datedPilotLabel_gauge A hJ, ← P.transport _ (QG.Scalar.Laboratory.measurableSet_passes n target 1).compl,
    LinearIsometryEquiv.norm_map]
  exact datedPilot_ordinary_tail D P.ordinary P.ordinary_axes y t hn target hCenter hv

end Shift

end QG.Scalar.Measurements.Laboratory
