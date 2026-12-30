import QG.Scalar.Measurements.Area.Modular.AreaMonopoleIntervalCommutant
import QG.Scalar.Measurements.Area.Exterior.AreaExteriorMomentCorrection

/-! Exterior additions preserve the state on the physical area interval. -/

noncomputable section
open Filter MeasureTheory Set QG.Boson QG.Recognition QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private LineData transform_lineData smoothList_line_data from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private wave wave_integrable from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram

/-- Composing with an exterior physical displacement preserves every
expectation on the original interval algebra. This uses the exact Weyl law
of the installed field, including its phase. -/
theorem areaExteriorRepresentative_expectation {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (w : Field x) (B : FlatInverse e H I) (S : Set Species) {L : ℝ} (hL : 0 < L)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hComm : ∀ Y, chosen S Y → smoothList Y I.range → (pairAmp g (B.test Y)).im = 0)
    {A : Op x.H} (hA : A ∈ intervalAlgebra w B S L) (v : x.H.E) :
    ev (w.W (dilate L (f + g)) v) A = ev (w.W (dilate L f) v) A := by
  let F := dilate L f
  let G := dilate L g
  let U := w.W G
  let u := w.W F v
  let phase := ordinaryPhase G F
  have hphase : phase * conj phase = 1 := by
    have hNorm : ‖phase‖ = 1 := by simp [phase, ordinaryPhase, Complex.norm_exp]
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hNorm]
    norm_num
  have hAdd : G + F = dilate L (f + g) := by
    funext k i
    simp [F, G, dilate, mul_add, add_comm]
  have hU : U u = phase • w.W (dilate L (f + g)) v := by
    have h := fixed_mark_weyl w (f := G) (g := F) (dilate_valid hL hg) (dilate_valid hL hf) v
    rw [hAdd] at h
    exact h
  have hC := areaExteriorWeyl_mem_commutant w B S hL hg hComm A hA
  have hApply : A (U u) = U (A u) := by
    have h := congrArg (fun T : Op x.H => T u) hC.eq.symm
    exact h
  calc
    ev (w.W (dilate L (f + g)) v) A = ev (U u) A := by
      simp only [hU, ev, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hphase, one_mul]
    _ = ev u A := by
      change ⟪U u, A (U u)⟫_ℂ = ⟪u, A u⟫_ℂ
      rw [hApply, U.inner_map_map]


private theorem compactTransform_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ξ : ℝ) :
    transform1 (f + g) ξ = transform1 f ξ + transform1 g ξ := by
  rw [transform1_of_integrable (hf.add hg), transform1_of_integrable hf,
    transform1_of_integrable hg, ← add_div]
  simp_rw [Pi.add_apply, Complex.ofReal_add, mul_add]
  exact congrArg (fun z : ℂ => z / Real.sqrt (2 * Real.pi))
    (integral_add (wave_integrable hf ξ) (wave_integrable hg ξ))

private theorem signedAmplitude_add (c : Constants) (H : Harmonics) (I : Band)
    {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    scalarMonopoleSignedAmp c H I (f + g) =
      scalarMonopoleSignedAmp c H I f + scalarMonopoleSignedAmp c H I g := by
  funext k j
  rcases j with ⟨i,j⟩ | ⟨⟨⟩⟩
  · simp [scalarMonopoleSignedAmp]
  · simp only [scalarMonopoleSignedAmp, Sum.elim_inr, Pi.add_apply, compactTransform_add hf hg,
      mul_add, add_div]

/-- On the original installed scalar interval, a correction on a
strictly exterior band cancels the specified moments and preserves
the physical state against every observed operator at every dilation. -/
theorem areaExteriorRepresentative_scalar {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (w : Field x) (B : FlatInverse e H I) (S : Set Species)
    {a b : ℝ} (ha : I.B ≤ a) (hab : a < b) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (hfY : smoothList (scalarMonopole f) I.range) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo a b ∧
      (∀ i : Fin n, (∫ r in Ioi 0, (r⁻¹) ^ (i.val + 1) * deriv (f + g) r) = 0) ∧
      ∀ {L : ℝ}, 0 < L → ∀ A ∈ intervalAlgebra w B S L, ∀ v : x.H.E,
        ev (w.W (dilate L (scalarMonopoleSignedAmp c H I (f + g))) v) A =
        ev (w.W (dilate L (scalarMonopoleSignedAmp c H I f)) v) A := by
  have hI : 0 < I.A := sub_pos.mpr I.inside.2
  have ha0 : 0 < a := by
    have hB : 0 < I.B := by
      change 0 < I.center + I.width
      linarith [I.inside.1, I.inside.2]
    exact hB.trans_le ha
  have hfS : tsupport f ⊆ I.range := by
    obtain ⟨K, _, hKI, hF⟩ := hfY.1
    simpa only [scalarMonopole_at_mode] using (hF scalarMonopoleMode).trans hKI
  obtain ⟨g, hg, hgK, hgS, hgM⟩ := areaExteriorMoment_cancel ha0 hab n hf hfK
    (fun _ h => hI.trans (hfS h).1)
  refine ⟨g, hg, hgK, hgS, hgM, fun {L} hL A hA v => ?_⟩
  have hfD : LineData f := by simpa only [scalarMonopole_at_mode] using
    (smoothList_line_data hfY scalarMonopoleMode).1
  have hgD : LineData g := (transform_lineData ha0 hab (hg.of_le (by simp))
    (fun _ hr => image_eq_zero_of_notMem_tsupport (fun h => hr.not_gt (hgS h).1))
    (fun _ hr => image_eq_zero_of_notMem_tsupport (fun h => hr.not_gt (hgS h).2))).1
  obtain ⟨hf₁, hf₂, hf₃, hf₄, hf₅, hf₆⟩ := hfD
  obtain ⟨hg₁, hg₂, hg₃, hg₄, hg₅, hg₆⟩ := hgD
  have hfA := scalarMonopoleSignedAmp_amplitude c H I ⟨hf₁, hf₂, hf₃, hf₄, hf₅, hf₆⟩
  have hgA := scalarMonopoleSignedAmp_amplitude c H I ⟨hg₁, hg₂, hg₃, hg₄, hg₅, hg₆⟩
  rw [signedAmplitude_add c H I (hf.continuous.integrable_of_hasCompactSupport hfK)
    (hg.continuous.integrable_of_hasCompactSupport hgK)]
  refine areaExteriorRepresentative_expectation w B S hL hfA hgA (fun Y _ hY => ?_) hA v
  rw [scalarMonopoleSignedAmp_interval_pair B hY hgA]
  obtain ⟨K, hK, hKI, hSupp⟩ := hY.1
  have hQ : ContDiff ℝ ∞ (Y scalarMonopoleMode) := contDiff_infty.mpr (hY.2.1 _)
  exact scalarMonopoleSignedAmp_test_im_zero B
    ⟨hg₁, hg₂, hg₃, hg₄, hg₅, hg₆⟩
    (fun r hr => image_eq_zero_of_notMem_tsupport
      (fun h => (hr.2.trans_le ha).not_gt (hgS (tsupport_deriv_subset h)).1))
    hQ ((hSupp _).trans hKI) (smoothList_scalarMonopole hQ hK hKI (hSupp _))

end QG.Scalar.Laboratory
