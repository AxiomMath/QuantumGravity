import QG.Scalar.Measurements.Area.Modular.AreaFrameDarboux
import QG.Scalar.Measurements.Area.Modular.AreaFrameFactor
import QG.Scalar.Fields.Operators.ShiftPlane

/-! The regular finite Weyl action of each literal interval read span. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Fields
open QG.Approximation (PhaseSpace)

namespace QG.Scalar.Laboratory

open private amplitude_limit from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private real_smul_amp ampLp_finite_sum planeTerm_valid from QG.Scalar.Fields.Operators.ShiftPlane

private theorem ampLp_real_smul_eq {f : Amp} (hf : Amplitude f) (a : ℝ) :
    ampLp (a • f) = a • ampLp f := by
  rw [real_smul_amp, ampLp_smul _ hf]
  rfl

private theorem field_eq_of_ampLp_eq {c : Constants} {x : Realized c} (w : Field x)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (he : ampLp f = ampLp g) :
    w.W f = w.W g := by
  have hLim : L2Limit atTop (fun _ : ℕ => f) g := by
    apply amplitude_limit hg (fun _ => hf)
    rw [he]
    exact tendsto_const_nhds
  apply LinearIsometryEquiv.ext
  intro v
  exact tendsto_nhds_unique tendsto_const_nhds (w.strong _ _ hLim v)

private def fieldIntervalPlane {n : ℕ} {c : Constants} {x : Realized c} (w : Field x)
    {q p : Fin n → Amp} (h : Shift q p) : PlaneAction x.H n where
  W a := w.W (planeAmp q p a)
  zero v := by
    rw [planeAmp_zero]
    apply (w.W 0).injective
    have hz := fixed_mark_weyl w zero_amplitude zero_amplitude v
    have hPairZero : pairAmp (0 : Amp) 0 = 0 := by simp [pairAmp]
    simpa only [ordinaryPhase, hPairZero, Complex.zero_im, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_smul, add_zero] using hz
  cont v := continuous_iff_seqContinuous.mpr fun f a hf =>
    w.strong _ _ (amplitude_limit (planeAmp_valid h a) (fun n => planeAmp_valid h (f n))
      (((planeAmp_lp_continuous h).tendsto a).comp hf)) v
  mul a b v := by
    rw [fixed_mark_weyl w (planeAmp_valid h a) (planeAmp_valid h b), ← planeAmp_add,
      planeAmp_phase h]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics} {S : Set Species} {L : ℝ}

private def dilatedIntervalAmplitude (B : FlatInverse e H I) (hL : 0 < L) :
    intervalProfiles I S →ₗ[ℝ] RealFrameAmbient := by
  let g (Y : intervalProfiles I S) := dilate L (B.test Y)
  let f (Y : intervalProfiles I S) := ampLp (g Y)
  have hAmp (Y : intervalProfiles I S) : Amplitude (g Y) :=
    dilate_valid hL (B.finite _ Y.property.1).1
  have hadd (Y Z : intervalProfiles I S) (a : ℝ) : f (a • Y + Z) = a • f Y + f Z := by
    have he := B.realLinear Y Z Y.property.1 Z.property.1 a
    change B.test (a • Y.val + Z.val) =ᵐ[volume] a • B.test Y + B.test Z at he
    have hd : g (a • Y + Z) =ᵐ[volume] a • g Y + g Z := by
      filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae he]
        with k hk
      funext i
      change ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * B.test (a • Y.val + Z.val) (L • k) i =
        (a • dilate L (B.test Y) + dilate L (B.test Z)) k i
      rw [hk]
      simp only [dilate, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      ring
    have ha := line_valid (hAmp Y) a
    exact (ampLp_congr (hAmp (a • Y + Z)) (amplitude_add ha (hAmp Z)) hd).trans
      ((ampLp_add ha (hAmp Z)).trans (congrArg (fun u => u + f Z) (ampLp_real_smul_eq (hAmp Y) a)))
  have hzero : f 0 = 0 := by
    apply add_left_cancel (a := f 0)
    simpa only [zero_smul, zero_add, one_smul, add_zero] using (hadd 0 0 1).symm
  exact
    { toFun := f
      map_add' := fun Y Z => by simpa only [one_smul] using hadd Y Z 1
      map_smul' := fun a Y => by simpa only [add_zero, hzero, RingHom.id_apply] using hadd Y 0 a }

/-- Each finite nondegenerate span has a regular action whose Weyl operators
are exactly the literal reads of the original profiles in that span. -/
theorem intervalSpan_planeAction (w : Field x) (B : FlatInverse e H I)
    (V : Submodule ℝ Profile) (hFin : Module.Finite ℝ V)
    (hV : ∀ Y ∈ V, smoothList Y I.range ∧ chosen S Y ∧
      ((∀ Z ∈ V, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0)) (hL : 0 < L) :
    ∃ n, ∃ A : PlaneAction x.H n,
      Set.range (fun a => unitaryOp (A.W a)) = intervalSpanReads w B L V := by
  let := hFin
  let j : V →ₗ[ℝ] intervalProfiles I S :=
    V.subtype.codRestrict _ (fun v => ⟨(hV v v.property).1, (hV v v.property).2.1⟩)
  let σ : LinearMap.BilinForm ℝ V := (intervalForm (S := S) B).compl₁₂ j j
  have hσ (u v : V) : σ u v = (pairAmp (B.test u) (B.test v)).im :=
    intervalForm_apply B (j u) (j v)
  have hLeft (v : V) (hv : ∀ u : V, σ v u = 0) : v = 0 := by
    apply Subtype.ext
    exact (hV v v.property).2.2 fun A hA => (hσ v ⟨A, hA⟩).symm.trans (hv ⟨A, hA⟩)
  have ha : σ.IsAlt := fun v => intervalForm_alt B (j v)
  have hn : σ.Nondegenerate := ⟨hLeft, fun v hv => hLeft v fun u => ha.isRefl _ _ (hv u)⟩
  obtain ⟨n, ⟨D⟩⟩ := exists_darbouxFamily σ ha hn
  let f (v : V) : Amp := dilate L (B.test v)
  let g := (dilatedIntervalAmplitude B hL).comp j
  have hF (v : V) : Amplitude (f v) := dilate_valid hL (B.finite _ (hV v v.property).1).1
  have hPair (u v : V) : (pairAmp (f u) (f v)).im = σ u v := by
    unfold f
    rw [dilate_pair hL, hσ]
  let q (i : Fin n) := f (D.q i)
  let p (i : Fin n) := f (D.p i)
  have hShift : Shift q p := by
    refine ⟨fun i => ⟨hF _, hF _⟩, fun i j => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := D.skew i j
    refine ⟨(hPair _ _).trans h₁, (hPair _ _).trans h₂, ?_⟩
    rw [show (pairAmp (q i) (p j)).im = σ (D.q i) (D.p j) from hPair _ _]
    by_cases hij : i = j <;> simpa [hij] using h₃
  let A := fieldIntervalPlane w hShift
  let synth (a : PhaseSpace n) : V := ∑ i, (a.fst i • D.q i + a.snd i • D.p i)
  have hRead (a : PhaseSpace n) : unitaryOp (A.W a) = intervalRead w B L (synth a) := by
    apply congrArg unitaryOp
    apply field_eq_of_ampLp_eq w (planeAmp_valid hShift a) (hF _)
    change ampLp (planeAmp q p a) = g (synth a)
    rw [planeAmp, (ampLp_finite_sum Finset.univ _ (planeTerm_valid hShift a)).2]
    simp only [synth, map_sum, map_add, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ampLp_add (line_valid (hF (D.q i)) _) (line_valid (hF (D.p i)) _),
      ampLp_real_smul_eq (hF (D.q i)), ampLp_real_smul_eq (hF (D.p i))]
    rfl
  refine ⟨n, A, ?_⟩
  ext T
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨synth a, (synth a).property, hRead a⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨a, b, hab⟩ := D.spans ⟨Y, hY⟩
    let pt : PhaseSpace n := WithLp.toLp 2 (WithLp.toLp 2 a, WithLp.toLp 2 b)
    exact ⟨pt, (hRead pt).trans (congrArg (fun v : V => intervalRead w B L v) hab.symm)⟩

/-- The original physical frames exist at every fixed positive dilation. -/
theorem physicalFrames_exists (w : Field x) (B : FlatInverse e H I) (S : Set Species)
    {L : ℝ} (hL : 0 < L) :
    ∃ F : Corners x.H (intervalAlgebra w B S L), physicalFrames w B S L F :=
  physicalFrames_of_intervalPlaneActions w B S hL
    (fun V hFin hV => intervalSpan_planeAction w B V hFin hV hL)

end QG.Scalar.Laboratory
