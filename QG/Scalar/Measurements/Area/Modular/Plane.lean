import QG.Scalar.Measurements.Area.Modular.AreaFrameAction
import QG.Scalar.Fields.Operators.Ladders

/-! Darboux labels and oscillator coordinates for literal interval Weyl reads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Fields
open QG.Approximation QG.Oscillator QG.Recognition QG.Witness QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Area.Ground

open private ampLp_real_smul_eq field_eq_of_ampLp_eq fieldIntervalPlane dilatedIntervalAmplitude
  from QG.Scalar.Measurements.Area.Modular.AreaFrameAction
open private ampLp_finite_sum planeTerm_valid from QG.Scalar.Fields.Operators.ShiftPlane
open private split_copy from QG.Scalar.Laboratory.Paths.PathFactor
open private generated_split from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

def planeCoord (n : ℕ) : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc (n + 0) :=
  LinearIsometryEquiv.refl ℂ _

/-- The regular split retains the same Hermite coordinates and Weyl action. -/
theorem regularPlane_split_labelled {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (o : H.E) (ho : ‖o‖ = 1) :
    ∃ (B : Resolution n 0) (J : Split (oscillatorSpace n) A.spectator H),
      (∀ u v, J.pair u v = A.copy (K := oscillatorSpace n) (g := n) (s := 0) B (planeCoord n) v u) ∧
      Set.range J.left.pull = generated (Set.range fun a => unitaryOp (A.W a)) := by
  obtain ⟨m, hm⟩ := dense_axes
  let B := splitResolution m hm n 0
  let U := planeCoord n
  obtain ⟨J, hJ, hPair⟩ := split_copy (K := oscillatorSpace n) (g := n) (s := 0) A B U (hermiteKet_total one_pos B U)
  have hη : ∃ η : A.spectator.E, η ≠ 0 := by
    by_contra! h
    have hone : (1 : Op H) = 0 := by
      apply onTotal (pairTotal J)
      rintro ⟨u, v⟩
      change J.pair u v = 0
      rw [h v]
      exact (pairWith (QG.Scalar.Records.swapLegs J) u).map_zero
    have hz : o = 0 := DFunLike.congr_fun hone o
    simp [hz] at ho
  obtain ⟨η, hη⟩ := hη
  let ζ : A.spectator.E := ((‖η‖⁻¹ : ℝ) : ℂ) • η
  have hζ : ‖ζ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  let W (z : Label) : Op (oscillatorSpace n) := unitaryOp (disp one_pos B U z)
  have hIrred (T : Op (oscillatorSpace n)) (h : ∀ z, Commute T (W z)) :
      ∃ a : ℂ, ∀ x, T x = a • x := by
    apply weylCoord_commutant T
    intro q p v
    let z : Label := (writeSlice B q, writeSlice B p)
    have e := DFunLike.congr_fun (h z).eq v
    change T (weylCoord 1 (B.project z.1) (B.project z.2) v) =
      weylCoord 1 (B.project z.1) (B.project z.2) (T v) at e
    rw [show B.project z.1 = q from project_written B _,
      show B.project z.2 = p from project_written B _] at e
    exact e
  have hRange : (Set.range fun z => J.left.pull (W z)) =
      Set.range fun a => unitaryOp (A.W a) := by
    simp only [W, hJ]
    exact (PlaneAction.point_onto B).range_comp (fun a => unitaryOp (A.W a))
  exact ⟨B, J, hPair, (generated_split J W ζ hζ hIrred).symm.trans (congrArg generated hRange)⟩

section Interval

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics} {S : Set Species} {L : ℝ}

/-- Darboux coordinates whose axes retain their literal field amplitudes. -/
theorem intervalSpan_planeAction_labelled (w : Field x) (B : FlatInverse e H I)
    (V : Submodule ℝ ScalarModel.Null.Profile) (hFin : Module.Finite ℝ V)
    (hV : ∀ Y ∈ V, smoothList Y I.range ∧ chosen S Y ∧
      ((∀ Z ∈ V, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0)) (hL : 0 < L) :
    ∃ (n : ℕ) (q p : Fin n → Amp) (_ : Shift q p) (A : PlaneAction x.H n),
      (∀ z, A.W z = w.W (planeAmp q p z)) ∧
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
  refine ⟨n, q, p, hShift, A, fun _ => rfl, ?_⟩
  ext T
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨synth a, (synth a).property, hRead a⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨a, b, hab⟩ := D.spans ⟨Y, hY⟩
    let pt : PhaseSpace n := WithLp.toLp 2 (WithLp.toLp 2 a, WithLp.toLp 2 b)
    exact ⟨pt, (hRead pt).trans (congrArg (fun v : V => intervalRead w B L v) hab.symm)⟩

end Interval

end QG.Scalar.Measurements.Area.Ground
