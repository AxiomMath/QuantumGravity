import QG.ScalarModel.Canonical
import QG.Approximation.FiniteNets.PlaneCoordinates
import QG.Scalar.Fields.Operators.Extension

/-! The Weyl action of the actual field on a finite skew frame. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Approximation

variable {n : ℕ}

/-- Synthesize an amplitude from the two real coordinate slots. -/
def planeAmp (q p : Fin n → Amp) (a : PhaseSpace n) : Amp :=
  ∑ i, (a.fst i • q i + a.snd i • p i)

private theorem real_smul_amp (t : ℝ) (f : Amp) : t • f = (t : ℂ) • f := by
  funext k i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem ampLp_finite_sum {ι : Type*} (s : Finset ι) (f : ι → Amp)
    (hf : ∀ i, Amplitude (f i)) :
    Amplitude (∑ i ∈ s, f i) ∧ ampLp (∑ i ∈ s, f i) = ∑ i ∈ s, ampLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using And.intro zero_amplitude ampLp_zero
  | insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨amplitude_add (hf i) hs.1, (ampLp_add (hf i) hs.1).trans (congrArg _ hs.2)⟩

private theorem planeTerm_valid {q p : Fin n → Amp} (h : Shift q p)
    (a : PhaseSpace n) (i : Fin n) : Amplitude (a.fst i • q i + a.snd i • p i) :=
  amplitude_add (line_valid (h.1 i).1 _) (line_valid (h.1 i).2 _)

/-- Synthesis on a skew frame gives a valid amplitude at every plane point. -/
theorem planeAmp_valid {q p : Fin n → Amp} (h : Shift q p) (a : PhaseSpace n) :
    Amplitude (planeAmp q p a) :=
  (ampLp_finite_sum Finset.univ _ (planeTerm_valid h a)).1

@[simp] theorem planeAmp_zero (q p : Fin n → Amp) : planeAmp q p 0 = 0 := by
  simp [planeAmp]

theorem planeAmp_add (q p : Fin n → Amp) (a b : PhaseSpace n) :
    planeAmp q p (a + b) = planeAmp q p a + planeAmp q p b := by
  unfold planeAmp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (a.fst i + b.fst i) • q i + (a.snd i + b.snd i) • p i = _
  simp only [add_smul]
  abel

/-- The first coordinate axis gives exactly the corresponding `q` line. -/
theorem planeAmp_q_axis (q p : Fin n → Amp) (i : Fin n) (t : ℝ) :
    planeAmp q p (WithLp.toLp 2 (EuclideanSpace.single i t, 0)) = t • q i := by
  classical
  simp [planeAmp, ite_smul]

/-- The second coordinate axis gives exactly the corresponding `p` line. -/
theorem planeAmp_p_axis (q p : Fin n → Amp) (i : Fin n) (t : ℝ) :
    planeAmp q p (WithLp.toLp 2 (0, EuclideanSpace.single i t)) = t • p i := by
  classical
  simp [planeAmp, ite_smul]

private theorem planeTerm_pair {q p : Fin n → Amp} (h : Shift q p)
    (a b : PhaseSpace n) (i j : Fin n) :
    2 * (pairAmp (a.fst i • q i + a.snd i • p i) (b.fst j • q j + b.snd j • p j)).im =
      if i = j then a.fst i * b.snd i - a.snd i * b.fst i else 0 := by
  have hqi := line_valid (h.1 i).1 (a.fst i)
  have hpi := line_valid (h.1 i).2 (a.snd i)
  have hqj := line_valid (h.1 j).1 (b.fst j)
  have hpj := line_valid (h.1 j).2 (b.snd j)
  rw [pair_add_left hqi hpi (amplitude_add hqj hpj),
    pair_add_right hqj hpj hqi, pair_add_right hqj hpj hpi]
  simp only [real_smul_amp, pair_smul_left, pair_smul_right, Complex.conj_ofReal,
    Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
  rw [(h.2 i j).1, (h.2 i j).2.1, ← pair_conj (q j) (p i), Complex.conj_im]
  have hij := (h.2 i j).2.2
  have hji := (h.2 j i).2.2
  by_cases he : i = j
  · subst j
    simp at hij ⊢
    have hc : (pairAmp (q i) (p i)).im = 1 / 2 := by linarith
    rw [hc]
    ring
  · rw [ite_eq_right he] at hij ⊢
    rw [ite_eq_right (Ne.symm he)] at hji
    have h₁ : (pairAmp (q i) (p j)).im = 0 := by linarith
    have h₂ : (pairAmp (q j) (p i)).im = 0 := by linarith
    rw [h₁, h₂]
    ring

/-- The imaginary amplitude pairing gives the real symplectic form on the plane. -/
theorem planeAmp_skew {q p : Fin n → Amp} (h : Shift q p) (a b : PhaseSpace n) :
    2 * (pairAmp (planeAmp q p a) (planeAmp q p b)).im = ⟪quarter a, b⟫_ℝ := by
  have hsum (z : PhaseSpace n) : ampLp (planeAmp q p z) =
      ∑ i, ampLp (z.fst i • q i + z.snd i • p i) :=
    (ampLp_finite_sum Finset.univ _ (planeTerm_valid h z)).2
  rw [← ampLp_inner (planeAmp_valid h a) (planeAmp_valid h b), hsum a, hsum b]
  simp only [sum_inner, inner_sum, Complex.im_sum, Finset.mul_sum,
    ampLp_inner (planeTerm_valid h a _) (planeTerm_valid h b _)]
  simp_rw [planeTerm_pair h]
  rw [WithLp.prod_inner_apply]
  change (∑ j, ∑ i, if i = j then a.fst i * b.snd i - a.snd i * b.fst i else 0) =
    ⟪-a.snd, b.fst⟫_ℝ + ⟪a.fst, b.snd⟫_ℝ
  simp only [Fintype.sum_ite_eq', inner_neg_left, PiLp.inner_apply,
    Real.inner_apply, Finset.sum_sub_distrib]
  ring

theorem planeAmp_lp_continuous {q p : Fin n → Amp} (h : Shift q p) :
    Continuous fun z : PhaseSpace n => ampLp (planeAmp q p z) := by
  have he (z : PhaseSpace n) : ampLp (planeAmp q p z) =
      ∑ i, (ampLp (z.fst i • q i) + ampLp (z.snd i • p i)) := by
    refine ((ampLp_finite_sum Finset.univ _ (planeTerm_valid h z)).2).trans ?_
    exact Finset.sum_congr rfl fun i _ =>
      ampLp_add (line_valid (h.1 i).1 _) (line_valid (h.1 i).2 _)
  simp_rw [he]
  refine continuous_finsetSum _ fun i _ => ?_
  have hc : Continuous fun a : Coord n => a i :=
    PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i
  exact ((line_continuous (h.1 i).1).comp
    (hc.comp (WithLp.continuous_fst 2 (Coord n) (Coord n)))).add
    ((line_continuous (h.1 i).2).comp
      (hc.comp (WithLp.continuous_snd 2 (Coord n) (Coord n))))

theorem planeAmp_phase {q p : Fin n → Amp} (h : Shift q p) (a b : PhaseSpace n) :
    ordinaryPhase (planeAmp q p a) (planeAmp q p b) = phase 1 ⟪quarter a, b⟫_ℝ := by
  have hω : (pairAmp (planeAmp q p a) (planeAmp q p b)).im = ⟪quarter a, b⟫_ℝ / 2 := by
    linarith [planeAmp_skew h a b]
  rw [ordinaryPhase, phase, hω]
  push_cast
  congr 1
  ring

section Physical

variable {c : Constants} {x : Realized c} (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
  (hboundary : x.θ.boundary = a.boundary S b) (w : Field x)

include hboundary

/-- The physical field acts by the identity at the zero plane point. -/
theorem planeW_zero (q p : Fin n → Amp) (v : x.H.E) : w.W (planeAmp q p 0) v = v := by
  obtain ⟨u, rfl⟩ := x.J.surjective v
  rw [planeAmp_zero, field_action x a S b hboundary w zero_amplitude, a.W_zero]

/-- The physical action is strongly continuous in the finite plane coordinates. -/
theorem planeW_continuous {q p : Fin n → Amp} (h : Shift q p) (v : x.H.E) :
    Continuous fun z : PhaseSpace n => w.W (planeAmp q p z) v := by
  obtain ⟨u, rfl⟩ := x.J.surjective v
  simp_rw [field_action x a S b hboundary w (planeAmp_valid h _)]
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (x.J.continuous.tendsto _).comp
    (a.W_tendsto S b (planeAmp_valid h) (planeAmp_valid h z)
      ((planeAmp_lp_continuous h).tendsto z) u)

/-- The physical plane action has the normalized Weyl multiplier of `PlaneMoves`. -/
theorem planeW_weyl {q p : Fin n → Amp} (h : Shift q p) (z y : PhaseSpace n) (v : x.H.E) :
    w.W (planeAmp q p z) (w.W (planeAmp q p y) v) =
      phase 1 ⟪quarter z, y⟫_ℝ • w.W (planeAmp q p (z + y)) v := by
  obtain ⟨u, rfl⟩ := x.J.surjective v
  rw [field_action x a S b hboundary w (planeAmp_valid h y),
    field_action x a S b hboundary w (planeAmp_valid h z),
    a.W_mul S b (planeAmp_valid h z) (planeAmp_valid h y),
    map_smul, ← planeAmp_add, ← field_action x a S b hboundary w (planeAmp_valid h (z + y)),
    planeAmp_phase h]

end Physical
end QG.Scalar.Fields
