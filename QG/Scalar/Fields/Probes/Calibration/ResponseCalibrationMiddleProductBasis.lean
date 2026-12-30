import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickBasis
import Mathlib.MeasureTheory.Integral.Pi

/-! Ordered physical words give the original product basis of active slots. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private castModes from QG.Boson.Removal.Pair.Lift
open private modesEquiv modeMeasure modesEquiv_preserving from QG.Boson.Removal.Modes
open private one_mode_pair from QG.Boson.Removal.Linear

variable {J : Type*} {I : J → Type*} (e : ∀ j, I j → Amp)

private theorem probe_cast_apply {d n : ℕ} (h : d = n) (z : Modes d) (i : Fin n) :
    (castModes h z).1 i = z.1 (Fin.cast h.symm i) ∧
      (castModes h z).2 i = z.2 (Fin.cast h.symm i) := by
  subst n
  exact ⟨rfl, rfl⟩

private theorem probe_split {n : ℕ} (z : Modes (n+1)) :
    (joinEquiv 1 n).symm (castModes (Nat.add_comm n 1) z) =
      ((fun _ => z.1 0, fun _ => z.2 0), (z.1 ∘ Fin.succ, z.2 ∘ Fin.succ)) := by
  apply (joinEquiv 1 n).injective
  rw [MeasurableEquiv.apply_symm_apply, joinEquiv_apply]
  have h {T : Type} (q : Fin (n+1) → T) (i : Fin (1+n)) :
      q (Fin.cast (Nat.add_comm 1 n) i) = Fin.append (fun _ => q 0) (q ∘ Fin.succ) i := by
    refine Fin.addCases (motive := fun j =>
      q (Fin.cast (Nat.add_comm 1 n) j) = Fin.append (fun _ => q 0) (q ∘ Fin.succ) j) ?_ ?_ i
    · intro a
      rw [Fin.append_left]
      exact congrArg q (Fin.ext (Fin.eq_zero a ▸ rfl))
    · intro a
      rw [Fin.append_right]
      exact congrArg q (Fin.ext (Nat.add_comm 1 a.val))
  exact Prod.ext (funext fun i => (probe_cast_apply _ _ _).1.trans (h z.1 i))
    (funext fun i => (probe_cast_apply _ _ _).2.trans (h z.2 i))

private theorem indexedProbe_one_prod (A : List (Σ j, I j)) (z : Modes A.length) :
    responseCalibrationIndexedProbe e 1 A z =
      ∏ i, conj (e (A.get i).1 (A.get i).2 (z.1 i) (z.2 i)) := by
  induction A with
  | nil => simp [responseCalibrationIndexedProbe]
  | cons a A ih =>
    simp only [responseCalibrationIndexedProbe, Function.comp_apply, responseCalibration_joinedProbe,
      probe_split,
      relativeEntry_countProbe, inner_zero_right, neg_zero, inv_one, Complex.ofReal_one]
    have hCis : cis 0 = 1 := by simp [cis]
    simp only [hCis, one_mul, ih]
    change _ = ∏ i : Fin (A.length+1),
      conj (e ((a :: A).get i).1 ((a :: A).get i).2 (z.1 i) (z.2 i))
    simp only [Fin.prod_univ_succ, List.get_cons_zero, Function.comp_apply]
    rfl

private theorem indexedModeProbe_one_prod {n : ℕ} (P : Fin n → Σ j, I j) (z : Modes n) :
    responseCalibrationIndexedModeProbe e 1 P z = ∏ i, conj (e (P i).1 (P i).2 (z.1 i) (z.2 i)) := by
  unfold responseCalibrationIndexedModeProbe
  rw [Function.comp_apply, indexedProbe_one_prod]
  let φ : Fin (List.ofFn P).length ≃ Fin n := finCongr List.length_ofFn
  refine Fintype.prod_equiv φ _ _ fun i => ?_
  rw [(probe_cast_apply _ _ _).1, (probe_cast_apply _ _ _).2, List.get_ofFn]
  rfl

private theorem mode_one_inner {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    (∫ z : Space3 × Component, conj (a z.1 z.2) * b z.1 z.2 ∂modeMeasure) =
      pairAmp a b := by
  have h := (modesEquiv_preserving 1).integral_comp'
    (fun z : Modes 1 => conj (modeProd a z) * modeProd b z)
  have hPi := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 1 => modeMeasure)
    (fun (_ : Fin 1) (z : Space3 × Component) => conj (a z.1 z.2) * b z.1 z.2)
  rw [Fin.prod_univ_one] at hPi
  have hEq : (fun z : Fin 1 → Space3 × Component => ∏ _i : Fin 1,
      conj (a (z _i).1 (z _i).2) * b (z _i).1 (z _i).2) =
      (fun z : Modes 1 => conj (modeProd a z) * modeProd b z) ∘ modesEquiv 1 := by
    funext z
    simp [modeProd, modesEquiv, MeasurableEquiv.arrowProdEquivProdArrow]
  rw [← hPi, hEq]
  exact h.trans (one_mode_pair ha hb)

/-- Inner products of ordered Cartesian probes separate into the original
one-particle amplitude inner products, including repeated annuli. -/
theorem responseCalibration_modeProbe_pair {n : ℕ} (he : ∀ j a, Amplitude (e j a))
    (P Q : Fin n → Σ j, I j) :
    (∫ z : Modes n, responseCalibrationIndexedModeProbe e 1 P z *
      conj (responseCalibrationIndexedModeProbe e 1 Q z) ∂dm n) =
      ∏ i, pairAmp (e (P i).1 (P i).2) (e (Q i).1 (Q i).2) := by
  rw [← (modesEquiv_preserving n).integral_comp']
  simp only [indexedModeProbe_one_prod, map_prod, RCLike.conj_conj,
    ← Finset.prod_mul_distrib]
  have hEq (z : Fin n → Space3 × Component) (i : Fin n) :
      ((modesEquiv n z).1 i, (modesEquiv n z).2 i) = z i := rfl
  simp_rw [show ∀ z i, (modesEquiv n z).1 i = (z i).1 from fun z i => congrArg Prod.fst (hEq z i),
    show ∀ z i, (modesEquiv n z).2 i = (z i).2 from fun z i => congrArg Prod.snd (hEq z i)]
  let f (i : Fin n) (z : Space3 × Component) :=
    conj (e (P i).1 (P i).2 z.1 z.2) * e (Q i).1 (Q i).2 z.1 z.2
  exact (integral_fintype_prod_eq_prod f (μ := fun _ => modeMeasure)).trans
    (Finset.prod_congr rfl fun i _ => mode_one_inner (he _ _) (he _ _))

private theorem wickKernel_one_rep (he : ∀ j a, Amplitude (e j a))
    {k l : ℕ} (P : Fin k → Σ j, I j) (Q : Fin l → Σ j, I j) :
    (responseCalibrationWickKernel e he 1 P Q : Modes l × Modes k → ℂ)
      =ᵐ[(dm l).prod (dm k)] fun z =>
        conj (responseCalibrationIndexedModeProbe e 1 Q z.1) *
          responseCalibrationIndexedModeProbe e 1 P z.2 := by
  have h :
      (responseCalibrationWickKernel e he 1 P Q : Modes l × Modes k → ℂ)
        =ᵐ[(dm l).prod (dm k)] fun z =>
          conj (responseCalibrationIndexedModeProbe e 1 Q z.1) *
            conj (conj (responseCalibrationIndexedModeProbe e 1 P z.2)) := by
    unfold responseCalibrationWickKernel
    exact MemLp.coeFn_toLp _
  exact h.mono fun z hz => by simpa only [RCLike.conj_conj] using hz

private theorem modeProbe_pair_eq (he : ∀ j a, Amplitude (e j a))
    [∀ j, DecidableEq (I j)]
    (ho : ∀ j a b, pairAmp (e j a) (e j b) = if a = b then 1 else 0)
    {n : ℕ} (P : Fin n → J) (u v : ∀ i, I (P i)) :
    (∫ z : Modes n, responseCalibrationIndexedModeProbe e 1 (fun i => ⟨P i, u i⟩) z *
      conj (responseCalibrationIndexedModeProbe e 1 (fun i => ⟨P i, v i⟩) z) ∂dm n) =
      if u = v then 1 else 0 := by
  classical
  rw [responseCalibration_modeProbe_pair e he]
  by_cases h : u = v
  · subst v
    simp [ho]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra! he'
      exact h (funext he')
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (ho _ _ _).trans (ite_eq_right hi)

/-- The actual ordered undivided Wick kernels are orthonormal. Repeated
annuli give distinct ordered tensor slots, with no multiplicity factor. -/
theorem responseCalibration_wickKernel_orthonormal (he : ∀ j a, Amplitude (e j a))
    [∀ j, DecidableEq (I j)]
    (ho : ∀ j a b, pairAmp (e j a) (e j b) = if a = b then 1 else 0)
    {k l : ℕ} (P : Fin k → J) (Q : Fin l → J) :
    Orthonormal ℂ (fun w : (∀ t, I (Q t)) × (∀ t, I (P t)) =>
      responseCalibrationWickKernel e he 1
        (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩)) := by
  classical
  rw [orthonormal_iff_ite]
  intro u v
  rw [L2.inner_def]
  let F (w : ∀ t, I (Q t)) := responseCalibrationIndexedModeProbe e 1 (fun t => ⟨Q t, w t⟩)
  let G (w : ∀ t, I (P t)) := responseCalibrationIndexedModeProbe e 1 (fun t => ⟨P t, w t⟩)
  have hSwap :
      (∫ z : Modes l × Modes k, ⟪(responseCalibrationWickKernel e he 1
          (fun t => ⟨P t, u.2 t⟩) (fun t => ⟨Q t, u.1 t⟩)) z,
        (responseCalibrationWickKernel e he 1
          (fun t => ⟨P t, v.2 t⟩) (fun t => ⟨Q t, v.1 t⟩)) z⟫_ℂ ∂(dm l).prod (dm k)) =
        ∫ z : Modes l × Modes k,
          (F u.1 z.1 * conj (F v.1 z.1)) * (G v.2 z.2 * conj (G u.2 z.2)) ∂(dm l).prod (dm k) := by
    apply integral_congr_ae
    filter_upwards [wickKernel_one_rep e he (fun t => ⟨P t, u.2 t⟩) (fun t => ⟨Q t, u.1 t⟩),
      wickKernel_one_rep e he (fun t => ⟨P t, v.2 t⟩) (fun t => ⟨Q t, v.1 t⟩)] with z hu hv
    simp only [RCLike.inner_apply', hu, hv, map_mul, RCLike.conj_conj, F, G]
    ring
  rw [hSwap, integral_prod_mul (fun z => F u.1 z * conj (F v.1 z))
    (fun z => G v.2 z * conj (G u.2 z))]
  dsimp only [F, G]
  rw [modeProbe_pair_eq e he ho Q, modeProbe_pair_eq e he ho P]
  by_cases h₁ : u.1 = v.1 <;> by_cases h₂ : v.2 = u.2 <;>
    simp [h₁, h₂, Prod.ext_iff, Ne.symm, Eq.symm]

end QG.Scalar.Fields
