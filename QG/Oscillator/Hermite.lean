import QG.ScalarModel.FitLaw

/-! Exposition, `eq:finite-W` and `eq:finite-H`. The polynomial model for finite Hermite
sums uses the unnormalized Gaussian. All identities in this file hold pointwise on the
whole space. -/

noncomputable section
open MvPolynomial
namespace QG.Oscillator
open ScalarModel

abbrev CorePoly (n : ℕ) := MvPolynomial (Fin n) ℂ

variable {n : ℕ} {hbar : ℝ}

/-- The common Gaussian factor, before normalizing in Lebesgue measure. -/
def gaussian (hbar : ℝ) (x : Coord n) : ℂ := Real.exp (-‖x‖ ^ 2 / (2 * hbar))

def polyAt (p : CorePoly n) (x : Coord n) : ℂ := eval (fun i => (x i : ℂ)) p

def realize (hbar : ℝ) : CorePoly n →ₗ[ℂ] Wave n where
  toFun p x := polyAt p x * gaussian hbar x
  map_add' p q := by ext x : 1; simp [polyAt, add_mul]
  map_smul' z p := by ext x : 1; simp [polyAt, smul_eq_C_mul, mul_assoc]

theorem realize_apply (p : CorePoly n) (x : Coord n) :
    realize hbar p x = polyAt p x * gaussian hbar x := rfl

theorem hermite_iff {f : Wave n} :
    Hermite hbar f ↔ ∃ p, f = realize hbar p :=
  ⟨fun ⟨p, hp⟩ => ⟨p, funext hp⟩, fun ⟨p, hp⟩ => ⟨p, congrFun hp⟩⟩

theorem realize_one : realize hbar (1 : CorePoly n) = gaussian hbar := by
  funext x
  simp [realize_apply, polyAt]

theorem gaussian_hermite : Hermite hbar (gaussian hbar : Wave n) :=
  hermite_iff.mpr ⟨1, realize_one.symm⟩

private theorem coord_deriv (i : Fin n) (x : Coord n) :
    HasFDerivAt (fun y : Coord n => (y i : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i)) x :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasFDerivAt

theorem polyAt_diff (p : CorePoly n) : Differentiable ℝ (polyAt p) := by
  unfold polyAt
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have hi : Differentiable ℝ (fun y : Coord n => (y i : ℂ)) := fun x =>
      (coord_deriv i x).differentiableAt
    simpa [Pi.mul_def] using hp.mul hi

theorem polyAt_deriv (p : CorePoly n) (x : Coord n) (i : Fin n) :
    fderiv ℝ (polyAt p) x (EuclideanSpace.single i 1) = polyAt (pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C z => unfold polyAt; simp
  | add p q hp hq =>
    have h : polyAt (p + q) = polyAt p + polyAt q := by ext y : 1; simp [polyAt]
    rw [h, fderiv_add (polyAt_diff p x) (polyAt_diff q x),
      add_apply, hp, hq]
    simp [polyAt]
  | mul_X p j hp =>
    have h : polyAt (p * X j) = polyAt p * (fun y : Coord n => (y j : ℂ)) := by
      ext y : 1
      simp [polyAt]
    rw [h, fderiv_mul (polyAt_diff p x) (coord_deriv j x).differentiableAt,
      (coord_deriv j x).fderiv, add_apply,
      smul_apply, smul_apply, hp]
    change polyAt p x * ((EuclideanSpace.single i (1 : ℝ) : Coord n) j : ℂ) +
      (x j : ℂ) * polyAt (pderiv i p) x = _
    simp only [polyAt, pderiv_mul, pderiv_X, Pi.single_apply, PiLp.single_apply,
      map_add, map_mul, eval_X]
    split <;> simp <;> ring

theorem gaussian_diff (hbar : ℝ) : Differentiable ℝ (gaussian hbar : Wave n) := by
  intro x
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).mul_const (2 * hbar)⁻¹).exp
  simp only [Pi.neg_apply, ← div_eq_mul_inv] at h
  exact (Complex.ofRealCLM.hasFDerivAt.comp x h).differentiableAt

theorem gaussian_deriv (hbar : ℝ) (x : Coord n) (i : Fin n) :
    fderiv ℝ (gaussian hbar) x (EuclideanSpace.single i 1) =
      -((x i : ℂ) / hbar) * gaussian hbar x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).mul_const (2 * hbar)⁻¹).exp
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x h
  simp only [Pi.neg_apply, ← div_eq_mul_inv] at hc
  rw [show gaussian hbar = Complex.ofRealCLM ∘
    (fun y : Coord n => Real.exp (-‖y‖ ^ 2 / (2 * hbar))) from rfl, hc.fderiv]
  simp [EuclideanSpace.inner_single_right]
  field_simp

theorem realize_diff (p : CorePoly n) : Differentiable ℝ (realize hbar p) :=
  (polyAt_diff p).mul (gaussian_diff hbar)

theorem hermite_diff {f : Wave n} (hf : Hermite hbar f) : Differentiable ℝ f := by
  obtain ⟨p, rfl⟩ := hermite_iff.mp hf
  exact realize_diff p

/-- Conjugation by the Gaussian sends momentum to i (X - ℏ ∂). -/
def polyOp (hbar : ℝ) (v : Variable n) : Module.End ℂ (CorePoly n) :=
  match v with
  | .inl i => LinearMap.mulLeft ℂ (X i)
  | .inr i => Complex.I • (LinearMap.mulLeft ℂ (X i) -
      (hbar : ℂ) • (pderiv i).toLinearMap)

theorem canonical_realize (hh : 0 < hbar) (v : Variable n) (p : CorePoly n) :
    canonical hbar v (realize hbar p) = realize hbar (polyOp hbar v p) := by
  funext x
  cases v with
  | inl i => simp [canonical, polyOp, realize_apply, polyAt, mul_assoc]
  | inr i =>
    change -Complex.I * hbar *
        fderiv ℝ (polyAt p * gaussian hbar) x (EuclideanSpace.single i 1) =
      realize hbar (Complex.I • (X i * p - (hbar : ℂ) • pderiv i p)) x
    rw [fderiv_mul (polyAt_diff p x) (gaussian_diff hbar x),
      add_apply, smul_apply,
      smul_apply, polyAt_deriv, gaussian_deriv hbar]
    simp only [realize_apply, polyAt, smul_eq_C_mul, smul_eq_mul, map_mul,
      map_sub, eval_C, eval_X]
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
    ring

theorem canonical_hermite (hh : 0 < hbar) (v : Variable n) {f : Wave n}
    (hf : Hermite hbar f) : Hermite hbar (canonical hbar v f) := by
  obtain ⟨p, rfl⟩ := hermite_iff.mp hf
  exact hermite_iff.mpr ⟨_, canonical_realize hh v p⟩

def polyWord (hbar : ℝ) (l : List (Variable n)) : Module.End ℂ (CorePoly n) :=
  (l.map (polyOp hbar)).prod

theorem foldr_realize (hh : 0 < hbar) (l : List (Variable n)) (p : CorePoly n) :
    l.foldr (canonical hbar) (realize hbar p) = realize hbar (polyWord hbar l p) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.foldr_cons, ih, canonical_realize hh]
    rfl

/-- Average over positions. Repeated letters retain their multiplicities. -/
def polyOrder (hbar : ℝ) (l : List (Variable n)) : Module.End ℂ (CorePoly n) :=
  (l.length.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin l.length),
    polyWord hbar (List.ofFn fun i => l[σ i])

theorem orderedMonomial_realize (hh : 0 < hbar) (l : List (Variable n)) (p : CorePoly n) :
    orderedMonomial hbar l (realize hbar p) = realize hbar (polyOrder hbar l p) := by
  funext x
  simp only [orderedMonomial, foldr_realize hh, polyOrder, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    div_eq_mul_inv]
  exact mul_comm _ _

theorem orderedMonomial_hermite (hh : 0 < hbar) (l : List (Variable n)) {f : Wave n}
    (hf : Hermite hbar f) : Hermite hbar (orderedMonomial hbar l f) := by
  obtain ⟨p, rfl⟩ := hermite_iff.mp hf
  exact hermite_iff.mpr ⟨_, orderedMonomial_realize hh l p⟩

def polyQuant (hbar : ℝ) (q : SymbolPoly n) : Module.End ℂ (CorePoly n) :=
  (q.map fun m => (m.1 : ℂ) • polyOrder hbar m.2).sum

theorem quantize_realize (hh : 0 < hbar) (q : SymbolPoly n) (p : CorePoly n) :
    quantize hbar q (realize hbar p) = realize hbar (polyQuant hbar q p) := by
  induction q with
  | nil => simp [polyQuant, quantize, funext_iff]
  | cons m q ih =>
    funext x
    change (m.1 : ℂ) * orderedMonomial hbar m.2 (realize hbar p) x +
      quantize hbar q (realize hbar p) x =
      realize hbar (((m.1 : ℂ) • polyOrder hbar m.2 + polyQuant hbar q) p) x
    rw [ih, orderedMonomial_realize hh]
    simp

theorem quantize_hermite (hh : 0 < hbar) (q : SymbolPoly n) {f : Wave n}
    (hf : Hermite hbar f) : Hermite hbar (quantize hbar q f) := by
  obtain ⟨p, rfl⟩ := hermite_iff.mp hf
  exact hermite_iff.mpr ⟨_, quantize_realize hh q p⟩

theorem momentum_gaussian (hh : 0 < hbar) (i : Fin n) (x : Coord n) :
    canonical hbar (.inr i) (gaussian hbar) x = Complex.I * x i * gaussian hbar x := by
  simp only [canonical, gaussian_deriv hbar]
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne']

theorem orderedMonomial_nil (hbar : ℝ) (f : Wave n) :
    orderedMonomial hbar [] f = f := by
  funext x
  simp [orderedMonomial]

theorem orderedMonomial_pair (hbar : ℝ) (v w : Variable n) (f : Wave n) (x : Coord n) :
    orderedMonomial hbar [v, w] f x =
      (canonical hbar v (canonical hbar w f) x + canonical hbar w (canonical hbar v f) x) / 2 := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have e := DFunLike.congr_fun h 0
    simp at e
  have h := Finset.eq_univ_of_card ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) (by
    simp [Fintype.card_perm, hne])
  simp only [orderedMonomial, List.length_cons, List.length_nil]
  rw [← h, Finset.sum_pair hne]
  norm_num [List.ofFn_succ, Fin.succ_zero_eq_one]

end QG.Oscillator
