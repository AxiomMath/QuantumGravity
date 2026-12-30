import QG.Scalar.Laboratory.Communication.Controllers.ShiftStrand
import QG.Scalar.Laboratory.Controls.StockState

/-! The coherent product expansion for displacements of finitely many
working axes in a larger occupation decomposition. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Fields
open private coherentProduct_hasSum from QG.Scalar.Laboratory.Controls.StockState
open private ampLp_finite_sum real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane

private def putLevels {α : Type} : {n : ℕ} → (Fin n → α) → (Fin n → ℕ) → (α → ℕ) → α → ℕ
  | 0, _, _, b => b
  | _ + 1, e, d, b => changeNumber (putLevels (e ∘ Fin.succ) (d ∘ Fin.succ) b) (e 0) (d 0)

private theorem putLevels_outside {α : Type} {n : ℕ} (e : Fin n → α)
    (d : Fin n → ℕ) (b : α → ℕ) {j : α} (hj : j ∉ Set.range e) :
    putLevels e d b j = b j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : j ≠ e 0 := fun h => hj ⟨0, h.symm⟩
    have hs : j ∉ Set.range (e ∘ Fin.succ) := fun ⟨i, hi⟩ => hj ⟨i.succ, hi⟩
    rw [putLevels, changeNumber, Function.update_of_ne h0, ih _ _ hs]

private theorem putLevels_axis {α : Type} {n : ℕ} (e : Fin n → α) (he : Function.Injective e)
    (d : Fin n → ℕ) (b : α → ℕ) (i : Fin n) : putLevels e d b (e i) = d i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [putLevels, changeNumber, Function.update_self]
    · have hk : e k.succ ≠ e 0 := fun h => Fin.succ_ne_zero k (he h)
      rw [putLevels, changeNumber, Function.update_of_ne hk]
      exact ih (e ∘ Fin.succ) (he.comp (Fin.succ_injective n)) (d ∘ Fin.succ) k

private theorem coherent_columns_summable {H : Hilbert} {ι α : Type} [Fintype ι]
    (D : Columns H α) (f : (ι → ℕ) → α) (hf : Function.Injective f)
    (a : ι → ℝ) (v : D.rem.E) :
    Summable (fun d : ι → ℕ => (∏ i, coherentCoefficient (a i) (d i)) • D.V (f d) v) := by
  let V : (ι → ℕ) → D.rem.E →ₗᵢ[ℂ] H.E := fun d => D.V (f d)
  have hV : OrthogonalFamily ℂ (fun _ : ι → ℕ => D.rem.E) V :=
    fun d e hde => D.orthogonal _ _ (fun h => hde (hf h))
  let g : (ι → ℕ) → D.rem.E := fun d => (∏ i, coherentCoefficient (a i) (d i)) • v
  have hSq : HasSum (fun d => ‖g d‖ ^ 2) (‖v‖ ^ 2) := by
    simpa only [g, norm_smul, mul_pow, one_mul] using
      (coherentProduct_hasSum a).mul_right (‖v‖ ^ 2)
  let z : lp (fun _ : ι → ℕ => D.rem.E) 2 := ⟨g, memℓp_gen (by simpa using hSq.summable)⟩
  have hSum := hV.hasSum_linearIsometry z
  change HasSum (fun d => V d (g d)) _ at hSum
  simpa only [V, g, map_smul] using hSum.summable

private theorem momentum_sum_compose {c : Constants} {x : Realized c}
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (w : Field x) {ι κ : Type} {q p : ι → Amp} (h : Shift q p) (a : ι → ℝ)
    (i : ι) (e : κ → ι) (s : Finset κ) (v : x.H.E) :
    w.W ((-a i) • p i) (w.W (∑ j ∈ s, (-a (e j)) • p (e j)) v) =
      w.W (((-a i) • p i) + ∑ j ∈ s, (-a (e j)) • p (e j)) v := by
  let f := (-a i) • p i
  let g (j : κ) := (-a (e j)) • p (e j)
  have hf : Amplitude f := line_valid (h.1 i).2 _
  have hg (j : κ) : Amplitude (g j) := line_valid (h.1 (e j)).2 _
  have hp (j : κ) : (pairAmp f (g j)).im = 0 := by
    simp only [f, g, real_smul_amp, pair_smul_left, pair_smul_right, Complex.conj_ofReal,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, (h.2 i (e j)).2.1,
      zero_mul, mul_zero, add_zero]
  have hs : (pairAmp f (∑ j ∈ s, g j)).im = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [pairAmp]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, pair_add_right (hg j) (ampLp_finite_sum _ _ hg).1 hf,
        Complex.add_im, hp, ih, zero_add]
  have hgs := (ampLp_finite_sum s g hg).1
  obtain ⟨u, rfl⟩ := x.J.surjective v
  change w.W f (w.W (∑ j ∈ s, g j) (x.J u)) = w.W (f + ∑ j ∈ s, g j) (x.J u)
  rw [field_action x σ S β hx w hgs, field_action x σ S β hx w hf,
    field_action x σ S β hx w (amplitude_add hf hgs), σ.W_mul S β hf hgs,
    ordinaryPhase, hs, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]

set_option maxHeartbeats 600000 in
private theorem physical_fin_shift_hasSum {c : Constants} {x : Realized c}
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (w : Field x) {ι α : Type} {q p : ι → Amp} (h : Shift q p)
    (D : Columns x.H (α → ℕ)) (axis : ι ↪ α)
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (w.Φ (q i)) (w.Φ (p i)) (axis i))
    (b : α → ℕ) (v : D.rem.E) (hb : ∀ i, b (axis i) = 0) (a : ι → ℝ)
    {n : ℕ} (e : Fin n → ι) (he : Function.Injective e) :
    HasSum (fun d : Fin n → ℕ => (∏ i, coherentCoefficient (a (e i)) (d i)) •
      D.V (putLevels (axis ∘ e) d b) v)
      (w.W (∑ i, (-a (e i)) • p (e i)) (D.V b v)) := by
  induction n with
  | zero =>
    have h0 : w.W 0 (D.V b v) = D.V b v := by
      obtain ⟨u, hu⟩ := x.J.surjective (D.V b v)
      rw [← hu, field_action x σ S β hx w zero_amplitude, σ.W_zero]
    simp [putLevels, h0]
  | succ n ih =>
    let tail := e ∘ Fin.succ
    let r := e 0
    let Q := unitaryOp (w.W ((-a r) • p r))
    let coeff (d : Fin n → ℕ) := ∏ i, coherentCoefficient (a (tail i)) (d i)
    let base (d : Fin n → ℕ) := putLevels (axis ∘ tail) d b
    let F (d : Fin (n + 1) → ℕ) :=
      (∏ i, coherentCoefficient (a (e i)) (d i)) • D.V (putLevels (axis ∘ e) d b) v
    let E := (Equiv.prodComm (Fin n → ℕ) ℕ).trans (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ))
    have hOuter := Q.hasSum (ih tail (he.comp (Fin.succ_injective n)))
    change HasSum (fun d : Fin n → ℕ => Q (coeff d • D.V (base d) v)) _ at hOuter
    have hInner (d : Fin n → ℕ) :
        HasSum (fun k : ℕ => F (E (d, k))) (Q (coeff d • D.V (base d) v)) := by
      have hr : axis r ∉ Set.range (axis ∘ tail) := by
        rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j (he (axis.injective hj))
      have hVac : base d (axis r) = 0 :=
        (putLevels_outside (axis ∘ tail) d b hr).trans (hb r)
      have hs := physical_strand_shift_hasSum σ S β hx w h D (hD r) (base d) v hVac (a r)
      rw [map_smul]
      have hl := ((coeff d) • ContinuousLinearMap.id ℂ x.H.E).hasSum hs
      apply hl.congr_fun
      intro k
      let levels := Fin.cons (α := fun _ : Fin (n + 1) => ℕ) k d
      change ((∏ i, coherentCoefficient (a (e i)) (levels i)) •
        D.V (putLevels (axis ∘ e) levels b) v) =
          coeff d • (coherentCoefficient (a r) k • D.V (changeNumber (base d) (axis r) k) v)
      rw [Fin.prod_univ_succ, putLevels]
      simp only [levels, Fin.cons_zero, Fin.cons_succ, mul_smul]
      exact smul_comm _ _ _
    have hInject : Function.Injective (fun d : Fin (n + 1) → ℕ => putLevels (axis ∘ e) d b) := by
      intro d d' hh
      funext i
      have hi := congrFun hh (axis (e i))
      change putLevels (axis ∘ e) d b ((axis ∘ e) i) =
        putLevels (axis ∘ e) d' b ((axis ∘ e) i) at hi
      rwa [putLevels_axis _ (axis.injective.comp he), putLevels_axis _ (axis.injective.comp he)] at hi
    have hF : Summable F :=
      coherent_columns_summable D (fun d : Fin (n + 1) → ℕ => putLevels (axis ∘ e) d b) hInject (a ∘ e) v
    have hProd : Summable (fun p : (Fin n → ℕ) × ℕ => F (E p)) := E.summable_iff.mpr hF
    have hInnerEq (d : Fin n → ℕ) : (∑' k, F (E (d, k))) =
        Q (coeff d • D.V (base d) v) := (hInner d).tsum_eq
    have hEq : (∑' d, F d) = w.W (∑ i, (-a (e i)) • p (e i)) (D.V b v) := by
      rw [← E.tsum_eq F, hProd.tsum_prod' (fun d => (hInner d).summable)]
      simp only [hInnerEq]
      rw [hOuter.tsum_eq, Fin.sum_univ_succ]
      exact momentum_sum_compose σ S β hx w h a r tail Finset.univ (D.V b v)
    rw [← hEq]
    exact hF.hasSum

/-- A simultaneous physical shift of the finite working axes gives the
product coherent coefficients on the corresponding columns. The occupation
family may have any fixed complement, and the residual vector is arbitrary. -/
theorem physical_working_shift_hasSum {c : Constants} {x : Realized c}
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (w : Field x) {ι α : Type} [Fintype ι] {q p : ι → Amp} (h : Shift q p)
    (D : Columns x.H (α → ℕ)) (axis : ι ↪ α)
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (w.Φ (q i)) (w.Φ (p i)) (axis i))
    (f : (ι → ℕ) → α → ℕ) (hAxis : ∀ d i, f d (axis i) = d i)
    (hOther : ∀ d j, j ∉ Set.range axis → f d j = f 0 j)
    (v : D.rem.E) (a : ι → ℝ) :
    HasSum (fun d : ι → ℕ => (∏ i, coherentCoefficient (a i) (d i)) • D.V (f d) v)
      (w.W (∑ i, (-a i) • p i) (D.V (f 0) v)) := by
  let e := (Fintype.equivFin ι).symm
  have hZero (i : ι) : f 0 (axis i) = 0 := hAxis 0 i
  have hs := physical_fin_shift_hasSum σ S β hx w h D axis hD (f 0) v hZero a e e.injective
  have hSum : (∑ i, (-a (e i)) • p (e i)) = ∑ i, (-a i) • p i :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hSum] at hs
  let E := Equiv.arrowCongr e (Equiv.refl ℕ)
  apply E.hasSum_iff.mp
  apply hs.congr_fun
  intro d
  have hProd : (∏ i, coherentCoefficient (a (e i)) (d i)) =
      ∏ i, coherentCoefficient (a i) (E d i) := by
    apply Fintype.prod_equiv e
    intro i
    change coherentCoefficient (a (e i)) (d i) =
      coherentCoefficient (a (e i)) (d (e.symm (e i)))
    rw [e.symm_apply_apply]
  have hOcc : putLevels (axis ∘ e) d (f 0) = f (E d) := by
    funext j
    by_cases hj : j ∈ Set.range axis
    · obtain ⟨i, rfl⟩ := hj
      have hi := putLevels_axis (axis ∘ e) (axis.injective.comp e.injective) d (f 0) (e.symm i)
      rw [Function.comp_apply, e.apply_symm_apply] at hi
      rw [hi, hAxis]
      rfl
    · have hne : j ∉ Set.range (axis ∘ e) := fun ⟨i, hi⟩ => hj ⟨e i, hi⟩
      exact (putLevels_outside _ _ _ hne).trans (hOther (E d) j hj).symm
  simp only [Function.comp_apply, hProd, hOcc]

end QG.Scalar.Measurements.Laboratory
