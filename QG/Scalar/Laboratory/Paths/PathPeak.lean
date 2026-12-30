import QG.Canonical.PathAccess
import QG.Canonical.ChargeCeilings
import QG.Witness.Apparatus

/-! Coherent capped energy bounds for the unconditional path peak. -/

noncomputable section

open MeasureTheory NormedSpace
open scoped Classical ComplexConjugate ComplexOrder ENNReal InnerProductSpace
open QG.ScalarModel QG.Recognition QG.Canonical QG.Canonical.PathAccess
open QG.ScalarModel.Paths hiding encoding transfer reading readingCost
open QG.Canonical.Paths (encoding transfer reading readingCost)

namespace QG.Scalar.Laboratory.PathPeak

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c} {s : Canonical.Paths.Stored w R L}

private theorem read_finset_sum {H : Hilbert} {ι : Type*}
    (ρ : State H) (S : Finset ι) (f : ι → Op H) :
    ρ.read (∑ i ∈ S, f i) = ∑ i ∈ S, ρ.read (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [Density.read]
  | insert i S hi ih => simp [Finset.sum_insert hi, readAdd, ih]

/-- The logical quadratic form first combines amplitudes and then sums every flag. -/
theorem coherentField_apply {ι : Type} [Fintype ι] (M : Path → ι → Op s.H)
    (T : Op x.H) (v : Input.E) :
    ev v (coherentField s M T) = ∑ a,
      let C := ∑ i, v i • M i a
      s.blank.read (C.adjoint * s.J.left.pull T * C) := by
  have hketL (i : Path) : ⟪ket i, v⟫_ℂ = v i := by
    simp only [ket, EuclideanSpace.basisFun_inner]
  have hketR (i : Path) : ⟪v, ket i⟫_ℂ = conj (v i) := by
    rw [← inner_conj_symm, hketL]
  simp only [coherentField, ev, sum_apply, smul_apply, inner_sum, inner_smul_right,
    mu, outer, InnerProductSpace.rankOne_apply, hketL, hketR,
    ← ContinuousLinearMap.star_eq_adjoint, star_sum, star_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, read_finset_sum, readScale]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  change _ * (v j * conj (v i)) = v j * (conj (v i) * _)
  ring

private theorem density_bound {H : Hilbert} (ρ : State H) (A : Op H) {D : ℝ}
    (h : ∀ v : H.E, (ev v A).re ≤ D * ‖v‖ ^ 2) : (ρ.read A).re ≤ D := by
  have hread := Complex.hasSum_re (readSum ρ A)
  have hc := ρ.trace_one.mul_left D
  simpa only [mul_one] using hasSum_le (fun n => h (ρ.vec n)) hread hc

private theorem density_bound_of_unit {H : Hilbert} (ρ : State H) (A : Op H) {D : ℝ}
    (h : ∀ v : H.E, ‖v‖ ≤ 1 → (ev v A).re ≤ D) : (ρ.read A).re ≤ D := by
  apply density_bound ρ A
  intro v
  by_cases hv : v = 0
  · simp [hv, ev]
  have hu := norm_normalize hv
  have hn := QG.Witness.normalizedEntry v hv A
  rw [QG.Witness.pureRead] at hn
  change (⟪v, A v⟫_ℂ).re ≤ _
  rw [hn]
  simp only [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ hu.le) (sq_nonneg _)

/-- The positive spectral cap used in every field energy reading. -/
def energyCap (x : Realized c) (k : ℝ) : Op x.H :=
  x.D.energy.bounded (fun e => ↑(max 0 (min e k)))

private theorem cap_borel {k : ℝ} (hk : 0 < k) :
    IsBoundedBorel (fun e : ℝ => (↑(max 0 (min e k)) : ℂ)) := by
  simpa [ChargeCeilings.Kind.cap, clip, max_eq_right hk.le] using
    ChargeCeilings.Kind.cap_borel .positive k

private theorem positive_iff_quadratic {H : Hilbert} (T : Op H) :
    T.IsPositive ↔ ∀ v : H.E, 0 ≤ ⟪v, T v⟫_ℂ := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  apply forall_congr'
  intro v
  have he : ⟪v, T v⟫_ℂ = conj ⟪T v, v⟫_ℂ := (inner_conj_symm _ _).symm
  rw [he, Complex.nonneg_iff, Complex.conj_re, Complex.conj_im]
  constructor
  · rintro ⟨hr, hn⟩
    have hi := congrArg Complex.im hr
    exact ⟨hn, by simpa using hi.symm⟩
  · rintro ⟨hn, hi⟩
    have him : (⟪T v, v⟫_ℂ).im = 0 := by linarith
    exact ⟨Complex.ext rfl (by simpa using him.symm), hn⟩

/-- The bounded positive part of a spectral reading is positive on
every column, including a column of a cut-number test. -/
theorem spectralCap_positive {H : Hilbert} (A : Spectrum H) {k : ℝ}
    (hk : 0 < k) : (A.bounded (fun e => (↑(max 0 (min e k)) : ℂ))).IsPositive := by
  apply (positive_iff_quadratic _).2
  intro v
  rw [boundedDiag _ (cap_borel hk), integral_complex_ofReal]
  exact_mod_cast integral_nonneg (fun e : ℝ => le_max_left 0 (min e k))

private theorem cap_positive {k : ℝ} (hk : 0 < k) : (energyCap x k).IsPositive :=
  spectralCap_positive x.D.energy hk

private theorem channel_positive {H K : Hilbert} (J : Channel H K) {T : Op K}
    (hT : T.IsPositive) : (J.pull T).IsPositive := by
  have h : MatrixPositive (fun _ _ : Fin 1 => T) := by
    intro v
    simpa only [Fin.sum_univ_one] using
      (positive_iff_quadratic T).1 hT (v 0)
  apply (positive_iff_quadratic _).2
  intro v
  simpa only [Fin.sum_univ_one] using J.cp 1 (fun _ _ => T) h (fun _ => v)

private theorem read_conj_nonneg {H : Hilbert} (ρ : State H) {T : Op H}
    (hT : T.IsPositive) (M : Op H) : 0 ≤ ρ.read (M.adjoint * T * M) := by
  rw [Density.read]
  exact tsum_nonneg fun n => by
    change 0 ≤ ⟪ρ.vec n, M.adjoint (T (M (ρ.vec n)))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (positive_iff_quadratic T).1 hT _

private theorem coherentField_positive {ι : Type} [Fintype ι]
    (M : Path → ι → Op s.H) {T : Op x.H} (hT : T.IsPositive) :
    (coherentField s M T).IsPositive := by
  apply (positive_iff_quadratic _).2
  intro v
  change 0 ≤ ev v (coherentField s M T)
  rw [coherentField_apply]
  exact Finset.sum_nonneg fun a _ =>
    read_conj_nonneg s.blank (channel_positive s.J.left hT) (∑ i, v i • M i a)

private theorem ev_rankOne_self {H : Hilbert} (v u : H.E) :
    (ev v (InnerProductSpace.rankOne ℂ u u)).re = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  rw [ev, InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) v u,
    Complex.mul_conj, Complex.ofReal_re]
  exact (Complex.sq_norm _).symm

private theorem positive_diagonal_bound (A : Op Input) (ha : A.IsPositive)
    (v : Input.E) :
    (ev v A).re ≤ (∑ i : Path, (ev (ket i) A).re) * ‖v‖ ^ 2 := by
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 ha
  have he (z : Input.E) : (ev z (∑ i, InnerProductSpace.rankOne ℂ (u i) (u i))).re =
      ∑ i, ‖⟪u i, z⟫_ℂ‖ ^ 2 := by
    simp only [ev, sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => ev_rankOne_self z (u i)
  simp only [he]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin m)))]
  simp only [ket, (EuclideanSpace.basisFun Path ℂ).sum_sq_norm_inner_left, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private theorem coherentField_ket {ι : Type} [Fintype ι] (M : Path → ι → Op s.H)
    (T : Op x.H) (i : Path) :
    ev (ket i) (coherentField s M T) =
      ∑ a, s.blank.read ((M i a).adjoint * s.J.left.pull T * M i a) := by
  rw [coherentField_apply]
  congr 1
  funext a
  simp [ket, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The positive cap on a coherent superposition is bounded by the sum
of the four individual path charges. Each charge includes every output
flag on the same blank and the same prescribed prefix. -/
theorem coherentPrefix_le_of_path_charges {ι : Type} [Fintype ι]
    (M : Path → ι → Op s.H) {T : Op x.H} (hT : T.IsPositive)
    {v : Input.E} (hv : ‖v‖ ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (paths : ∀ i : Path,
      (∑ a, (s.blank.read ((M i a).adjoint * s.J.left.pull T * M i a)).re) ≤ D) :
    (∑ a, let C := ∑ i, v i • M i a
      (s.blank.read (C.adjoint * s.J.left.pull T * C)).re) ≤ 4 * D := by
  rw [← Complex.re_sum, ← coherentField_apply]
  apply (positive_diagonal_bound _ (coherentField_positive M hT) v).trans
  have hpaths : (∑ i : Path, (ev (ket i) (coherentField s M T)).re) ≤ 4 * D := by
    calc
      _ ≤ ∑ _ : Path, D := Finset.sum_le_sum fun i _ => by
        rw [coherentField_ket, Complex.re_sum]
        exact paths i
      _ = _ := by simp [Fintype.card_prod]
  exact (mul_le_mul_of_nonneg_right hpaths (sq_nonneg _)).trans
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hv))

/-- Pathwise cap bounds for all output flags give a complete export price
on arbitrary logical input, with one factor of four for the four paths. -/
theorem readingCost_of_path_charges {h : Path → Test} {wait D : ℝ} (hD : 0 ≤ D)
    (hL : 0 ≤ L) (paths : ∀ a b, fractions a → fractions b → ∀ i : Path, ∀ k > (0 : ℝ),
      (∑ y : Outcome, let M := reading s h wait a b i y
        (s.blank.read (M.adjoint * s.J.left.pull (energyCap x k) * M)).re) ≤ D * L) :
    readingCost s h wait (4 * D) := by
  intro a b ha hb v hv k hk
  rw [mul_assoc]
  exact coherentPrefix_le_of_path_charges (reading s h wait a b) (cap_positive hk)
    hv (mul_nonneg hD hL) (fun i => paths a b ha hb i k hk)

/-- The encoding transfer tests follow from the original endpoint law
and the separate path charges for both true energy and cut number. -/
theorem transfer_of_path_charges {D : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (g : gates w R L)
    (endpoint : ∀ i a k, encoding s 1 i a (s.blank.vec k) =
      if a = (0,0) then s.J.left.pull (unitaryOp (load w l r L 0 i)) (s.blank.vec k)
        else 0)
    (paths : ∀ t, fractions t → ∀ i : Path, ∀ k > (0 : ℝ),
      let charge := fun T : Op x.H => ∑ a : Path,
        let M := encoding s t i a
        (s.blank.read (M.adjoint * s.J.left.pull T * M)).re
      charge (energyCap x k) ≤ D * L ∧
        charge (pullOp x.J.symm (x.F.number.bounded (fun e => ↑(max 0 (min e k))))) ≤ D * L^2) :
    transfer s (4 * D) := by
  refine ⟨g, endpoint, ?_⟩
  intro t ht v hv k hk
  let N := x.F.number.bounded (fun e => (↑(max 0 (min e k)) : ℂ))
  have hN : (pullOp x.J.symm N).IsPositive := by
    apply (positive_iff_quadratic _).2
    intro a
    have h := (positive_iff_quadratic _).1 (spectralCap_positive x.F.number hk) (x.J.symm a)
    change 0 ≤ ⟪a, x.J (N (x.J.symm a))⟫_ℂ
    rw [← x.J.symm.inner_map_map, x.J.symm_apply_apply]
    exact h
  simp only [mul_assoc]
  exact ⟨coherentPrefix_le_of_path_charges (encoding s t) (cap_positive hk) hv
      (mul_nonneg hD hL) (fun i => (paths t ht i k hk).1),
    coherentPrefix_le_of_path_charges (encoding s t) hN hv
      (mul_nonneg hD (sq_nonneg L)) (fun i => (paths t ht i k hk).2)⟩

/-- Capwise bounds on each of the four paths control all logical densities. -/
theorem coherentField_mean_of_diagonal {ι : Type} [Fintype ι]
    (M : Path → ι → Op s.H) (ρ : State Input) {D : ℝ}
    (h : ∀ i k, 0 < k → (∑ a,
      s.blank.read ((M i a).adjoint * s.J.left.pull (energyCap x k) * M i a)).re ≤ D) :
    fieldMean (coherentField s M) ρ ≤ ENNReal.ofReal (4 * D) := by
  apply iSup_le
  intro ⟨k, hk⟩
  apply ENNReal.ofReal_le_ofReal
  apply density_bound ρ
  intro v
  apply (positive_diagonal_bound _ (coherentField_positive M (cap_positive hk)) v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    (∑ i : Path, (ev (ket i) (coherentField s M (energyCap x k))).re) ≤ (∑ _ : Path, D) :=
      Finset.sum_le_sum fun i _ => by rw [coherentField_ket]; exact h i k hk
    _ = 4 * D := by simp [Fintype.card_prod]

private theorem coherentField_mean_of_unit {ι : Type} [Fintype ι]
    (M : Path → ι → Op s.H) (ρ : State Input) {D : ℝ}
    (h : ∀ v : Input.E, ‖v‖ ≤ 1 → ∀ k > (0 : ℝ),
      (∑ a, let C := ∑ i, v i • M i a
        (s.blank.read (C.adjoint * s.J.left.pull (energyCap x k) * C)).re) ≤ D) :
    fieldMean (coherentField s M) ρ ≤ ENNReal.ofReal D := by
  apply iSup_le
  intro ⟨k, hk⟩
  apply ENNReal.ofReal_le_ofReal
  apply density_bound_of_unit ρ
  intro v hv
  rw [coherentField_apply, Complex.re_sum]
  exact h v hv k hk

theorem encoding_mean {B : ℝ} (h : transfer s B) (ρ : State Input)
    {t : Bool → ℝ} (ht : fractions t) :
    fieldMean (coherentField s (encoding s t)) ρ ≤ ENNReal.ofReal (B*L) :=
  coherentField_mean_of_unit _ ρ fun v hv k hk => (h.2.2 t ht v hv k hk).1

theorem reading_mean {B wait : ℝ} {h : Path → Test} (cost : readingCost s h wait B)
    (ρ : State Input) {a b : Bool → ℝ} (ha : fractions a) (hb : fractions b) :
    fieldMean (coherentField s (reading s h wait a b)) ρ ≤ ENNReal.ofReal (B*L) :=
  coherentField_mean_of_unit _ ρ fun v hv k hk => cost a b ha hb v hv k hk

private theorem diagonal_bound (f : Path → ℂ) {D : ℝ} (hf : ∀ i, (f i).re ≤ D)
    (v : Input.E) :
    (ev v (∑ i, f i • diag i)).re ≤ D * ‖v‖ ^ 2 := by
  have he (i : Path) : (ev v (f i • diag i)).re = (f i).re * ‖v i‖ ^ 2 := by
    rw [ev, smul_apply, inner_smul_right, diag, mu, outer,
      InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm (𝕜 := ℂ) (ket i) v,
      Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.normSq_eq_norm_sq, ← inner_conj_symm (𝕜 := ℂ) v (ket i),
      Complex.norm_conj, ket, EuclideanSpace.basisFun_inner]
  have hs : (ev v (∑ i, f i • diag i)).re = ∑ i, (ev v (f i • diag i)).re := by
    simp only [ev, sum_apply, inner_sum, Complex.re_sum]
  rw [hs, ← (EuclideanSpace.basisFun Path ℂ).sum_sq_norm_inner_right v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [he, EuclideanSpace.basisFun_inner]
    exact mul_le_mul_of_nonneg_right (hf i) (sq_nonneg _)

private theorem capped_read_le_mean {ρ : State x.H} {D k : ℝ} (hk : 0 < k)
    (h : MeanBound ρ x.D.energy D) : (ρ.read (energyCap x k)).re ≤ D :=
  (ENNReal.ofReal_le_ofReal_iff h.2).mp
    ((le_iSup (fun k : {k : ℝ // 0 < k} => ENNReal.ofReal (ρ.read (energyCap x k)).re)
      ⟨k, hk⟩).trans h.1)

theorem partial_mean {B : ℝ} {h : Path → Test} (cost : Gate.PrefixCost s h B)
    (ρ : State Input) {t : Bool → ℝ} (ht : fractions t) {e : ℝ} (he : e ∈ Set.Icc 0 1) :
    fieldMean (partialField s h t e) ρ ≤ ENNReal.ofReal (B*L) := by
  apply iSup_le
  intro ⟨k, hk⟩
  apply ENNReal.ofReal_le_ofReal
  apply density_bound ρ
  intro v
  unfold partialField
  apply diagonal_bound
  intro i
  obtain ⟨σ, reduced, price, _⟩ := cost.2.2.2 i t ht e he
  have hr := reduced (energyCap x k)
  simp only [Function.comp_apply, energyCap] at hr
  rw [← hr]
  exact capped_read_le_mean hk price

private theorem left_mul {H K N : Hilbert} (J : Split H K N) (A B : Op H) :
    J.left.pull (A * B) = J.left.pull A * J.left.pull B := by
  apply ContinuousLinearMap.ext_on J.full
  rintro _ ⟨v, z, rfl⟩
  simp only [mul_apply_eq_comp, J.first]

private theorem wait_commutes_cap (dt : ℝ) {k : ℝ} (hk : 0 < k) :
    Commute (energyCap x k) (unitaryOp (x.wait dt)) := by
  have hw (v : x.H.E) : unitaryOp (x.wait dt) v =
      x.D.energy.bounded (forward c.hbar dt) v :=
    x.D.wait dt v
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, hw, energyCap]
  rw [boundedMul _ (cap_borel hk) (forwardBB _ _), boundedMul _ (forwardBB _ _) (cap_borel hk),
    mul_comm]

private theorem pull_wait_cap (dt : ℝ) {k : ℝ} (hk : 0 < k) :
    pullOp (x.wait dt) (energyCap x k) = energyCap x k := by
  unfold pullOp
  rw [mul_assoc, (wait_commutes_cap dt hk).eq, ← mul_assoc]
  have hU : unitaryOp (x.wait dt).symm * unitaryOp (x.wait dt) = 1 := by
    ext v
    exact (x.wait dt).symm_apply_apply v
  rw [hU, one_mul]

private theorem export_zero (y : Outcome) :
    exportOp w R L 0 0 y = if y = (none, none) then 1 else 0 := by
  have hb (b : Bool) : (pathMeter w R L b).bounded (fun _ => 1) = 1 :=
    ContinuousLinearMap.ext (boundedOne _)
  have hz (b : Bool) : (pathMeter w R L b).bounded (fun _ => 0) = 0 := by
    apply operatorDiag
    intro v
    have h0 : IsBoundedBorel (fun _ : ℝ => (0 : ℂ)) :=
      ⟨measurable_const, 0, by simp⟩
    simp [boundedDiag _ h0]
  rcases y with ⟨a, b⟩
  cases a <;> cases b <;> simp [exportOp, extract, hb, hz]

private theorem wait_diagonal_eq (h : Path → Test) (dt : ℝ) (i : Path) {k : ℝ}
    (hk : 0 < k) :
    (∑ y : Outcome, s.blank.read ((reading s h dt 0 0 i y).adjoint *
      s.J.left.pull (energyCap x k) * reading s h dt 0 0 i y)) =
      s.blank.read (s.J.left.pull (pullOp (load w l r L h i) (energyCap x k))) := by
  let U := x.wait dt
  let V := load w l r L h i
  let ff : Outcome → Op s.H := fun y => if y = (none, none) then
    s.J.left.pull (unitaryOp U * unitaryOp V) else 0
  have hr : reading s h dt 0 0 i = ff := by
    funext y
    by_cases hy : y = (none, none)
    · simp [reading, export_zero, hy, ff, U, V]
    · simp [reading, export_zero, hy, ff]
  rw [hr, Finset.sum_eq_single (none, none)]
  · simp only [ff, ite_eq_left rfl]
    rw [← QG.Witness.pullAdjoint, ← left_mul, ← left_mul,
      ← ContinuousLinearMap.star_eq_adjoint, star_mul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm,
      show (unitaryOp V).adjoint = unitaryOp V.symm from V.adjoint_eq_symm]
    have hc : unitaryOp U.symm * energyCap x k * unitaryOp U = energyCap x k :=
      pull_wait_cap dt hk
    rw [show unitaryOp V.symm * unitaryOp U.symm * energyCap x k *
      (unitaryOp U * unitaryOp V) =
      unitaryOp V.symm * (unitaryOp U.symm * energyCap x k * unitaryOp U) * unitaryOp V by
        simp only [mul_assoc], hc]
    rfl
  · intro y _ hy
    simp [ff, hy, Density.read]
  · simp

private theorem jointLoad_legs (i : Path) :
    jointLoad l r i = legLoad l r (false, i.1) + legLoad l r (true, i.2) := by
  simp [jointLoad, legLoad, momentumPulse, smul_add]

/-- Wait evolution preserves every capped reading of a loaded basis path.
The bound therefore holds at any signed intermediate wait. -/
theorem wait_mean {B : ℝ} {h : Path → Test} (cost : Gate.PrefixCost s h B)
    (dt : ℝ) (ρ : State Input) :
    fieldMean (coherentField s (reading s h dt 0 0)) ρ ≤ ENNReal.ofReal (4 * (B*L)) := by
  apply coherentField_mean_of_diagonal
  intro i k hk
  rw [wait_diagonal_eq h dt i hk]
  obtain ⟨σ, reduced, price, _⟩ := cost.2.2.2 i 1
    (fun _ => Set.right_mem_Icc.mpr zero_le_one) 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hh : σ.read (energyCap x k) =
      s.blank.read (s.J.left.pull (pullOp (load w l r L h i) (energyCap x k))) := by
    simpa [Function.comp_apply, load, jointLoad_legs] using reduced (energyCap x k)
  rw [← hh]
  exact capped_read_le_mean hk price

/-- Price the same stock as the reached blank supplied by the reset. -/
theorem stock_mean {B₀ B : ℝ} {h : Path → Test} {rule : Admission.Rule x}
    (reset : ResetAt rule s B₀) (cost : Gate.PrefixCost s h B)
    (hL : 1 ≤ L) :
    reset.stock.mean x.D.energy ≤ ENNReal.ofReal (B*L) := by
  obtain ⟨σ, reduced, price⟩ := cost.2.2.1
  have hm : reset.stock.mean x.D.energy = σ.mean x.D.energy :=
    (fieldMean_eq reset.stockLaw).symm.trans (fieldMean_eq reduced)
  rw [hm]
  apply price.1.trans
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hB : 0 ≤ B := (div_nonneg_iff.mp price.2).resolve_right (fun h => hLp.not_ge h.2) |>.1
  exact ENNReal.ofReal_le_ofReal ((div_le_self hB hL).trans (le_mul_of_one_le_right hB hL))

/-- One scale-independent enlargement bounds the peak for every input density
and every signed wait for which the export-prefix cost is supplied. -/
theorem pathPeak_le {B₀ B wait : ℝ} {h : Path → Test} {rule : Admission.Rule x}
    (reset : ResetAt rule s B₀) (cost : Gate.PrefixCost s h B)
    (readingCost : Canonical.Paths.readingCost s h wait B)
    (hL : 1 ≤ L) (ρ : State Input) (field : State x.H)
    (hfield : MeanBound field x.D.energy (B*L)) :
    pathPeak s h wait reset.stock field ρ ≤ ENNReal.ofReal (4 * (B*L)) := by
  have hbudget : ENNReal.ofReal (B*L) ≤ ENNReal.ofReal (4 * (B*L)) :=
    ENNReal.ofReal_le_ofReal (by linarith [hfield.2])
  unfold pathPeak
  simp only [sup_le_iff]
  exact ⟨⟨⟨⟨⟨(stock_mean reset cost hL).trans hbudget, hfield.1.trans hbudget⟩,
    iSup_le fun t => (encoding_mean cost.2.1 ρ t.property).trans hbudget⟩,
    iSup_le fun t => iSup_le fun e => (partial_mean cost ρ t.property e.property).trans hbudget⟩,
    iSup_le fun u => wait_mean cost (u.val * wait) ρ⟩,
    iSup_le fun a => iSup_le fun b => (reading_mean readingCost ρ a.property b.property).trans hbudget⟩

/-- Supply the peak conjunct on the very channel and field marginal carrying
the granted signed debit. The reached states and prescription grant are premises. -/
theorem supplied_of_grant {B₀ B b τ : ℝ} {h : Path → Test}
    {rule : Admission.Rule x} {Y : Hilbert} (ports : Split Out s.H Y)
    (actual : Pull Input Y) (reset : ResetAt rule s B₀) (cost : Gate.PrefixCost s h B)
    (reading : readingCost s h (τ/L+b) B) (hL : 1 ≤ L)
    (reached : ∀ ρ : State Input, ∃ σ field,
      Reduced actual ρ σ ∧ Reduced (ports.right.pull ∘ s.J.left.pull) σ field ∧
        MeanBound field x.D.energy (B*L))
    (grant : ∀ (ρ : State Input) σ field, Reduced actual ρ σ →
      Reduced (ports.right.pull ∘ s.J.left.pull) σ field →
      rule.external (pathCommand R L h (τ/L+b)) reset.stock ρ actual
        (pathPeak s h (τ/L+b) reset.stock field ρ).toReal
        (stateMean field x.D.energy - stateMean reset.stock x.D.energy)) :
    ∀ ρ : State Input, ∃ σ field,
      Reduced actual ρ σ ∧ Reduced (ports.right.pull ∘ s.J.left.pull) σ field ∧
        MeanBound field x.D.energy ((4*B)*L) ∧
        pathPeak s h (τ/L+b) reset.stock field ρ ≤ ENNReal.ofReal ((4*B)*L) ∧
        rule.external (pathCommand R L h (τ/L+b)) reset.stock ρ actual
          (pathPeak s h (τ/L+b) reset.stock field ρ).toReal
          (stateMean field x.D.energy - stateMean reset.stock x.D.energy) := by
  intro ρ
  obtain ⟨σ, field, reduced, marginal, hfield⟩ := reached ρ
  have hbudget : B * L ≤ (4*B)*L := by rw [mul_assoc]; linarith [hfield.2]
  refine ⟨σ, field, reduced, marginal,
    ⟨hfield.1.trans (ENNReal.ofReal_le_ofReal hbudget), hfield.2.trans hbudget⟩,
    ?_, grant ρ σ field reduced marginal⟩
  rw [mul_assoc]
  exact pathPeak_le reset cost reading hL ρ field hfield

end QG.Scalar.Laboratory.PathPeak
