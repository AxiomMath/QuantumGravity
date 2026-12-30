import QG.Boson.Cylinder
import QG.Canonical.BlackHoles.CompactModes
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickPhase
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalMarkedKernel

/-! Comparison of the two terminal Wick phases on the original reached
number graph. The state-specific quadratic moment is measured before
either unitary is applied. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology
open QG.ScalarModel QG.Boson QG.Recognition QG.Canonical.CompactModes

namespace QG.Scalar.Evaporation.TerminalPhaseGraph

variable {H : Hilbert} (S : Sectors H) (b : WhiteBasis)

set_option maxHeartbeats 400000

/-- The joint cylinder estimate uses the actual vector's spectral measure. -/
theorem cylinder_sub_sq_le {n : ℕ} {p q : (Fin n → ℝ) → ℝ}
    (hp : Measurable p) (hq : Measurable q) (t : ℝ) (v : H.E)
    (hi : Integrable (fun y => (p y - q y) ^ 2) ((S.joint b n).law v)) :
    ‖S.cylinder b hp t v - S.cylinder b hq t v‖ ^ 2 ≤
      t ^ 2 * ∫ y, (p y - q y) ^ 2 ∂(S.joint b n).law v := by
  let _ := (S.joint b n).finite v
  rw [S.cylinder_apply, S.cylinder_apply, bounded_sub_sq _
    (bb_comp (waveBB t) hp) (bb_comp (waveBB t) hq), ← integral_const_mul]
  apply integral_mono
  · exact sqInt ((bbLp ((S.joint b n).law v) (bb_comp (waveBB t) hp)).sub
      (bbLp ((S.joint b n).law v) (bb_comp (waveBB t) hq)))
  · exact hi.const_mul _
  intro y
  have h := pow_le_pow_left₀ (norm_nonneg _) (wave_sub_bound t (p y) (q y)) 2
  rwa [mul_pow, sq_abs, sq_abs] at h

/-- The same squared polynomial budget bounds the complete column,
with the absolute phase parameter as the only additional factor. -/
theorem cylinder_sub_le {n : ℕ} {p q : (Fin n → ℝ) → ℝ}
    (hp : Measurable p) (hq : Measurable q) (t : ℝ) (v : H.E) {D : ℝ}
    (hD : 0 ≤ D) (hi : Integrable (fun y => (p y - q y) ^ 2) ((S.joint b n).law v))
    (hBudget : (∫ y, (p y - q y)^2 ∂(S.joint b n).law v) ≤ D ^ 2) :
    ‖S.cylinder b hp t v - S.cylinder b hq t v‖ ≤ |t| * D := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) hD)).mp
  rw [mul_pow, sq_abs]
  exact (cylinder_sub_sq_le S b hp hq t v hi).trans
    (mul_le_mul_of_nonneg_left hBudget (sq_nonneg t))

/-- The strong limits of the literal ordered cylinders inherit the
unprojected versus projected phase error on the canonical graph. -/
theorem phase_sub_le {c : Constants} {x : Realized c} (S : Sectors x.H)
    (p q : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (hp : ∀ n, Measurable (p n)) (hq : ∀ n, Measurable (q n)) (t : ℝ)
    (P Q : Unitary x.H x.H) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ v, Tendsto (fun n => S.cylinder b (hp n) t v) atTop (𝓝 (P v)))
    (hQ : ∀ v, Tendsto (fun n => S.cylinder b (hq n) t v) atTop (𝓝 (Q v)))
    (hMoment : ∀ v K, numberGraph x v K → ∀ n,
      Integrable (fun y => (p n y - q n y) ^ 2) ((S.joint b n).law v) ∧
      (∫ y, (p n y - q n y) ^ 2 ∂(S.joint b n).law v) ≤ (ε * K) ^ 2) :
    ∀ v K, numberGraph x v K → ‖P v - Q v‖ ≤ (|t| * ε) * K := by
  intro v K hv
  rw [mul_assoc]
  apply le_of_tendsto' ((hP v).sub (hQ v)).norm
  intro n
  exact cylinder_sub_le S b (hp n) (hq n) t v (mul_nonneg hε hv.1)
    (hMoment v K hv n).1 (hMoment v K hv n).2

/-- All bounded functions of finitely many local commuting white coordinates
are local. The premise is each real linear combination of those coordinates,
as tested by the characteristic-function functional calculus. -/
theorem cylinder_mem_generated {M : Algebra H} (J : Unitary H H) {n : ℕ}
    {p : (Fin n → ℝ) → ℝ} (hp : Measurable p) (t : ℝ)
    (hLocal : ∀ a : Fin n → ℝ,
      J.conjStarAlgEquiv (unitaryOp (S.M (assemble b a))) ∈ generated M) :
    J.conjStarAlgEquiv (unitaryOp (S.cylinder b hp t)) ∈ generated M := by
  intro X hX
  let T : Op H := J.symm.conjStarAlgEquiv X
  have hComm (a : Fin n → ℝ) (v : H.E) :
      T ((S.joint b n).bounded (gaussChar a) v) = (S.joint b n).bounded (gaussChar a) (T v) := by
    rw [S.joint_M, S.joint_M]
    have h := DFunLike.congr_fun ((hLocal a X hX).symm.eq) (J v)
    change X (J (S.M (assemble b a) (J.symm (J v)))) =
      J (S.M (assemble b a) (J.symm (X (J v)))) at h
    rw [J.symm_apply_apply] at h
    exact (congrArg J.symm h).trans (J.symm_apply_apply _)
  have hPhase := character_intertwine (S.joint b n) (S.joint b n) T hComm
    (bb_comp (waveBB t) hp)
  show J.conjStarAlgEquiv (unitaryOp (S.cylinder b hp t)) * X =
    X * J.conjStarAlgEquiv (unitaryOp (S.cylinder b hp t))
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg J (hPhase (J.symm v))
  change J (J.symm (X (J (S.cylinder b hp t (J.symm v))))) =
    J (S.cylinder b hp t (J.symm (X (J (J.symm v))))) at h
  change J (S.cylinder b hp t (J.symm (X v))) = X (J (S.cylinder b hp t (J.symm v)))
  rw [J.apply_symm_apply, J.apply_symm_apply] at h
  exact h.symm

/-- Every strong limit of the actual bounded projected phases stays
in the generated algebra on the same physical Hilbert space. -/
theorem strong_phase_mem {M : Algebra H} {U : Unitary H H} (V : ℕ → Unitary H H)
    (hV : ∀ n, unitaryOp (V n) ∈ generated M)
    (hU : ∀ v, Tendsto (fun n => V n v) atTop (𝓝 (U v))) : unitaryOp U ∈ generated M := by
  intro T hT
  show unitaryOp U * T = T * unitaryOp U
  apply ContinuousLinearMap.ext
  intro v
  change U (T v) = T (U v)
  apply tendsto_nhds_unique (hU (T v))
  exact ((T.continuous.tendsto (U v)).comp (hU v)).congr fun n =>
    (DFunLike.congr_fun (hV n T hT).eq v).symm

open QG.Scalar.Laboratory
open QG.Scalar.Binding.ReceiptWickPhase (exists_prefix_phase)
open TerminalMarkedProjection TerminalMarkedKernel TerminalShiftProjection
open private wickCubic_sub from QG.Scalar.Laboratory.Resets.FiniteResetPolynomial
open private center center_eq_wick from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickPhase
open private eval_sub from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalMarkedProjection

abbrev WhiteTensor := Tensor3 ↥realFrameSpace

/-- The ordered white coefficients of the actual Hilbert tensor. -/
def tensorCoeff (T : WhiteTensor) (b : WhiteBasis) (i j k : ℕ) : ℝ :=
  eval T (b i) (b j) (b k)

/-- The finite cylinder uses the ordered, centered Wick polynomial. -/
def tensorPoly (T : WhiteTensor) (b : WhiteBasis) (n : ℕ) : (Fin n → ℝ) → ℝ :=
  wickCubicPrefix (tensorCoeff T b) n

theorem tensorPoly_measurable (T : WhiteTensor) (n : ℕ) : Measurable (tensorPoly T b n) :=
  wickCubic_measurable _

private theorem tensorCoeff_sub (T U : WhiteTensor) (i j k : ℕ) :
    tensorCoeff (T - U) b i j k = tensorCoeff T b i j k - tensorCoeff U b i j k :=
  eval_sub T U _ _ _

/-- Both phases are compared in the same basis and with the same covariance
subtractions. Their pointwise difference is the Wick polynomial of the
literal residual tensor. -/
theorem tensorPoly_sub (T U : WhiteTensor) (n : ℕ) (y : Fin n → ℝ) :
    tensorPoly T b n y - tensorPoly U b n y = tensorPoly (T - U) b n y := by
  let B (i j k : Fin n) := tensorCoeff T b i.val j.val k.val
  let D (i j k : Fin n) := tensorCoeff U b i.val j.val k.val
  exact (wickCubic_sub B D y).trans (congrArg (fun A => wickCubic A y)
    (funext fun i => funext fun j => funext fun k => (tensorCoeff_sub b T U i.val j.val k.val).symm))

private theorem tensorCoeff_square_le (T : WhiteTensor) (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, tensorCoeff T b i j k ^ 2) ≤ ‖T‖ ^ 2 := by
  let e : Fin n → realFrameSpace := fun i => b i.val
  have hb : Orthonormal ℝ e := b.orthonormal.comp Fin.val Fin.val_injective
  have h : (∑ i : Fin n × Fin n × Fin n,
      tensorCoeff T b i.1.val i.2.1.val i.2.2.val ^ 2) ≤ ‖T‖ ^ 2 := by
    simpa only [tsum_fintype, e, tensorCoeff] using (wick_coefficients_sq_summable e hb T).2
  simpa only [Fintype.sum_prod_type] using h

/-- The residual polynomial's vacuum second moment is bounded at every
white prefix by six times the squared tensor norm. -/
theorem tensorPoly_vacuum_sq_le (T : WhiteTensor) (hT : CubicSymmetric (tensorCoeff T b))
    (n : ℕ) :
    Integrable (fun y => tensorPoly T b n y ^ 2) ((S.joint b n).law S.vac) ∧
      (∫ y, tensorPoly T b n y ^ 2 ∂(S.joint b n).law S.vac) ≤ 6 * ‖T‖ ^ 2 := by
  rw [S.joint_vac]
  have hm : MemLp (tensorPoly T b n) 2 (gaussLaw 0) := wickCubic_memLp _
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm, ?_⟩
  unfold tensorPoly wickCubicPrefix
  rw [wickCubic_sq _ ⟨fun i j k => hT.1 i.val j.val k.val,
    fun i j k => hT.2 i.val j.val k.val⟩]
  exact mul_le_mul_of_nonneg_left (tensorCoeff_square_le b T n) (by norm_num)

private theorem exists_tensorPhase (T : WhiteTensor) (hT : CubicSymmetric (tensorCoeff T b))
    (t : ℝ) : ∃ V : Unitary H H, ∀ v,
      Tendsto (fun n => S.cylinder b (tensorPoly_measurable b T n) t v) atTop (𝓝 (V v)) :=
  exists_prefix_phase S b (tensorCoeff T b) hT
    (wick_coefficients_sq_summable b b.orthonormal T).1 t

private def tensorPhase (T : WhiteTensor) (hT : CubicSymmetric (tensorCoeff T b))
    (t : ℝ) : Unitary H H :=
  (exists_tensorPhase S b T hT t).choose

private theorem tensorPhase_limit (T : WhiteTensor) (hT : CubicSymmetric (tensorCoeff T b))
    (t : ℝ) (v : H.E) :
    Tendsto (fun n => S.cylinder b (tensorPoly_measurable b T n) t v) atTop
      (𝓝 (tensorPhase S b T hT t v)) :=
  (exists_tensorPhase S b T hT t).choose_spec v

private theorem tensorCoeff_of_eval_symm (T : WhiteTensor)
    (h₁ : ∀ x y z, eval T x y z = eval T y x z)
    (h₂ : ∀ x y z, eval T x y z = eval T x z y) :
    CubicSymmetric (tensorCoeff T b) :=
  ⟨fun i j k => h₁ (b i) (b j) (b k), fun i j k => h₂ (b i) (b j) (b k)⟩

private theorem tensorCoeff_cut_symm (T : WhiteTensor) (Q : realFrameSpace →L[ℝ] realFrameSpace)
    (h₁ : ∀ x y z, eval T x y z = eval T y x z)
    (h₂ : ∀ x y z, eval T x y z = eval T x z y) :
    CubicSymmetric (tensorCoeff (map3 Q Q Q T) b) := by
  refine tensorCoeff_of_eval_symm b (map3 Q Q Q T) ?_ ?_
  · intro x y z
    exact (eval_map3 Q Q Q T x y z).trans ((h₁ _ _ _).trans (eval_map3 Q Q Q T y x z).symm)
  · intro x y z
    exact (eval_map3 Q Q Q T x y z).trans ((h₂ _ _ _).trans (eval_map3 Q Q Q T x z y).symm)

private theorem tensorCoeff_sub_symm (T U : WhiteTensor)
    (hT : CubicSymmetric (tensorCoeff T b)) (hU : CubicSymmetric (tensorCoeff U b)) :
    CubicSymmetric (tensorCoeff (T - U) b) :=
  ⟨fun i j k => by
    simp only [tensorCoeff_sub]
    exact congrArg₂ (· - ·) (hT.1 i j k) (hU.1 i j k),
    fun i j k => by
      simp only [tensorCoeff_sub]
      exact congrArg₂ (· - ·) (hT.2 i j k) (hU.2 i j k)⟩

section Marked

variable {c : Constants} {ι : Type*} [Fintype ι]

/-- The finite-shift contraction of the prescribed cut shear. -/
def markedTensor (A : Shear c) (f : ι → realFrameSpace) : WhiteTensor :=
  markedShift (shearOneLeg A) f

private theorem markedTensor_eval (A : Shear c) (f : ι → realFrameSpace)
    (x y z : realFrameSpace) :
    eval (markedTensor A f) x y z = A.A x y z -
      A.A (complement (projection f) x) (complement (projection f) y)
        (complement (projection f) z) :=
  eval_markedShift (shearOneLeg A) f x y z

/-- The Hilbert tensor recovers the centered original shear minus the
centered complementary shear, with the projected covariance in the
second trace. -/
theorem markedTensor_poly (A : Shear c) (f : ι → realFrameSpace) (n : ℕ) (y : Fin n → ℝ) :
    tensorPoly (markedTensor A f) b n y =
      center A (fun j : Fin n => b j.val) y -
        center A (fun j : Fin n => complement (projection f) (b j.val)) y := by
  let e (j : Fin n) := b j.val
  let d (j : Fin n) := complement (projection f) (e j)
  let C (i j k : Fin n) := A.A (e i) (e j) (e k)
  let D (i j k : Fin n) := A.A (d i) (d j) (d k)
  calc
    _ = wickCubic (fun i j k => C i j k - D i j k) y :=
      congrArg (fun B => wickCubic B y) (funext fun i => funext fun j => funext fun k =>
        markedTensor_eval A f (e i) (e j) (e k))
    _ = wickCubic C y - wickCubic D y := (wickCubic_sub C D y).symm
    _ = _ := congrArg₂ (· - ·) (center_eq_wick A e y).symm (center_eq_wick A d y).symm

private theorem markedTensor_symm₁ (A : Shear c) (f : ι → realFrameSpace) (x y z : realFrameSpace) :
    eval (markedTensor A f) x y z = eval (markedTensor A f) y x z := by
  simp only [markedTensor_eval]
  exact congrArg₂ (· - ·) (A.swap₁ _ _ _) (A.swap₁ _ _ _)

private theorem markedTensor_symm₂ (A : Shear c) (f : ι → realFrameSpace) (x y z : realFrameSpace) :
    eval (markedTensor A f) x y z = eval (markedTensor A f) x z y := by
  simp only [markedTensor_eval]
  exact congrArg₂ (· - ·) (A.swap₂ _ _ _) (A.swap₂ _ _ _)

/-- The difference of the literal ordered polynomials is the shell error
of the marked tensor, on the original white coordinates at every prefix. -/
theorem markedTensor_shell_poly_sub (A : Shear c) (f : ι → realFrameSpace)
    (Q : realFrameSpace →L[ℝ] realFrameSpace) (n : ℕ) (y : Fin n → ℝ) :
    tensorPoly (markedTensor A f) b n y -
      tensorPoly (map3 Q Q Q (markedTensor A f)) b n y =
        tensorPoly (shellError Q (markedTensor A f)) b n y :=
  tensorPoly_sub b _ _ n y

end Marked

/-- The cylinder coordinates of the original field, supplied by the
realization's own wave maps. -/
def originalSectors {c : Constants} (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- The number projections in these cylinder coordinates are the
realization's original projections on every measurable set. -/
theorem originalNumber_projection {c : Constants} (x : Realized c) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ((originalSectors x).fock c.hbar).number.P B = x.F.number.P B := by
  apply ContinuousLinearMap.ext
  intro v
  apply (originalSectors x).ext
  intro n
  exact EventuallyEq.trans (((originalSectors x).fock c.hbar).count B hB n v)
    (EventuallyEq.symm (x.F.count B hB n v))

/-- The weighted Wick estimate needed on the original number graph.
It bounds the second moment in the reached vector's own joint law by the
tensor norm, uniformly over finite prefixes. -/
def WickGraphBound {c : Constants} (x : Realized c) (S : Sectors x.H)
    (b : WhiteBasis) (T : WhiteTensor) (C : ℝ) : Prop :=
  ∀ (v : x.H.E) (K : ℝ), numberGraph x v K → ∀ n : ℕ,
    Integrable (fun y => tensorPoly T b n y ^ 2) ((S.joint b n).law v) ∧
      (∫ y, tensorPoly T b n y ^ 2 ∂(S.joint b n).law v) ≤
        (C * ‖T‖ * K) ^ 2

/-- The finite-array version of the Wick ladder inequality supplies the
tensor-norm version by Bessel's inequality. -/
theorem wickGraphBound_of_coefficients {c : Constants} {x : Realized c} (S : Sectors x.H)
    (T : WhiteTensor) (C : ℝ) (h : ∀ (v : x.H.E) (K : ℝ), numberGraph x v K → ∀ n : ℕ,
      Integrable (fun y => tensorPoly T b n y ^ 2) ((S.joint b n).law v) ∧
      (∫ y, tensorPoly T b n y ^ 2 ∂(S.joint b n).law v) ≤
        C ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, tensorCoeff T b i j k ^ 2) * K ^ 2
    ) : WickGraphBound x S b T C := by
  intro v K hv n
  obtain ⟨hI, hV⟩ := h v K hv n
  refine ⟨hI, hV.trans ?_⟩
  calc
    _ ≤ C ^ 2 * ‖T‖ ^ 2 * K ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (tensorCoeff_square_le b T n) (sq_nonneg C)) (sq_nonneg K)
    _ = _ := by ring

private theorem tensorGraph_moment {c : Constants} {x : Realized c} (S : Sectors x.H)
    {T : WhiteTensor} {C δ : ℝ} (hδ : ‖T‖ ≤ δ) (hGraph : WickGraphBound x S b T C)
    (v : x.H.E) {K : ℝ} (hv : numberGraph x v K) (n : ℕ) :
    Integrable (fun y => tensorPoly T b n y ^ 2) ((S.joint b n).law v) ∧
      (∫ y, tensorPoly T b n y ^ 2 ∂(S.joint b n).law v) ≤ (C * δ * K) ^ 2 := by
  obtain ⟨hI, hV⟩ := hGraph v K hv n
  refine ⟨hI, hV.trans ?_⟩
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ 2) (sq_nonneg C)) (sq_nonneg K)

private theorem tensorPoly_add_sub (T U : WhiteTensor) (n : ℕ) :
    tensorPoly U b n + tensorPoly (T - U) b n = tensorPoly T b n := by
  funext y
  rw [Pi.add_apply, ← tensorPoly_sub]
  ring

private theorem cylinder_congr {n : ℕ} {p q : (Fin n → ℝ) → ℝ}
    (hp : Measurable p) (hq : Measurable q) (he : p = q) (t : ℝ) (v : H.E) :
    S.cylinder b hp t v = S.cylinder b hq t v := by
  subst q
  rfl

private theorem tensorPhase_residual {T U : WhiteTensor} {t : ℝ} {V W D : Unitary H H}
    (hV : ∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b T n) t v) atTop (𝓝 (V v)))
    (hW : ∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b U n) t v) atTop (𝓝 (W v)))
    (hD : ∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b (T - U) n) t v)
      atTop (𝓝 (D v))) : D = V.trans W.symm := by
  apply LinearIsometryEquiv.ext
  intro v
  change D v = W.symm (V v)
  symm
  apply (LinearIsometryEquiv.symm_apply_eq _).mpr
  have hl := unitary_tendsto_apply
    (U := fun n : ℕ => S.cylinder b (tensorPoly_measurable b U n) t) (V := W) hW (hD v)
  have he (n : ℕ) : S.cylinder b (tensorPoly_measurable b T n) t v =
      S.cylinder b (tensorPoly_measurable b U n) t
        (S.cylinder b (tensorPoly_measurable b (T - U) n) t v) := by
    let hU := tensorPoly_measurable b U n
    let hR := tensorPoly_measurable b (T - U) n
    have hUR := cylinder_congr S b (hU.add hR) (tensorPoly_measurable b T n)
      (tensorPoly_add_sub b T U n) t v
    exact ((S.cylinder_mul b hU hR t v).trans hUR).symm
  have hr := (hV v).congr he
  exact (tendsto_nhds_unique hl hr).symm

/-- The marked and shell-projected phases and their unitary quotient all
have the indicated literal cylinder limits. The only nonvacuum input in
the quotient estimate is the weighted Wick bound for the shell error. -/
theorem markedTensor_shell_phase {c : Constants} {x : Realized c} (S : Sectors x.H)
    {ι : Type*} [Fintype ι] (A : Shear c) (f : ι → realFrameSpace)
    (Q : realFrameSpace →L[ℝ] realFrameSpace) (t : ℝ)
    {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : ‖shellError Q (markedTensor A f)‖ ≤ δ)
    (hGraph : WickGraphBound x S b (shellError Q (markedTensor A f)) C) :
    let T := markedTensor A f
    let U := map3 Q Q Q T
    ∃ V W : Unitary x.H x.H,
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b T n) t v) atTop (𝓝 (V v))) ∧
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b U n) t v) atTop (𝓝 (W v))) ∧
      (∀ v, Tendsto (fun n => S.cylinder b (tensorPoly_measurable b (shellError Q T) n) t v)
        atTop (𝓝 (W.symm (V v)))) ∧
      ∀ v K, numberGraph x v K →
        ‖V v - W v‖ ≤ (|t| * (C * δ)) * K ∧
          ‖W.symm (V v) - v‖ ≤ (|t| * (C * δ)) * K ∧
          ‖V.symm (W v) - v‖ ≤ (|t| * (C * δ)) * K := by
  let T := markedTensor A f
  let U := map3 Q Q Q T
  have hT := tensorCoeff_of_eval_symm b T (markedTensor_symm₁ A f) (markedTensor_symm₂ A f)
  have hU := tensorCoeff_cut_symm b T Q (markedTensor_symm₁ A f) (markedTensor_symm₂ A f)
  have hR := tensorCoeff_sub_symm b T U hT hU
  let V := tensorPhase (H := x.H) S b T hT t
  let W := tensorPhase (H := x.H) S b U hU t
  let D := tensorPhase (H := x.H) S b (T - U) hR t
  have hV := tensorPhase_limit (H := x.H) S b T hT t
  have hW := tensorPhase_limit (H := x.H) S b U hU t
  have hD := tensorPhase_limit (H := x.H) S b (T - U) hR t
  have hEq := tensorPhase_residual S b (T := T) (U := U) (t := t) (V := V) (W := W)
    (D := D) hV hW hD
  change ‖T - U‖ ≤ δ at hδ
  change WickGraphBound x S b (T - U) C at hGraph
  refine ⟨V, W, hV, hW, ?_, fun v K hv => ?_⟩
  · intro v
    have hv : D v = W.symm (V v) :=
      congrArg (fun P : Unitary x.H x.H => P v) hEq
    exact (congrArg (fun w : x.H.E =>
      Tendsto (fun n => S.cylinder b (tensorPoly_measurable b (T - U) n) t v)
        atTop (𝓝 w)) hv).mp (hD v)
  have hMoment (v : x.H.E) (K : ℝ) (hv : numberGraph x v K) (n : ℕ) :
      Integrable (fun y => (tensorPoly T b n y - tensorPoly U b n y) ^ 2)
        ((S.joint b n).law v) ∧
        (∫ y, (tensorPoly T b n y - tensorPoly U b n y) ^ 2 ∂(S.joint b n).law v) ≤
          (C * δ * K) ^ 2 := by
    simp only [tensorPoly_sub]
    exact tensorGraph_moment (x := x) b S (T := T - U) hδ hGraph v hv n
  have hBudget : ‖V v - W v‖ ≤ (|t| * (C * δ)) * K :=
    phase_sub_le (x := x) b S (tensorPoly T b) (tensorPoly U b)
    (tensorPoly_measurable b T) (tensorPoly_measurable b U) t V W
    (mul_nonneg hC ((norm_nonneg _).trans hδ)) hV hW hMoment v K hv
  refine ⟨hBudget, ?_, ?_⟩
  · calc
      ‖W.symm (V v) - v‖ = ‖W (W.symm (V v) - v)‖ := (W.norm_map _).symm
      _ = ‖V v - W v‖ := by rw [map_sub, W.apply_symm_apply]
      _ ≤ _ := hBudget
  · calc
      ‖V.symm (W v) - v‖ = ‖V (V.symm (W v) - v)‖ := (V.norm_map _).symm
      _ = ‖V v - W v‖ := by rw [map_sub, V.apply_symm_apply, norm_sub_rev]
      _ ≤ _ := hBudget

/-- The geometric leakage and finite frame correction bound the
state-specific moment once the weighted Wick estimate is supplied. -/
theorem correctedShell_moment {c : Constants} {x : Realized c} (S : Sectors x.H)
    {ι : Type*} [Fintype ι] (A : Shear c) (f g : ι → realFrameSpace)
    (Q : Submodule ℝ realFrameSpace) [Q.HasOrthogonalProjection]
    {op budget leakage C : ℝ} (hP : ProjectionDifferenceBound f g op budget)
    (hShell : ‖shellError Q.starProjection (markedTensor A f)‖ ≤ leakage)
    (hGraph : WickGraphBound x S b (shellError Q.starProjection (markedTensor A g)) C)
    (v : x.H.E) {K : ℝ} (hv : numberGraph x v K) (n : ℕ) :
    let T := markedTensor A g
    let U := map3 Q.starProjection Q.starProjection Q.starProjection T
    Integrable (fun y => (tensorPoly T b n y - tensorPoly U b n y) ^ 2) ((S.joint b n).law v) ∧
      (∫ y, (tensorPoly T b n y - tensorPoly U b n y) ^ 2 ∂(S.joint b n).law v) ≤
        (C * (leakage + 3 * shearKernelBudget A * budget) * K) ^ 2 := by
  dsimp only
  have hδ : ‖shellError Q.starProjection (markedTensor A g)‖ ≤
      leakage + 3 * shearKernelBudget A * budget :=
    shear_markedShift_shell_le A f g Q hP hShell
  simp only [tensorPoly_sub]
  exact tensorGraph_moment (x := x) b S
    (T := shellError Q.starProjection (markedTensor A g)) hδ hGraph v hv n

/-- The exact marked and shell cylinders have a vacuum comparison
controlled solely by the geometric tensor leakage. -/
theorem markedTensor_shell_vacuum_sq_le {c : Constants} {ι : Type*} [Fintype ι]
    (A : Shear c) (f : ι → realFrameSpace) (Q : realFrameSpace →L[ℝ] realFrameSpace)
    (n : ℕ) (t : ℝ) :
    let T := markedTensor A f
    let U := map3 Q Q Q T
    ‖S.cylinder b (tensorPoly_measurable b T n) t S.vac -
      S.cylinder b (tensorPoly_measurable b U n) t S.vac‖ ^ 2 ≤
        t ^ 2 * (6 * ‖shellError Q T‖ ^ 2) := by
  let T := markedTensor A f
  let U := map3 Q Q Q T
  have hT := tensorCoeff_of_eval_symm b T (markedTensor_symm₁ A f) (markedTensor_symm₂ A f)
  have hU := tensorCoeff_cut_symm b T Q (markedTensor_symm₁ A f) (markedTensor_symm₂ A f)
  have hM := tensorPoly_vacuum_sq_le S b (T - U) (tensorCoeff_sub_symm b T U hT hU) n
  have hI : Integrable (fun y => (tensorPoly T b n y - tensorPoly U b n y) ^ 2)
      ((S.joint b n).law S.vac) := by simpa only [tensorPoly_sub] using hM.1
  exact (cylinder_sub_sq_le S b (tensorPoly_measurable b T n) (tensorPoly_measurable b U n)
    t S.vac hI).trans (by
      simp only [tensorPoly_sub]
      exact mul_le_mul_of_nonneg_left hM.2 (sq_nonneg t))

end QG.Scalar.Evaporation.TerminalPhaseGraph
