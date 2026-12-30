import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedRead
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The operator-norm comparison on the original marked dyad in `sp:V:marked`. -/

noncomputable section

open Filter Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory.MarkedRapid

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

variable {F O R L K : Hilbert}

/-- The marked interpolation through the compressed logarithm. -/
def markedLogPath {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₀ P₀ : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (1 - t) • L₀ + t • (P₀.comp (L₀.comp P₀))

def markedLinearPath {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₀ P₀ : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp (markedLogPath L₀ P₀ t)

theorem markedLinearPath_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₀ P₀ : E →L[ℝ] E) :
    markedLinearPath L₀ P₀ 0 = NormedSpace.exp L₀ := by simp [markedLinearPath, markedLogPath]

theorem markedLinearPath_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₀ P₀ : E →L[ℝ] E) :
    markedLinearPath L₀ P₀ 1 = NormedSpace.exp (P₀.comp (L₀.comp P₀)) := by
  simp [markedLinearPath, markedLogPath]

/-- The compressed endpoint is the identity on every label killed by the
low projection. -/
theorem markedLinearPath_one_of_low_zero {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L₀ P₀ : E →L[ℝ] E) {x : E} (hx : P₀ x = 0) :
    markedLinearPath L₀ P₀ 1 x = x := by
  let B := P₀.comp (L₀.comp P₀)
  have hBx : B x = 0 := by simp [B, hx]
  have hPow (n : ℕ) : (B ^ (n + 1)) x = 0 := by
    rw [pow_succ, mul_apply_eq_comp, hBx, map_zero]
  rw [markedLinearPath_one]
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL
    (ContinuousLinearMap.apply ℝ E x)
  have he := h.unique (hasSum_single 0 (fun n hn => by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [ContinuousLinearMap.apply_apply, smul_apply, hPow, smul_zero]))
  simpa [B] using he

/-- The form of `i [G,T]` with the generator applied only to the state vector. -/
def outsideCommutator {H : Hilbert} (v g : H.E) (T : Op H) : ℂ :=
  Complex.I * (⟪g, T v⟫_ℂ - ⟪v, T g⟫_ℂ)

theorem outsideCommutator_norm {H : Hilbert} (v g : H.E) (T : Op H) :
    ‖outsideCommutator v g T‖ ≤ 2 * (‖g‖ * ‖v‖) * ‖T‖ := by
  rw [outsideCommutator, norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖⟪g,T v⟫_ℂ‖ + ‖⟪v,T g⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖g‖ * (‖T‖ * ‖v‖) + ‖v‖ * (‖T‖ * ‖g‖) :=
      add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg g)))
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (T.le_opNorm g) (norm_nonneg v)))
    _ = _ := by ring

private def outsideCommutatorLinear {H : Hilbert} (v g : H.E) : Op H →ₗ[ℂ] ℂ where
  toFun := outsideCommutator v g
  map_add' T S := by simp only [outsideCommutator, add_apply, inner_add_right]; ring
  map_smul' a T := by simp only [outsideCommutator, smul_apply, inner_smul_right, smul_eq_mul,
    RingHom.id_apply]; ring

/-- An absolutely summable expansion on normalized generator rows.
The coefficient sum and the bound for the two-field columns enter separately. -/
theorem markedGenerator_norm_of_expansion {H : Hilbert} {I : Type}
    (g : H.E) (v : I → H.E) (c : I → ℝ) {M ε : ℝ}
    (hM : 0 ≤ M) (hv : ∀ i, ‖v i‖ ≤ M)
    (hc : Summable (fun i => |c i|)) (hε : (∑' i, |c i|) ≤ ε)
    (h : HasSum (fun i => (c i : ℂ) • v i) g) :
    ‖g‖ ≤ ε * M := by
  refine (h.norm_le_of_bounded (hc.hasSum.mul_right M) fun i => ?_).trans
    (mul_le_mul_of_nonneg_right hε hM)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

/-- A two-field column estimate on each idle component is unchanged by
retaining the entire idle in the square norm. -/
theorem idleGenerator_norm {H : Hilbert} {I : Type} (v g : Idle H I) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i, ‖g i‖ ≤ ε * ‖v i‖) :
    ‖g‖ ≤ ε * ‖v‖ := by
  have hs := hasSum_le (fun i => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    (idleSquare g) ((idleSquare v).mul_left (ε ^ 2))
  rw [← mul_pow] at hs
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hs

/-- Integrate each column's form derivative and then take its normal sum.
The argument needs only scalar within-interval derivatives of the tests. -/
theorem markedForm_endpoint {H K : Hilbert} (D : ℝ → Channel H K) (ω : State H)
    (g : ℝ → ℕ → H.E) (T : Op K) {e : ℕ → ℝ} {ε : ℝ}
    (he : HasSum e ε)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n, ‖g t n‖ * ‖ω.vec n‖ ≤ e n)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n,
      HasDerivWithinAt (fun s => ⟪ω.vec n, (D s).pull T (ω.vec n)⟫_ℂ)
        (outsideCommutator (ω.vec n) (g t n) ((D t).pull T)) (Icc 0 1) t) :
    ‖ω.read ((D 1).pull T) - ω.read ((D 0).pull T)‖ ≤ 2 * ε * ‖T‖ := by
  refine ((readSum ω ((D 1).pull T)).sub (readSum ω ((D 0).pull T))).norm_le_of_bounded
    ((he.mul_left 2).mul_right ‖T‖) fun n => ?_
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t ht => hderiv t ht n)
    (C := 2 * e n * ‖T‖) fun t ht =>
      (outsideCommutator_norm (ω.vec n) (g t n) ((D t).pull T)).trans (by
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
        have hn := henergy t ht' n
        have hzero : 0 ≤ e n := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hn
        gcongr
        exact pullNorm (D t).toOperation T)
  exact h

/-- Finite sums of output Weyls tensored with arbitrary idle tests.
Scalar coefficients are included in the idle operators. -/
def FiniteWeylTest {I : Type} (Y : Split O R K) (W : I → Op O) (T : Op K) : Prop :=
  ∃ n : ℕ, ∃ f : Fin n → I, ∃ B : Fin n → Op R,
    T = ∑ i, Y.left.pull (W (f i)) * Y.right.pull (B i)

private theorem markedForm_finiteTest_deriv {I : Type}
    (Y : Split O R K) (W : I → Op O) (D : ℝ → Channel L K) (v g : L.E)
    {t : ℝ} {T : Op K} (hT : FiniteWeylTest Y W T)
    (hderiv : ∀ f B,
      HasDerivWithinAt (fun s => ⟪v, (D s).pull (Y.left.pull (W f) * Y.right.pull B) v⟫_ℂ)
        (outsideCommutator v g ((D t).pull (Y.left.pull (W f) * Y.right.pull B)))
        (Icc (0 : ℝ) 1) t) :
    HasDerivWithinAt (fun s => ⟪v, (D s).pull T v⟫_ℂ)
      (outsideCommutator v g ((D t).pull T)) (Icc (0 : ℝ) 1) t := by
  obtain ⟨n,f,B,rfl⟩ := hT
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hderiv (f i) (B i))
  simp only [map_sum, sum_apply, inner_sum]
  change HasDerivWithinAt _ ((outsideCommutatorLinear v g) (∑ i, _)) _ _
  rw [map_sum]
  exact h

/-- Extend a unit-ball estimate from finite Weyl tests by bounded strong
approximation of the output operators and normality of the endpoint states. -/
theorem markedRead_predual_of_strong {I : Type} (Y : Split O R K) (W : I → Op O)
    (σ₀ σ₁ : State K) {ε : ℝ}
    (hdense : ∀ T : Op K, ‖T‖ ≤ 1 →
      ∃ (J : Type) (l : Filter J) (_ : l.NeBot) (A : J → Op K),
        (∀ j, FiniteWeylTest Y W (A j)) ∧ (∀ j, ‖A j‖ ≤ 1) ∧
        ∀ v, Tendsto (fun j => A j v) l (𝓝 (T v)))
    (h : ∀ T, FiniteWeylTest Y W T → ‖T‖ ≤ 1 → ‖σ₁.read T - σ₀.read T‖ ≤ ε) :
    predual σ₁ σ₀ ≤ ε := by
  apply csSup_le (⟨0, zeroReading σ₁ σ₀⟩ : (unitReadings σ₁ σ₀).Nonempty)
  rintro r ⟨T,_, hT, rfl⟩
  obtain ⟨J,l,hl,A,hA,hbound,hstrong⟩ := hdense T hT
  let := hl
  have h₁ := readLimit σ₁ hbound hstrong
  have h₀ := readLimit σ₀ hbound hstrong
  exact le_of_tendsto' (h₁.sub h₀).norm (fun j => h (A j) (hA j) (hbound j))

/-- All joint bounded tests on the normalized dyad. The generator derivative
is required only on the actual path of individual Weyls, with the idle
test untouched. -/
theorem marked_predual_of_interpolation {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Split F R L) (Y : Split O R K) (Win : E → Op F) (Wout : I → Op O)
    (label : I → E) (L₀ P₀ : E →L[ℝ] E)
    (D : ℝ → Channel L K) (ω : State L) (σ₀ σ₁ : State K)
    (h₀ : Reduced (D 0).pull ω σ₀) (h₁ : Reduced (D 1).pull ω σ₁)
    (g : ℝ → ℕ → L.E) {ε : ℝ} (hε : 0 ≤ ε)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n, ‖g t n‖ ≤ ε * ‖ω.vec n‖)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ f B,
      (D t).pull (Y.left.pull (Wout f) * Y.right.pull B) =
        X.left.pull (Win (markedLinearPath L₀ P₀ t (label f))) * X.right.pull B)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n f B,
      HasDerivWithinAt
        (fun s => ⟪ω.vec n,
          (X.left.pull (Win (markedLinearPath L₀ P₀ s (label f))) * X.right.pull B) (ω.vec n)⟫_ℂ)
        (outsideCommutator (ω.vec n) (g t n)
          (X.left.pull (Win (markedLinearPath L₀ P₀ t (label f))) * X.right.pull B))
        (Icc (0 : ℝ) 1) t)
    (hdense : ∀ T : Op K, ‖T‖ ≤ 1 →
      ∃ (J : Type) (l : Filter J) (_ : l.NeBot) (A : J → Op K),
        (∀ j, FiniteWeylTest Y Wout (A j)) ∧ (∀ j, ‖A j‖ ≤ 1) ∧
        ∀ v, Tendsto (fun j => A j v) l (𝓝 (T v))) :
    predual σ₁ σ₀ ≤ 2 * ε := by
  apply markedRead_predual_of_strong Y Wout σ₀ σ₁ hdense
  intro T hT hnorm
  rw [h₁ T, h₀ T]
  have hsum : HasSum (fun n => ε * ‖ω.vec n‖ ^ 2) ε := by
    simpa only [mul_one] using ω.trace_one.mul_left ε
  have h := markedForm_endpoint D ω g T hsum (fun t ht n => by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (henergy t ht n) (norm_nonneg _))
    (fun t ht n => markedForm_finiteTest_deriv Y Wout D (ω.vec n) (g t n) hT fun f B => by
      rw [hW t ht f B]
      exact (hderiv t ht n f B).congr (fun s hs => by rw [hW s hs f B])
        (by rw [hW t ht f B]))
  exact h.trans (mul_le_of_le_one_right (by positivity) hnorm)

open private dyadSummable ev_realScale from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDomination

/-- The original dyad columns with one common normalization factor. -/
def positiveDyadState {H : Hilbert} (η : State H) (P : Op H) (hp : 0 < dyadMass η P) :
    State H where
  vec n := (((Real.sqrt (dyadMass η P))⁻¹ : ℝ) : ℂ) • P (η.vec n)
  trace_one := by
    let p := dyadMass η P
    let a := (Real.sqrt p)⁻¹
    have ha : a ^ 2 * p = 1 := by
      rw [show a ^ 2 = (Real.sqrt p ^ 2)⁻¹ by simp only [a, inv_pow],
        Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    have hs : HasSum (fun n => a ^ 2 * ‖P (η.vec n)‖ ^ 2) (a ^ 2 * p) :=
      (dyadSummable η P).hasSum.mul_left _
    simpa only [normScaled, ha] using hs

theorem positiveDyadState_read {H : Hilbert} (η : State H) (P : Op H)
    (hp : 0 < dyadMass η P) (T : Op H) :
    dyadRead η P T = (dyadMass η P : ℂ) * (positiveDyadState η P hp).read T := by
  let p := dyadMass η P
  let a := (Real.sqrt p)⁻¹
  have ha : a ^ 2 * p = 1 := by
    rw [show a ^ 2 = (Real.sqrt p ^ 2)⁻¹ by simp only [a, inv_pow],
      Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have he : (positiveDyadState η P hp).read T = ((a ^ 2 : ℝ) : ℂ) * dyadRead η P T := by
    change (∑' n, ev ((a : ℂ) • P (η.vec n)) T) = _
    simp only [ev_realScale, tsum_mul_left, dyadRead]
  change dyadRead η P T = (p : ℂ) * (positiveDyadState η P hp).read T
  rw [he, ← mul_assoc, ← Complex.ofReal_mul, mul_comm p, ha, Complex.ofReal_one, one_mul]

/-- A zero-mass dyad has zero unnormalized read for every bounded test. -/
theorem dyadRead_of_zero_mass {H : Hilbert} (η : State H) (P T : Op H)
    (h : dyadMass η P = 0) : dyadRead η P T = 0 := by
  have hcol (n : ℕ) : P (η.vec n) = 0 := by
    have hs := (dyadSummable η P).le_tsum n (fun _ _ => sq_nonneg _)
    change ‖P (η.vec n)‖ ^ 2 ≤ dyadMass η P at hs
    rw [h] at hs
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P (η.vec n))])
  simp [dyadRead, ev, hcol]

/-- The unnormalized comparison carries the mass of the same physical
dyad, with no inverse power of that mass. -/
theorem markedDyad_read_of_predual (X : Split F R L) (η : State L) (P : Op F)
    (hp : 0 < dyadMass η (X.left.pull P)) (D₀ D₁ : Channel L K) (σ₀ σ₁ : State K)
    (h₀ : Reduced D₀.pull (positiveDyadState η (X.left.pull P) hp) σ₀)
    (h₁ : Reduced D₁.pull (positiveDyadState η (X.left.pull P) hp) σ₁)
    {δ : ℝ} (hd : predual σ₁ σ₀ ≤ δ) (T : Op K) :
    ‖dyadRead η (X.left.pull P) (D₁.pull T) - dyadRead η (X.left.pull P) (D₀.pull T)‖ ≤
      dyadMass η (X.left.pull P) * (δ * ‖T‖) := by
  by_cases hT : T = 0
  · subst T
    simp [dyadRead, ev]
  rw [positiveDyadState_read η _ hp (D₁.pull T), positiveDyadState_read η _ hp (D₀.pull T),
    ← h₀ T, ← h₁ T, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [mul_comm δ]
  exact (predualBound σ₁ σ₀ (norm_pos_iff.mpr hT) (show ‖T‖ ≤ ‖T‖ from le_rfl)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

private theorem outsideCommutator_realScale {H : Hilbert} (a : ℝ) (v g : H.E) (T : Op H) :
    outsideCommutator ((a : ℂ) • v) ((a : ℂ) • g) T =
      ((a ^ 2 : ℝ) : ℂ) * outsideCommutator v g T := by
  simp only [outsideCommutator, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- The marked interpolation on the actual positive-mass field dyad.
The derivative and generator estimates use the original projected columns
on the full joint carrier. The same comparison bounds both the normalized
output states and their unnormalized readings. -/
theorem markedDyad_compare_of_interpolation {I E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Split F R L) (Y : Split O R K) (Win : E → Op F) (Wout : I → Op O)
    (label : I → E) (L₀ P₀ : E →L[ℝ] E) (D : ℝ → Channel L K)
    (η : State L) (P : Op F) (hp : 0 < dyadMass η (X.left.pull P))
    (σ₀ σ₁ : State K)
    (h₀ : Reduced (D 0).pull (positiveDyadState η (X.left.pull P) hp) σ₀)
    (h₁ : Reduced (D 1).pull (positiveDyadState η (X.left.pull P) hp) σ₁)
    (g : ℝ → ℕ → L.E) {ε : ℝ} (hε : 0 ≤ ε)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n, ‖g t n‖ ≤ ε * ‖X.left.pull P (η.vec n)‖)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ f B,
      (D t).pull (Y.left.pull (Wout f) * Y.right.pull B) =
        X.left.pull (Win (markedLinearPath L₀ P₀ t (label f))) * X.right.pull B)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n f B,
      let v := X.left.pull P (η.vec n)
      HasDerivWithinAt
        (fun s => ev v (X.left.pull (Win (markedLinearPath L₀ P₀ s (label f))) * X.right.pull B))
        (outsideCommutator v (g t n)
          (X.left.pull (Win (markedLinearPath L₀ P₀ t (label f))) * X.right.pull B))
        (Icc (0 : ℝ) 1) t)
    (hdense : ∀ T : Op K, ‖T‖ ≤ 1 →
      ∃ (J : Type) (l : Filter J) (_ : l.NeBot) (A : J → Op K),
        (∀ j, FiniteWeylTest Y Wout (A j)) ∧ (∀ j, ‖A j‖ ≤ 1) ∧
        ∀ v, Tendsto (fun j => A j v) l (𝓝 (T v))) :
    predual σ₁ σ₀ ≤ 2 * ε ∧
      ∀ T : Op K, ‖dyadRead η (X.left.pull P) ((D 1).pull T) -
        dyadRead η (X.left.pull P) ((D 0).pull T)‖ ≤
        dyadMass η (X.left.pull P) * ((2 * ε) * ‖T‖) := by
  let a := (Real.sqrt (dyadMass η (X.left.pull P)))⁻¹
  let ω := positiveDyadState η (X.left.pull P) hp
  have hvec (n : ℕ) : ω.vec n = (a : ℂ) • X.left.pull P (η.vec n) := rfl
  have h := marked_predual_of_interpolation X Y Win Wout label L₀ P₀ D ω σ₀ σ₁ h₀ h₁
    (fun t n => (a : ℂ) • g t n) hε (fun t ht n => by
      rw [hvec, norm_smul, norm_smul, mul_left_comm ε]
      exact mul_le_mul_of_nonneg_left (henergy t ht n) (norm_nonneg _)) hW
    (fun t ht n f B => by
      change HasDerivWithinAt (fun s => ev (ω.vec n)
        (X.left.pull (Win (markedLinearPath L₀ P₀ s (label f))) * X.right.pull B)) _ _ _
      simp only [hvec, ev_realScale, outsideCommutator_realScale]
      exact (hderiv t ht n f B).const_mul ((a ^ 2 : ℝ) : ℂ)) hdense
  exact ⟨h, markedDyad_read_of_predual X η P hp (D 0) (D 1) σ₀ σ₁ h₀ h₁ h⟩

end QG.Scalar.Laboratory.MarkedRapid
