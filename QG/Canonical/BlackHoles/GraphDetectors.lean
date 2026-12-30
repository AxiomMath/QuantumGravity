import QG.ScalarModel.BlackHoles.ThermalRead
import QG.Boson.Products
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Volume IV · The real skew normalization and the physical detector at each end graph. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
namespace QG.Canonical.GraphDetectors

open ScalarModel ScalarModel.Null ScalarModel.BH

section Series

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The real binomial series for the inverse square root of `1 + E`. -/
def inverseRoot (E : A) : A :=
  ∑' n : ℕ, Ring.choose (-1/2 : ℝ) n • E ^ n

private theorem summable_coeff {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => ‖Ring.choose (-1/2 : ℝ) n‖ * r ^ n) := by
  let q : NNReal := ⟨r, hr₀⟩
  have hq : (q : ENNReal) < 1 := by exact_mod_cast hr₁
  have h := (binomialSeries ℝ (-1/2 : ℝ)).summable_norm_mul_pow
    (hq.trans_le (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -1/2)).r_le)
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_norm] at h
  exact h

omit [CompleteSpace A] in
theorem summable_inverseRoot {E : A} (hE : ‖E‖ < 1) :
    Summable (fun n : ℕ => ‖Ring.choose (-1/2 : ℝ) n • E ^ n‖) := by
  apply (summable_nat_add_iff 1).mp
  refine ((summable_nat_add_iff 1).mpr (summable_coeff (norm_nonneg E) hE)).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro n
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' E (by omega)) (norm_nonneg _)

theorem inverseRoot_square {E : A} (hE : ‖E‖ < 1) :
    inverseRoot E * inverseRoot E = Ring.inverse (1 + E) := by
  rw [inverseRoot, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_inverseRoot hE) (summable_inverseRoot hE), ← sub_neg_eq_add,
    ← geom_series_eq_inverse (-E) (by simpa only [norm_neg] using hE)]
  refine tsum_congr fun n => ?_
  calc
    (∑ v ∈ Finset.HasAntidiagonal.antidiagonal n,
        (Ring.choose (-1/2 : ℝ) v.1 • E ^ v.1) *
          (Ring.choose (-1/2 : ℝ) v.2 • E ^ v.2)) =
        (∑ v ∈ Finset.HasAntidiagonal.antidiagonal n,
          Ring.choose (-1/2 : ℝ) v.1 * Ring.choose (-1/2 : ℝ) v.2) • E ^ n := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hv]
    _ = (-E)^n := by
      rw [← Ring.add_choose_eq n (Commute.refl _), show (-1/2 : ℝ) + -1/2 = -1 by norm_num,
        Ring.choose_neg', Ring.multichoose_one, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
        Int.cast_negOnePow_natCast, smul_eq_mul, mul_one, ← neg_one_smul ℝ E, smul_pow]

theorem inverseRoot_commute {E : A} (hE : ‖E‖ < 1) : Commute E (inverseRoot E) := by
  have hs := (summable_inverseRoot hE).of_norm
  unfold inverseRoot Commute SemiconjBy
  rw [← hs.tsum_mul_left, ← hs.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [mul_smul_comm, smul_mul_assoc, ((Commute.refl E).pow_right n).eq]

private def tailMajorant (n : ℕ) := ‖Ring.choose (-1/2 : ℝ) (n+1)‖ * (1/2 : ℝ)^n

/-- A dimension-independent bound for the inverse-root change when the error is at most one half. -/
def inverseRootConstant : ℝ := 1 + ∑' n, tailMajorant n

theorem inverseRootConstant_pos : 0 < inverseRootConstant := by
  have hn : 0 ≤ ∑' n, tailMajorant n := tsum_nonneg fun n => by unfold tailMajorant; positivity
  unfold inverseRootConstant
  linarith

theorem inverseRoot_bound {E : A} (hE : ‖E‖ ≤ 1/2) :
    ‖inverseRoot E - 1‖ ≤ inverseRootConstant * ‖E‖ := by
  have ha : Summable tailMajorant := by
    have h := (summable_nat_add_iff 1).mpr (summable_coeff (r := 1/2) (by norm_num) (by norm_num))
    convert h.mul_right (2 : ℝ) using 1
    funext n
    unfold tailMajorant
    rw [pow_succ]
    ring
  have hs := summable_inverseRoot (hE.trans_lt (by norm_num : (1/2 : ℝ) < 1))
  have ht := (summable_nat_add_iff 1).mpr hs
  have htail : inverseRoot E - 1 = ∑' n : ℕ, Ring.choose (-1/2 : ℝ) (n+1) • E^(n+1) := by
    rw [inverseRoot, hs.of_norm.tsum_eq_zero_add]
    simp
  rw [htail]
  calc
    ‖∑' n : ℕ, Ring.choose (-1/2 : ℝ) (n+1) • E^(n+1)‖ ≤
        ∑' n : ℕ, ‖Ring.choose (-1/2 : ℝ) (n+1) • E^(n+1)‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' n : ℕ, tailMajorant n * ‖E‖ := by
      apply ht.tsum_le_tsum _ (ha.mul_right _)
      intro n
      rw [norm_smul]
      unfold tailMajorant
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        ‖E^(n+1)‖ ≤ ‖E‖^(n+1) := norm_pow_le' E (by omega)
        _ ≤ (1/2 : ℝ)^n * ‖E‖ := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hE _) (norm_nonneg _)
    _ ≤ inverseRootConstant * ‖E‖ := by
      rw [ha.tsum_mul_right, inverseRootConstant]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end Series

section Matrix

variable {I : Type*} [Fintype I]

/-- The skew form in the quadrature order `false = X`, `true = Y`. -/
def targetSkew (I : Type*) : Matrix (I × Bool) (I × Bool) ℝ :=
  fun i j => if j = (i.1, !i.2) then (if i.2 then -1 else 1) else 0

omit [Fintype I] in
theorem targetSkew_transpose : (targetSkew I)ᵀ = -targetSkew I := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    cases a <;> cases b <;> simp [targetSkew]
  · cases a <;> cases b <;> simp [targetSkew, hij, Ne.symm hij]

theorem targetSkew_square : targetSkew I * targetSkew I = -1 := by
  ext i j
  rw [Matrix.mul_apply]
  let z : I × Bool := (i.1, !i.2)
  let sign : ℝ := if i.2 then -1 else 1
  change (∑ q, (if q = z then sign else 0) * targetSkew I q j) = _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    cases a <;> cases b <;> simp [sign, targetSkew, z]
  · cases a <;> cases b <;> simp [sign, targetSkew, z, hij, Ne.symm hij]

def rawSkew (axis : I → Bool → Amp) : Matrix (I × Bool) (I × Bool) ℝ :=
  fun i j => 2 * (pairAmp (axis i.1 i.2) (axis j.1 j.2)).im

omit [Fintype I] in
theorem rawSkew_transpose (f : I → Bool → Amp) : (rawSkew f)ᵀ = -rawSkew f := by
  ext i j
  change 2 * (pairAmp (f j.1 j.2) (f i.1 i.2)).im =
    -(2 * (pairAmp (f i.1 i.2) (f j.1 j.2)).im)
  rw [← Boson.pair_conj, Complex.conj_im]
  ring

def relativeError (G : Matrix (I × Bool) (I × Bool) ℝ) :=
  -targetSkew I * (G - targetSkew I)

def correction (G : Matrix (I × Bool) (I × Bool) ℝ) := inverseRoot (relativeError G)

private theorem inverseRoot_transpose_mul {J E : Matrix (I × Bool) (I × Bool) ℝ}
    (hE : ‖E‖ < 1) (h : Eᵀ * J = J * E) :
    (inverseRoot E)ᵀ * J = J * inverseRoot E := by
  have hs := (summable_inverseRoot hE).of_norm
  have powers (n : ℕ) : (E ^ n)ᵀ * J = J * E ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ E n, Matrix.transpose_mul, mul_assoc, ih, ← mul_assoc, h, mul_assoc,
        ← pow_succ' E n]
      rw [pow_succ E n]
  unfold inverseRoot
  rw [Matrix.transpose_tsum, ← hs.matrix_transpose.tsum_mul_right, ← hs.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, powers]

/-- The prescribed inverse-square-root formula normalizes the actual skew. -/
theorem correction_exact {G : Matrix (I × Bool) (I × Bool) ℝ}
    (hG : Gᵀ = -G) (hE : ‖relativeError G‖ < 1) :
    (correction G)ᵀ * G * correction G = targetSkew I := by
  let J := targetSkew I
  let E := relativeError G
  let F := inverseRoot E
  have hJ : Jᵀ = -J := targetSkew_transpose
  have hJ2 : J * J = -1 := targetSkew_square
  have hJE : J * E = G-J := by
    change J * (-J * (G-J)) = G-J
    rw [← mul_assoc, mul_neg, hJ2, neg_neg, one_mul]
  have hG' : G = J * (1+E) := by rw [mul_add, mul_one, hJE, add_sub_cancel]
  have hE' : Eᵀ * J = J * E := by
    have hT : (J * E)ᵀ = -(J * E) := by
      rw [hJE, Matrix.transpose_sub, hG, hJ]
      abel
    simpa only [Matrix.transpose_mul, hJ, mul_neg, neg_inj] using hT
  have hF : Fᵀ * J = J * F := inverseRoot_transpose_mul hE hE'
  have hcom : F * (1+E) = (1+E) * F := (Commute.add_left (Commute.one_left F)
    (inverseRoot_commute hE)).symm.eq
  have hunit : IsUnit (1+E) := by
    rw [← sub_neg_eq_add]
    exact isUnit_one_sub_of_norm_lt_one (by simpa only [norm_neg] using hE)
  change Fᵀ * G * F = J
  calc
    Fᵀ * G * F = (J * (F * (1+E))) * F := by rw [hG', ← mul_assoc Fᵀ J, hF, mul_assoc J F]
    _ = J * ((1+E) * (F * F)) := by rw [hcom]; simp only [mul_assoc]
    _ = J := by rw [inverseRoot_square hE, Ring.mul_inverse_cancel _ hunit, mul_one]

end Matrix

def switchOrder (d : Windowed) (evenOrder : ℕ) (s : Species) : ℕ :=
  match s with
  | .scalar => 20
  | .odd => d.order
  | .polar => evenOrder

def packet (d : Windowed) (W : ℝ) (order : ℕ) (f : Wave) : Wave :=
  let u := fun y => ∫ k in Set.Ioi (0:ℝ), cis (-k*y) * f k *
    (-Complex.I*k)^(-(order:ℤ)) / Real.sqrt (4*Real.pi*k)
  iteratedDeriv order (fun y => d.χ (y/W) * u y)

private theorem iteratedDeriv_support (f : Wave) (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

theorem packet_support (d : Windowed) {W : ℝ} (hW : 0 < W) (j : ℕ) (f : Wave) :
    tsupport (packet d W j f) ⊆ Set.Ioo (-W) W := by
  intro t ht
  have hχ : t / W ∈ tsupport d.χ := by
    apply tsupport_comp_subset_preimage d.χ (continuous_id.div_const W)
    apply tsupport_comp_subset (g := Complex.ofReal) rfl
    exact tsupport_mul_subset_left (iteratedDeriv_support _ j ht)
  have hw := d.inside.2 hχ
  exact ⟨by simpa using (lt_div_iff₀ hW).mp hw.1, by simpa using (div_lt_iff₀ hW).mp hw.2⟩

variable {c : Constants} {x : Realized c} {w : Field x}
variable {P : ScalarModel.BH.Shape} {δ : ℝ} {g : Geometry P δ} {n : ℕ}

def axis (D : Surface g) (H : Harmonics) (d : Windowed) (evenOrder : ℕ)
    (W Rd : ℝ) (j : ModeIndex) (f : Wave) (p : Bool) : Amp :=
  let h := realPart (packet d W (switchOrder d evenOrder j.type) f) p
  let u := coefficients D H j h (Rd-1)
  fun k i => (‖k‖ * u false k i + Complex.I*u true k i)/Real.sqrt (2*‖k‖)

theorem axis_eq_rawAxis (D : Surface g) (H : Harmonics) (d : Windowed)
    (evenOrder : ℕ) (W Rd : ℝ) (j : ModeIndex) (f : Wave) (p : Bool) (hj : j.type ≠ .polar) :
    axis D H d evenOrder W Rd j f p = rawAxis D H d W Rd j f p := by
  cases h : j.type <;> simp_all [axis, rawAxis, switchOrder, packet, switched]

theorem scalar_axis_fixed (D D' : Surface g) (H : Harmonics) (d : Windowed)
    (evenOrder : ℕ) (W Rd : ℝ) (j : ModeIndex) (f : Wave) (p : Bool) (hj : j.type = .scalar) :
    axis D H d evenOrder W Rd j f p = axis D' H d evenOrder W Rd j f p := by
  simp [axis, coefficients, hj]

def moments (B : Bank n) (d : Windowed) (W : ℝ) (evenOrder : ℕ) : Prop :=
  ∀ i, (B.channel i).type = .polar → ∀ j < evenOrder,
    let f := fun t => packet d W evenOrder (B.f i) t * (t : ℂ)^j
    Integrable f ∧ (∫ t, f t) = 0

/-- Normalize the actual compressed real Gram matrix on this graph. The
physical frame exposes the corrected axes in the laboratory dilation. -/
def Calibrates {I : Type} [Fintype I] (T : OscFrame w I) (L ε : ℝ)
    (f : I → Bool → Amp) : Prop :=
  let G := rawSkew f
  let F := correction G
  ‖relativeError G‖ < 1 ∧ ‖F - 1‖ ≤ ε ∧
  ∀ i p, Amplitude (f i p) ∧
    (if p then T.p i else T.q i) =ᵐ[volume] dilate L
      (∑ j : I × Bool, F j (i,p) • f j.1 j.2)

theorem Calibrates.exact {I : Type} [Fintype I] {T : OscFrame w I}
    {L ε : ℝ} {f : I → Bool → Amp} (h : Calibrates T L ε f) :
    (correction (rawSkew f))ᵀ * rawSkew f * correction (rawSkew f) = targetSkew I :=
  correction_exact (rawSkew_transpose f) h.1

def radiationRead (B : Bank n) (T : ℝ → OscFrame w (Fin n)) (h : Law)
    (U : ℝ → Unitary x.H x.H) (v : x.H.E) (D ε : ℝ) : Prop :=
  let I := Set.Icc (-D) D
  ∃ (y : ∀ a ∈ I, Centred (T a) (U a) v) (o : ∀ a ∈ I, Centred (T a) (U a) x.o),
    (∀ a ha, compared (y a ha) (normal B h a a) ε) ∧
    ∀ a ha b hb i j,
      let A := y a ha
      let Z := y b hb
      let P := o a ha
      let Q := o b hb
      ‖⟪A.create i,Z.b j⟫_ℂ‖ ≤ ε ∧
      ‖⟪A.b i,Z.b j⟫_ℂ - ⟪P.b i,Q.b j⟫_ℂ - normal B h a b i j‖ ≤ ε

def measured (w : Field x) (B : Bank n) (H : Harmonics) (graphs : ℝ → Surface g)
    (d : Windowed) (evenOrder : ℕ) (h : Law) (v : x.H.E)
    (τ start W Rd duration R ε : ℝ) : Prop :=
  let L := length c R
  moments B d W evenOrder ∧
  ∃ T : ℝ → OscFrame w (Fin n),
    (∀ a ∈ Set.Icc (-duration) duration, (graphs (τ+a)).τ = τ+a ∧
      Calibrates (T a) L ε
        (fun i => axis (graphs (τ+a)) H d evenOrder W Rd (B.channel i) (B.f i))) ∧
    (∀ a ∈ Set.Icc (-duration) duration, ∀ i, (B.channel i).type = .scalar →
      (T a).q i =ᵐ[volume] (T 0).q i ∧ (T a).p i =ᵐ[volume] (T 0).p i) ∧
    radiationRead B T h (runAt x L τ start) v duration ε

end QG.Canonical.GraphDetectors
