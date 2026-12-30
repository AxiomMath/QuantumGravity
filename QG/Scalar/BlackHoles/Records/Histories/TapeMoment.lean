import QG.Scalar.BlackHoles.Records.Histories.Comparison

/-! Diagonal statistics of the actual digit register in the guide comparison. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BodyLaunch Canonical.GuideOffset

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

def tapeStatistic (g : P.String → ℂ) : Op P.H :=
  ∑ b, g b • diag b

theorem tapeStatistic_entry (g : P.String → ℂ) (v : P.H.E) (b : P.String) :
    ⟪ket b,tapeStatistic g v⟫_ℂ = g b * ⟪ket b,v⟫_ℂ := by
  simp only [tapeStatistic, sum_apply, smul_apply, inner_sum, inner_smul_right,
    diag, mu, ScalarModel.outer, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single b]
  · rw [ket_inner b b, ite_eq_left rfl, mul_one]
  · intro x _ hx
    rw [ket_inner b x, ite_eq_right (Ne.symm hx), mul_zero, mul_zero]
  · simp


theorem tapeStatistic_norm_le (g : P.String → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ b, ‖g b‖ ≤ C) : ‖tapeStatistic g‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  change ‖tapeStatistic g v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2
  have hcoord (b : P.String) :
      (tapeStatistic g v).ofLp b = g b * v.ofLp b := by
    simpa only [ket, EuclideanSpace.basisFun_inner] using tapeStatistic_entry g v b
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [hcoord, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hg b) _) (sq_nonneg _)

theorem read_tapeStatistic {H : Hilbert} (C : Channel H P.H) (ρ : State H)
    (g : P.String → ℂ) :
    ρ.read (C.pull (tapeStatistic g)) = ∑ b, g b * ρ.read (C.pull (diag b)) := by
  have hs (s : Finset P.String) :
      ρ.read (∑ b ∈ s, g b • C.pull (diag b)) = ∑ b ∈ s, g b * ρ.read (C.pull (diag b)) := by
    induction s using Finset.induction_on with
    | empty => simp [Density.read]
    | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, readAdd, readScale, ih]
  simpa only [tapeStatistic, map_sum, map_smul] using hs Finset.univ

theorem read_tapeStatistic_re {H : Hilbert} (C : Channel H P.H) (ρ : State H)
    (g : P.String → ℝ) :
    (ρ.read (C.pull (tapeStatistic (fun b => (g b : ℂ))))).re =
      ∑ b, g b * (ρ.read (C.pull (diag b))).re := by
  rw [read_tapeStatistic, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- A complete channel comparison controls the entire diagonal statistic
with one operator-norm budget, independent of the number of tape labels. -/
theorem tapeStatistic_error {H : Hilbert} {Φ Ψ : Pull H P.H} {δ C : ℝ}
    (h : ErrorLE Φ Ψ δ) (ρ : State H) (g : P.String → ℂ) (hC : 0 < C)
    (hg : ∀ b, ‖g b‖ ≤ C) :
    ‖ρ.read (Φ (tapeStatistic g)) - ρ.read (Ψ (tapeStatistic g))‖ ≤ C * δ := by
  obtain ⟨A, B, hp, he⟩ := h
  obtain ⟨σ, hσ⟩ := channelState A ρ
  obtain ⟨τ, hτ⟩ := channelState B ρ
  have hσ' : Reduced Φ ρ σ := fun T => by rw [(hp T).1, hσ]
  have hτ' : Reduced Ψ ρ τ := fun T => by rw [(hp T).2, hτ]
  rw [← hσ', ← hτ']
  exact (predualBound σ τ hC (tapeStatistic_norm_le g hC.le hg)).trans
    (mul_le_mul_of_nonneg_left (predual_of_error ⟨A, B, hp, he⟩ (Set.mem_univ ρ) hσ' hτ') hC.le)

variable {M : Hilbert} {ε : ℝ} (D₀ : Receiver t L P) (old : Iso M (OldRegister D₀))
    (W : Window D₀ ε)

/-- Any statistic of the vector of port occupations acts as a scalar on each
history column, including at nonzero offset. -/
theorem tapeStatistic_offsetGuide (g : (t.Port → ℕ) → ℂ) (ρ : ℝ) (π : Path t) (v : M.E) :
    tapeStatistic (fun b => g (Driven.units D₀ b)) (offsetGuide D₀ old W ρ π v) =
      g (fun u => (π u).val) • offsetGuide D₀ old W ρ π v := by
  apply eqByTotal (ket_total P.String)
  intro b
  rw [tapeStatistic_entry, inner_smul_right]
  by_cases hb : ⟪ket b,offsetGuide D₀ old W ρ π v⟫_ℂ = 0
  · rw [hb, mul_zero, mul_zero]
  · rw [show Driven.units D₀ b = fun u => (π u).val from
      funext (offsetGuide_number D₀ old W ρ π v b hb)]

variable {Y : Hilbert}
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {δ : ℝ}

variable {D₀ old W}
variable (a : Canonical.BH.Driven.Load A i h d s₀ ε δ)
    (old : Iso (Dits a.old) (OldRegister D₀)) (W : Window D₀ ε) (z : Draw t)
    (S : Split P.H (Register (Residual d R s₀)) Y)

theorem coherentOutput_statistic (hR : 0 < R) (g : (t.Port → ℕ) → ℂ) (ρ : ℝ)
    (v v' : Letters.E) :
    ⟪coherentOutput a D₀ old W z S ρ v',
      S.left.pull (tapeStatistic (fun b => g (Driven.units D₀ b)))
        (coherentOutput a D₀ old W z S ρ v)⟫_ℂ =
      ∑ π, g (fun u => (π u).val) * loadedPair t a z π v v' ρ := by
  let T := S.left.pull (tapeStatistic (fun b => g (Driven.units D₀ b)))
  have hcol (π : Path t) (j : ℕ) (l : Fin a.old) :
      T (pathColumn a D₀ old W S ρ π j l) =
        g (fun u => (π u).val) • pathColumn a D₀ old W S ρ π j l := by
    dsimp only [T, pathColumn]
    rw [S.first, tapeStatistic_offsetGuide D₀ old W]
    exact (pairWith S _).map_smul _ _
  change ⟪coherentOutput a D₀ old W z S ρ v',T (coherentOutput a D₀ old W z S ρ v)⟫_ℂ = _
  conv_lhs => rhs; rw [coherentOutput]
  simp only [map_sum, map_smul, hcol, inner_sum, inner_smul_right, loadedPair,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [← inner_conj_symm (coherentOutput a D₀ old W z S ρ v'),
    pathColumn_read a D₀ old W z S hR ρ v' π j (Finset.mem_range.mp hj)]
  ring

theorem comparison_statistic (g : (t.Port → ℕ) → ℂ) (ρ : ℝ) (v v' : Letters.E) :
    ⟪v', (comparison a D₀ old W z).read ρ
      (tapeStatistic (fun b => g (Driven.units D₀ b))) v⟫_ℂ =
      ∑ π, g (fun u => (π u).val) * loadedPair t a z π v v' ρ := by
  let I := comparison a D₀ old W z
  change ⟪v', sandwich (I.transfer ρ).toContinuousLinearMap
      (I.divide.left.pull (tapeStatistic (fun b => g (Driven.units D₀ b)))) v⟫_ℂ = _
  rw [sandwichEntry]
  exact coherentOutput_statistic a old W z I.divide
    ((zero_lt_one.trans A.floor).trans_le h) g ρ v v'

/-- The occupation law averaged over the stored settings is the classical
contact law, for every offset and every pair of incident vectors. -/
theorem comparison_statistic_average (g : (t.Port → ℕ) → ℂ) (ρ : ℝ) (v v' : Letters.E) :
    uniformAverage (fun z => ⟪v', (comparison a D₀ old W z).read ρ
      (tapeStatistic (fun b => g (Driven.units D₀ b))) v⟫_ℂ) =
      (∑ π : Path t, g (fun u => (π u).val) * (Driven.probability t π : ℂ)) * ⟪v',v⟫_ℂ := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  simp_rw [comparison_statistic a old W, stepAverage_sum, stepAverage_mul_left, loadedPair_average t a hR,
    Finset.sum_mul, mul_assoc]

end QG.Scalar.Records
