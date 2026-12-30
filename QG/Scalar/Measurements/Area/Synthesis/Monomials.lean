import QG.Scalar.Measurements.Area.Synthesis.Far
import QG.Boson.Gaussian.Representation

/-! Quantitative synthesis of a Wick power from ordinary Gaussian monomials. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement QG.Scalar.Measurements.Area.Physical
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {K : Hilbert} {h : ℝ}

/-- Coefficient of the degree `n-2j` ordinary monomial in the normalized
coherent exponential, for white norm rescaling `r` and covariance `q`. -/
def wickOccupationCoefficient (r : ℝ) (q : ℂ) (n j : ℕ) : ℂ :=
  (r : ℂ)^n * (-q/2)^j / ((j.factorial : ℂ) * ((n-2*j).factorial : ℂ))

private theorem wickOccupationCoefficient_bound {r : ℝ} (hr : 0 ≤ r) {q : ℂ}
    (hq : ‖q‖ ≤ 1) (n j : ℕ) : ‖wickOccupationCoefficient r q n j‖ ≤ r^n := by
  have hp : ‖-q / 2‖ ≤ 1 := by
    rw [norm_div, norm_neg, Complex.norm_ofNat]
    linarith
  have hd (k : ℕ) : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hn : ‖(-q / 2)^j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp
  rw [wickOccupationCoefficient, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hden : (1 : ℝ) ≤ (j.factorial : ℝ) * ((n-2*j).factorial : ℝ) :=
    one_le_mul_of_one_le_of_one_le (hd _) (hd _)
  exact ((div_le_div_iff_of_pos_right (zero_lt_one.trans_le hden)).2
    (mul_le_mul_of_nonneg_left hn (pow_nonneg hr _))).trans
    (by simpa only [mul_one] using div_le_self (pow_nonneg hr n) hden)

/-- On the actual Segal representation, the monomial synthesis budget at
`T²` gives the required commutant approximation for an occupation `n ≤ T`.
The readback hypothesis is the exact Segal Wick-power identity for this
specific occupation and its normalized white linear variable. -/
theorem occupation_approximation_of_white_monomials (F : Fock K h)
    (S : Sectors K) (b : WhiteBasis) {M : Algebra K} {f : Amp} {T D r : ℝ}
    (hT : 2 ≤ T) (hD : 1 ≤ D) (hr : 0 ≤ r) (hrT : r ≤ T)
    {q : ℂ} (hq : ‖q‖ ≤ 1) (g : (ℕ → ℝ) → ℂ) {n : ℕ} (hn : (n : ℝ) ≤ T)
    (hRead : S.gaussian b (F.number.P {(n : ℝ)} (F.expVec f)) =
      ∑ j ∈ Finset.range (n/2+1), wickOccupationCoefficient r q n j •
        sqRep Gaussian.law (fun x => g x ^ (n-2*j)))
    (hMono : ∀ k : ℕ, k ≤ n → ∃ A : Op K, A ∈ commutant M ∧
      ‖(S.gaussian b).symm (sqRep Gaussian.law (fun x => g x ^ k)) - A F.o‖ ≤
        Real.exp (-(T^2)^2) ∧ ‖A‖ ≤ Real.exp ((T^2) ^ D)) :
    ∃ A : Op K, A ∈ commutant M ∧
      ‖F.number.P {(n : ℝ)} (F.expVec f) - A F.o‖ ≤ Real.exp (-T^2) ∧
      ‖A‖ ≤ Real.exp (T ^ (2*D+2)) := by
  classical
  let J := Finset.range (n/2+1)
  let c (j : ℕ) := wickOccupationCoefficient r q n j
  let v (j : ℕ) := (S.gaussian b).symm (sqRep Gaussian.law (fun x => g x ^ (n-2*j)))
  choose B hB hErr hNorm using hMono
  let A (j : ℕ) := B (n-2*j) (Nat.sub_le _ _)
  let Y := ∑ j ∈ J, c j • A j
  have hT₀ : 0 ≤ T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have hCard : (J.card : ℝ) ≤ T+1 := by
    simp only [J, Finset.card_range, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact (by exact_mod_cast Nat.div_le_self n 2 : ((n/2 : ℕ) : ℝ) ≤ n).trans hn
  have hCoeff (j : ℕ) : ‖c j‖ ≤ Real.exp (T^2) := by
    refine (wickOccupationCoefficient_bound hr hq n j).trans ?_
    have hExp : r ≤ Real.exp T := hrT.trans (by have hh := Real.add_one_le_exp T; linarith)
    calc
      _ ≤ (Real.exp T)^n := pow_le_pow_left₀ hr hExp n
      _ = Real.exp (T * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hn hT₀)
  have hCoeffSum : (∑ j ∈ J, ‖c j‖) ≤ Real.exp (2*T^2) := by
    calc
      _ ≤ (J.card : ℝ) * Real.exp (T^2) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum (fun j _ => hCoeff j)
      _ ≤ (T+1) * Real.exp (T^2) := mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
      _ ≤ Real.exp T * Real.exp (T^2) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp T) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg hT₀ (sub_nonneg.mpr hT₁)]
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro X hX
    show Y * X = X * Y
    simp only [Y, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [(hB (n-2*j) (Nat.sub_le _ _) X hX).eq]
  · have hCol : F.number.P {(n : ℝ)} (F.expVec f) = ∑ j ∈ J, c j • v j := by
      simpa only [map_sum, map_smul, LinearIsometryEquiv.symm_apply_apply] using
        congrArg (S.gaussian b).symm hRead
    rw [hCol, show Y F.o = ∑ j ∈ J, c j • A j F.o by simp [Y], ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ J, ‖c j‖ * Real.exp (-(T^2)^2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_left (hErr (n-2*j) (Nat.sub_le _ _)) (norm_nonneg _)
      _ ≤ Real.exp (2*T^2) * Real.exp (-(T^2)^2) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hCoeffSum (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hs : 4 ≤ T^2 := by nlinarith
        nlinarith only [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hs), sq_nonneg T]
  · have hBase : (T^2) ^ D = T ^ (2*D) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT₀]
      norm_num
    calc
      ‖Y‖ ≤ ∑ j ∈ J, ‖c j‖ * Real.exp ((T^2)^D) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hNorm (n-2*j) (Nat.sub_le _ _)) (norm_nonneg _)
      _ ≤ Real.exp (2*T^2) * Real.exp ((T^2)^D) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hCoeffSum (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, hBase]
        apply Real.exp_le_exp.mpr
        have hMono : T^2 ≤ T ^ (2*D) := by
          rw [← Real.rpow_natCast T 2]
          exact Real.rpow_le_rpow_of_exponent_le hT₁ (by norm_num; linarith)
        have hTwo : 3 ≤ T^2 := by nlinarith
        calc
          _ ≤ 3 * T ^ (2*D) := by linarith
          _ ≤ (T^2) * T ^ (2*D) := mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hT₀ _)
          _ = _ := by
            rw [← Real.rpow_natCast T 2, ← Real.rpow_add (zero_lt_two.trans_le hT)]
            push_cast
            congr 1
            ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H H' : Harmonics} {I I' : Band}

/-- The monomial approximation at cutoff `T²` can be evaluated on the white
coefficient at cutoff `T`. This combines the monomial supply and ordinary
Segal readback with the physical rough defect, uniformly on `L ≥ 1`. -/
theorem interval_farTail_of_white_monomials (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (species : Set Species) {Y : Profile} (hY : chosen species Y) (hAdmit : B.Admitted Y)
    {D : ℝ} (hD : 1 ≤ D) {m : ℝ} (hm : 1 < m)
    (fT : ℝ → Amp) (hfT : ∀ T, Amplitude (fT T)) {M : ℝ} (hM : 0 ≤ M)
    (hNorm : ∀ T ≥ 1, normAmp (fT T) ≤ M)
    (hApprox : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      normAmp (B.test Y - fT T) ≤ C * T ^ (-(k : ℤ)))
    {r : ℝ} (hr : 0 ≤ r) (q : ℝ → ℂ) (hq : ∀ T ≥ 2, ‖q T‖ ≤ 1)
    (g : ℝ → (ℕ → ℝ) → ℂ)
    (hRead : ∀ T ≥ 2, ∀ n : ℕ, (n : ℝ) ≤ T →
      S.gaussian b (x.F.number.P {(n : ℝ)} (x.F.expVec (fT T))) =
        ∑ j ∈ Finset.range (n/2+1), wickOccupationCoefficient r (q T) n j •
          sqRep Gaussian.law (fun y => g T y ^ (n-2*j)))
    {U₀ : ℝ} (hMono : ∀ L ≥ 1, ∀ U ≥ max U₀ (1 + Real.log L), ∀ T ≥ 2, T ≤ U →
      ∀ k : ℕ, (k : ℝ) ≤ T → ∃ A : Op x.H,
        A ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
        ‖(S.gaussian b).symm (sqRep Gaussian.law (fun y => g T y ^ k)) - A x.F.o‖ ≤
          Real.exp (-U^2) ∧ Real.log (1 + ‖A‖) ≤ U ^ D) :
    ∃ T₀ ≥ (2 : ℝ), ∃ C > (0 : ℝ), ∃ E > (0 : ℝ), ∀ L ≥ 1,
      ∀ Λ ≥ max T₀ (1 + Real.log L),
      let R := max 1 (L * shearRadius a)
      let N := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
      (∀ Z, chosen species Z → smoothList Z I.range →
        unitaryOp (x.F.D (B.test Z)) ∈
          generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R))) →
      let p := 4 * Λ ^ (2*D+2+2)
      let v := column w B L Y
      (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-p)), ENNReal.ofReal
        (u⁻¹ * areaPrimalColumn N u⁻¹ v v x.F.o)) ≤
        2 * (ENNReal.ofReal ((C * 4 ^ m) * (p ^ (1-m) / (m-1)) +
          2 * ‖v‖ ^ 2 * Real.exp (-(p / 2))) + ENNReal.ofReal (E * (1 + Real.log L)^5 / L)) := by
  have hD' : 1 ≤ 2*D+2 := by linarith
  obtain ⟨T₀, hT₀, C, hC, E, hE, hFar⟩ := interval_farTail_of_occupations
    w B B' t a S b hBoundary hAssigned species hY hAdmit hD' hm fT hfT hM hNorm hApprox
  refine ⟨max T₀ (max r U₀), hT₀.trans (le_max_left _ _), C, hC, E, hE, ?_⟩
  intro L hL Λ hΛ R N hOrd
  have hBase : max T₀ (max r U₀) ≤ Λ := (le_max_left _ _).trans hΛ
  apply hFar L hL Λ ((le_max_left _ _).trans hBase) hOrd
  intro T hT n hn
  have hTwo : 2 ≤ T := hT₀.trans ((le_max_left _ _).trans (hBase.trans hT))
  have hrT : r ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (hBase.trans hT))
  have hProd : 0 ≤ T * (T-1) := by
    exact mul_nonneg (by linarith) (by linarith)
  have hTT : T ≤ T^2 := by nlinarith only [hProd]
  have hU₀ : U₀ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans (hBase.trans hT))
  have hUL : 1 + Real.log L ≤ T := (le_max_right _ _).trans (hΛ.trans hT)
  apply occupation_approximation_of_white_monomials x.F S b hTwo hD hr hrT (hq T hTwo) (g T) hn
    (hRead T hTwo n hn)
  intro k hk
  have hkT : (k : ℝ) ≤ T := (by exact_mod_cast hk : (k : ℝ) ≤ n).trans hn
  obtain ⟨A, hA, hErr, hPrice⟩ := hMono L hL (T^2) ((max_le hU₀ hUL).trans hTT) T hTwo hTT k hkT
  refine ⟨A, hA, hErr, ?_⟩
  have hp := (Real.log_le_iff_le_exp (by positivity : 0 < 1 + ‖A‖)).mp hPrice
  linarith

end QG.Scalar.Measurements.Area.Synthesis
