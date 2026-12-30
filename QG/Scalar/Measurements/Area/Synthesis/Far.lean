import QG.Scalar.Measurements.Area.Synthesis.Coherent
import QG.Scalar.Measurements.Area.Enclosures.RoughCost
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFarTail

/-! Occupation synthesis with an operator-norm budget on the transported interval. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement
open QG.Scalar.Measurements.Area.Physical
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {K : Hilbert} {h : ℝ}

private theorem norm_sum_sub_le {V : Type*} [SeminormedAddCommGroup V]
    (s : Finset ℕ) (v w : ℕ → V) (δ : ℝ) (hδ : ∀ n ∈ s, ‖v n - w n‖ ≤ δ) :
    ‖(∑ n ∈ s, v n) - ∑ n ∈ s, w n‖ ≤ (s.card : ℝ) * δ := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le s _).trans (by simpa using Finset.sum_le_sum hδ)

/-- The normalized finite sum stays in the same commutant. Its norm and
vacuum error accrue only a factor from the number of retained occupations. -/
theorem coherentTruncation_commutant (F : Fock K h) {M : Algebra K} {D T : ℝ}
    (hD : 1 ≤ D) (hT : 2 ≤ T) {f : Amp} (hf : Amplitude f)
    (hOcc : ∀ n : ℕ, (n : ℝ) ≤ T → ∃ A : Op K, A ∈ commutant M ∧
      ‖F.number.P {(n : ℝ)} (F.expVec f) - A F.o‖ ≤ Real.exp (-T^2) ∧
      ‖A‖ ≤ Real.exp (T ^ D)) :
    ∃ A : Op K, A ∈ commutant M ∧
      ‖coherentTruncation F T f - A F.o‖ ≤ (T+1) * Real.exp (-T^2) ∧
      Real.log (1 + ‖A‖) ≤ T ^ (D+2) := by
  classical
  let J := Finset.range (⌊T⌋₊+1)
  have hT₀ : 0 ≤ T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have hIndex (n : ℕ) (hn : n ∈ J) : (n : ℝ) ≤ T :=
    (Nat.le_floor_iff hT₀).mp (Finset.mem_range_succ_iff.mp hn)
  choose A hComm hErr hNorm using hOcc
  let B (n : ℕ) := if hn : n ∈ J then A n (hIndex n hn) else 0
  have hB (n : ℕ) (hn : n ∈ J) : B n = A n (hIndex n hn) := dite_eq_left hn
  let Y := coherentCoefficient f • ∑ n ∈ J, B n
  have hC := coherentCoefficient_norm_le_one hf
  have hCard : (J.card : ℝ) ≤ T + 1 := by
    simp only [J, Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le hT₀) le_rfl
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro X hX
    show Y * X = X * Y
    simp only [Y, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun n hn => by
      rw [hB n hn, (hComm n (hIndex n hn) X hX).eq]
  · change ‖coherentCoefficient f • (∑ n ∈ J, F.number.P {(n : ℝ)} (F.expVec f)) -
      Y F.o‖ ≤ _
    have hApply : Y F.o = coherentCoefficient f • ∑ n ∈ J, B n F.o := by simp [Y]
    rw [hApply, ← smul_sub, norm_smul]
    calc
      _ ≤ 1 * ((J.card : ℝ) * Real.exp (-T^2)) := by
        refine mul_le_mul hC (norm_sum_sub_le J _ _ _ ?_) (norm_nonneg _) zero_le_one
        intro n hn
        rw [hB n hn]
        exact hErr n (hIndex n hn)
      _ ≤ (T+1) * Real.exp (-T^2) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
  · have hYn : ‖Y‖ ≤ (T+1) * Real.exp (T ^ D) := by
      have hs : ‖∑ n ∈ J, B n‖ ≤ (J.card : ℝ) * Real.exp (T ^ D) := by
        refine (norm_sum_le J B).trans ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun n hn => hB n hn ▸ hNorm n (hIndex n hn)
      rw [show Y = coherentCoefficient f • ∑ n ∈ J, B n by rfl, norm_smul]
      calc
        _ ≤ 1 * ((J.card : ℝ) * Real.exp (T ^ D)) := mul_le_mul hC hs (norm_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
    have hp : 1 ≤ Real.exp (T ^ D) := Real.one_le_exp (Real.rpow_nonneg hT₀ _)
    have ht' : T + 1 ≤ 2 * T := by linarith
    have hx : T + 1 ≤ T ^ (D+1) := by
      refine ht'.trans ((mul_le_mul_of_nonneg_right hT hT₀).trans ?_)
      rw [← pow_two, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hT₁ (by push_cast; linarith)
    have hPower : T ^ D + (T + 1) ≤ T ^ (D+2) := by
      calc
        _ ≤ 2 * T ^ (D+1) := by
          have hmono := Real.rpow_le_rpow_of_exponent_le hT₁ (show D ≤ D+1 by linarith)
          linarith
        _ ≤ T * T ^ (D+1) := mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg hT₀ _)
        _ = _ := by
          conv_lhs => congr; rw [← Real.rpow_one T]
          rw [← Real.rpow_add (by positivity)]
          congr 1
          ring
    have hExp : 1 + ‖Y‖ ≤ Real.exp (T ^ (D+2)) := by
      calc
        _ ≤ (T+2) * Real.exp (T ^ D) := by linarith
        _ ≤ Real.exp (T+1) * Real.exp (T ^ D) :=
          mul_le_mul_of_nonneg_right (by have h := Real.add_one_le_exp (T+1); linarith) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hExp

/-- The sectorwise exponential synthesis and the one-body approximation
give the full column budget with a squared error at every log-tail order. -/
theorem coherentColumn_polynomialBudget (F : Fock K h) {D : ℝ}
    (hD : 1 ≤ D) {f : Amp} (hf : Amplitude f) (fT : ℝ → Amp)
    (hfT : ∀ T, Amplitude (fT T)) {S : ℝ} (hS : 0 ≤ S)
    (hNorm : ∀ T ≥ 1, normAmp (fT T) ≤ S)
    (hApprox : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      normAmp (f - fT T) ≤ C * T ^ (-(k : ℤ)))
    (m : ℝ) :
    ∃ T₀ ≥ (2 : ℝ), ∃ C > (0 : ℝ), ∀ (M : Algebra K), ∀ T ≥ T₀,
      (∀ n : ℕ, (n : ℝ) ≤ T → ∃ A : Op K, A ∈ commutant M ∧
        ‖F.number.P {(n : ℝ)} (F.expVec (fT T)) - A F.o‖ ≤ Real.exp (-T^2) ∧
        ‖A‖ ≤ Real.exp (T ^ D)) →
      ∃ A : Op K, A ∈ commutant M ∧
        ‖F.D f F.o - A F.o‖ ^ 2 ≤ C * T ^ ((D+2)*(-m)) ∧
        Real.log (1 + ‖A‖) ≤ T ^ (D+2) := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((D+2)*m / 2)
  obtain ⟨C, hC, hRate⟩ := coherentTruncation_rapid F hf fT hfT hS hNorm hApprox k
  have hLim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ)+1)
    (1 : ℝ) zero_lt_one
  have hEv : ∀ᶠ T : ℝ in atTop, T ^ ((k : ℝ)+1) * Real.exp (-T) ≤ 1 := by
    filter_upwards [(tendsto_order.1 hLim).2 1 zero_lt_one] with T hT
    simpa only [neg_one_mul] using hT.le
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hRate.and hEv)
  refine ⟨max 2 T₀, le_max_left _ _, (C+2)^2, by positivity, ?_⟩
  intro M T hT hOcc
  have hTwo := (le_max_left 2 T₀).trans hT
  have hOne : 1 ≤ T := by linarith
  have hPos : 0 < T := zero_lt_one.trans_le hOne
  have ⟨hCut, hExp⟩ := hT₀ T ((le_max_right 2 T₀).trans hT)
  have hExp' : T * Real.exp (-T) ≤ T ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    apply (le_div_iff₀ (pow_pos hPos _)).mpr
    rw [Real.rpow_add hPos, Real.rpow_natCast, Real.rpow_one] at hExp
    convert hExp using 1
    ring
  have hSect : (T+1) * Real.exp (-T^2) ≤ 2 * T ^ (-(k : ℤ)) := by
    have hSq : T ≤ T^2 := by nlinarith only [mul_nonneg hPos.le (sub_nonneg.mpr hOne)]
    calc
      _ ≤ (2*T) * Real.exp (-T) := by
        exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (neg_le_neg hSq))
          (Real.exp_pos _).le (by positivity)
      _ = 2 * (T * Real.exp (-T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp' (by norm_num)
  obtain ⟨A, hA, hOccErr, hPrice⟩ := coherentTruncation_commutant F hD hTwo (hfT T) hOcc
  refine ⟨A, hA, ?_, hPrice⟩
  have hErr : ‖F.D f F.o - A F.o‖ ≤ (C+2) * T ^ (-(k : ℤ)) := by
    calc
      _ ≤ ‖F.D f F.o - coherentTruncation F T (fT T)‖ +
          ‖coherentTruncation F T (fT T) - A F.o‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * T ^ (-(k : ℤ)) + 2 * T ^ (-(k : ℤ)) := add_le_add hCut (hOccErr.trans hSect)
      _ = _ := by ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hErr 2).trans ?_
  rw [mul_pow, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast,
    ← Real.rpow_natCast (T ^ (-(k : ℝ))) 2, ← Real.rpow_mul hPos.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num; linarith)) (sq_nonneg _)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H H' : Harmonics} {I I' : Band}

private theorem intervalAlgebra_transported_generated (w : Field x) (B : FlatInverse e H I)
    (species : Set Species) (L : ℝ) :
    ∃ J : Algebra x.H, pullOp (intervalTransport x L) '' intervalAlgebra w B species L =
      generated J := by
  let J : Algebra x.H := {A | ∃ Y, chosen species Y ∧ smoothList Y I.range ∧ A = intervalRead w B L Y}
  exact ⟨_, markPull_generated (intervalTransport x L) J⟩

/-- The logarithmic far tail for the actual physical column follows from
sectorwise commutant synthesis and the enlarged half-graph defect. The
cutoff threshold and both constants precede the physical scale. -/
theorem interval_farTail_of_occupations (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (species : Set Species) {Y : Profile} (hY : chosen species Y) (hAdmit : B.Admitted Y)
    {D : ℝ} (hD : 1 ≤ D) {m : ℝ} (hm : 1 < m)
    (fT : ℝ → Amp) (hfT : ∀ T, Amplitude (fT T)) {M : ℝ} (hM : 0 ≤ M)
    (hNorm : ∀ T ≥ 1, normAmp (fT T) ≤ M)
    (hApprox : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      normAmp (B.test Y - fT T) ≤ C * T ^ (-(k : ℤ))) :
    ∃ T₀ ≥ (2 : ℝ), ∃ C > (0 : ℝ), ∃ E > (0 : ℝ), ∀ L ≥ 1, ∀ Λ ≥ T₀,
      let R := max 1 (L * shearRadius a)
      let N := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
      (∀ Z, chosen species Z → smoothList Z I.range →
        unitaryOp (x.F.D (B.test Z)) ∈
          generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R))) →
      (∀ T ≥ Λ, ∀ n : ℕ, (n : ℝ) ≤ T → ∃ A : Op x.H, A ∈ commutant N ∧
        ‖x.F.number.P {(n : ℝ)} (x.F.expVec (fT T)) - A x.F.o‖ ≤ Real.exp (-T^2) ∧
        ‖A‖ ≤ Real.exp (T ^ D)) →
      let p := 4 * Λ ^ (D+2)
      let v := column w B L Y
      (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-p)), ENNReal.ofReal
        (u⁻¹ * areaPrimalColumn N u⁻¹ v v x.F.o)) ≤
        2 * (ENNReal.ofReal ((C * 4 ^ m) * (p ^ (1-m) / (m-1)) +
          2 * ‖v‖ ^ 2 * Real.exp (-(p / 2))) + ENNReal.ofReal (E * (1 + Real.log L)^5 / L)) := by
  obtain ⟨T₀, hT₀, C, hC, hBudget⟩ := coherentColumn_polynomialBudget x.F hD
    (B.finite Y hAdmit.1).1 fT hfT hM hNorm hApprox m
  obtain ⟨E, hE, hRough⟩ := interval_roughCost_defect w B B' t a S b hBoundary hAssigned species hY hAdmit
  refine ⟨T₀, hT₀, C, hC, E, hE, ?_⟩
  intro L hL Λ hΛ R N hOrd hOcc p v
  obtain ⟨J, hJ⟩ := intervalAlgebra_transported_generated w B species L
  have hN : N = generated J := hJ
  have hZero : 0 ∈ N := by
    rw [hN]
    exact fun _ _ => Commute.zero_left _
  have hHalf : ∀ X ∈ N, (1 / 2 : ℂ) • X ∈ N := by
    rw [hN]
    intro X hX Z hZ
    show ((1 / 2 : ℂ) • X) * Z = Z * ((1 / 2 : ℂ) • X)
    rw [smul_mul_assoc, mul_smul_comm, (hX Z hZ).eq]
  let ordinary := x.F.D (B.test Y) x.F.o
  have hSplit : ordinary + (v - ordinary) = v := by abel
  have hApprox' (T : ℝ) (hT : Λ ≤ T) : ∃ A : Op x.H,
      (∀ X : Op x.H, X.adjoint ∈ N → Commute A.adjoint X) ∧
      ‖ordinary - A x.F.o‖ ^ 2 ≤ C * T ^ ((D+2)*(-m)) ∧ Real.log (1 + ‖A‖) ≤ T ^ (D+2) := by
    obtain ⟨A, hA, hErr, hPrice⟩ := hBudget N T (hΛ.trans hT) (hOcc T hT)
    refine ⟨A, ?_, hErr, hPrice⟩
    intro X hX
    change Commute (star A) X
    simpa only [star_star] using (hA (star X) hX).star_left
  have hp : 0 < Λ := by linarith
  have hD' : 0 < D+2 := by linarith
  have h := areaPrimalColumn_farTail_of_polynomial_budget hZero hHalf
    ordinary (v-ordinary) v x.F.o hp hD' hm hC.le hApprox'
    (ENNReal.ofReal (E * (1 + Real.log L)^5 / L)) (hRough L hL hOrd)
  simpa only [hSplit, p] using h

end QG.Scalar.Measurements.Area.Synthesis
