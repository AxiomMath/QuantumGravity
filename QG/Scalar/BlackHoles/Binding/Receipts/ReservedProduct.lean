import QG.Scalar.BlackHoles.Binding.Receipts.ReservedSinglet
import QG.Scalar.Fields.Occupation.Rounding

/-! Exact coherent factorization and shell support of the physical reserved digits. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Boson QG.Scalar.Binding.ReservedRegister QG.Scalar.Fields
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding

open private slotSplit slotSplit_coherent legMask_sum slotInsert insertVector coherent_inner
  zeroVector zeroVector_coe vacancy_eq_pull legProjection_coherent legMask_valid
  from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
open private reservedSinglet_wave_frequency from QG.Scalar.BlackHoles.Binding.Receipts.ReservedSinglet

variable {c : Constants} (x : Realized c) {H : Harmonics} (a : Body.Reserve H)

private theorem reservedInsert_coherent_pairing (j k : ℕ) (hk : k ∈ Body.neighbours j)
    (m : ℕ) (v : x.H.E) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f, (registerMap a x).insert j k m v⟫_ℂ =
      ⟪x.F.expVec f, (registerMap a x).Q j v⟫_ℂ *
        ⟪x.F.expVec f, (↑(insertVector a x j k hk m) : x.H.E)⟫_ℂ := by
  let V := reservedIntervals a j
  let S := slotSplit a x j
  let g : ValidAmp := ⟨f, hf⟩
  let left := legCoherent x V false g
  let right := legCoherent x V true g
  let vacuum := zeroVector a x j
  let letter := insertVector a x j k hk m
  have hJoin : S.pair left right = x.F.expVec f := by
    exact (slotSplit_coherent a x j g g).trans (congrArg x.F.expVec (legMask_sum c V g))
  have hVacuum : ⟪vacuum, right⟫_ℂ = 1 := by
    change ⟪(↑(zeroVector a x j) : x.H.E), x.F.expVec (legMask c V true f)⟫_ℂ = _
    rw [zeroVector_coe, Fock.o, coherent_inner x zero_amplitude (legMask_valid V true hf)]
    simp [pairAmp]
  have hLetter : ⟪right, letter⟫_ℂ = ⟪x.F.expVec f, (↑letter : x.H.E)⟫_ℂ := by
    change ⟪x.F.expVec (legMask c V true f), (↑letter : x.H.E)⟫_ℂ = _
    rw [← legProjection_coherent x V true hf,
      (legSpace x V true).inner_starProjection_left_eq_right,
      (legSpace x V true).starProjection_eq_self_iff.mpr letter.property]
  have hInsertAdj : ((registerMap a x).insert j k m).adjoint = S.right.pull (outer vacuum letter) := by
    change (slotInsert a x j k m).adjoint = _
    rw [slotInsert, dite_eq_left hk, ← QG.Witness.pullAdjoint, ScalarModel.outer,
      InnerProductSpace.adjoint_rankOne]
    rfl
  have hQAdj : ((registerMap a x).Q j).adjoint = S.right.pull (outer vacuum vacuum) := by
    change (vacancy a x j).adjoint = _
    rw [vacancy_eq_pull, ← QG.Witness.pullAdjoint, ScalarModel.outer,
      InnerProductSpace.adjoint_rankOne]
  calc
    _ = ⟪S.pair left (⟪letter, right⟫_ℂ • vacuum), v⟫_ℂ := by
      rw [← ((registerMap a x).insert j k m).adjoint_inner_left, hInsertAdj, ← hJoin,
        S.second, ScalarModel.outer, InnerProductSpace.rankOne_apply]
    _ = ⟪S.pair left vacuum, v⟫_ℂ * ⟪right, letter⟫_ℂ := by
      let P := QG.Witness.pairWith (QG.Scalar.Records.swapLegs S) left
      change ⟪P (⟪letter, right⟫_ℂ • vacuum), v⟫_ℂ = ⟪P vacuum, v⟫_ℂ * ⟪right, letter⟫_ℂ
      rw [map_smul, inner_smul_left, inner_conj_symm, mul_comm]
    _ = _ := by
      rw [hLetter, ← ((registerMap a x).Q j).adjoint_inner_left, hQAdj, ← hJoin,
        S.second, ScalarModel.outer, InnerProductSpace.rankOne_apply, hVacuum, one_smul]

/-- A finite superposition of the actual insertions is the coherent Fock
product of the same vacant input and the same superposition of right letters. -/
theorem reservedInsert_sum_coherent_pairing (j k : ℕ) (hk : k ∈ Body.neighbours j)
    (s : Finset ℕ) (z : ℕ → ℂ) (v : x.H.E) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f, ∑ m ∈ s, z m • (registerMap a x).insert j k m v⟫_ℂ =
      ⟪x.F.expVec f, (registerMap a x).Q j v⟫_ℂ *
        ⟪x.F.expVec f, ∑ m ∈ s, z m • (↑(insertVector a x j k hk m) : x.H.E)⟫_ℂ := by
  simp only [inner_sum, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [reservedInsert_coherent_pairing x a j k hk m v hf, mul_left_comm]

private def reservedProductSectors : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem reservedSingletSpan_waves (k : ℕ) {v : x.H.E}
    (hv : v ∈ reservedSingletSpan x a k) (n : ℕ) :
    ∀ᵐ q : Shell n ∂volume, ∀ σ, x.F.wave n v q σ ≠ 0 →
      n ≤ 2 ∧ ∀ i, frequency c (q i) ≤ a.δ k := by
  change v ∈ Submodule.span ℂ (insert x.F.o (range (singlet a x k))) at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rcases Set.mem_insert_iff.mp hw with rfl | ⟨i, rfl⟩
    · by_cases hn : n = 0
      · subst n
        exact ae_of_all _ fun _ _ _ => ⟨by decide, fun i => Fin.elim0 i⟩
      · filter_upwards [vacuum_positive x.F hn] with q hq σ hσ
        exact (hσ (congrFun hq σ)).elim
    · by_cases hn : n = 2
      · subst n
        filter_upwards [reservedSinglet_wave_frequency x a k i] with q hq σ hσ
        exact ⟨le_rfl, hq σ hσ⟩
      · filter_upwards [singlet_other a x k i n hn] with q hq σ hσ
        exact (hσ (congrFun hq σ)).elim
  | zero =>
    have hz : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa only [reservedProductSectors, zero_smul] using (reservedProductSectors x).wave_smul n 0 (0 : x.H.E)
    filter_upwards [hz] with q hq σ hσ
    exact (hσ (congrFun hq σ)).elim
  | add u w _ _ hu hw =>
    filter_upwards [hu, hw, (reservedProductSectors x).wave_add n u w] with q hq hq' hsum σ hσ
    by_cases huσ : x.F.wave n u q σ = 0
    · change x.F.wave n (u + w) q = (x.F.wave n u + x.F.wave n w) q at hsum
      rw [congrFun hsum σ] at hσ
      change x.F.wave n u q σ + x.F.wave n w q σ ≠ 0 at hσ
      exact hq' σ (by simpa only [huσ, zero_add] using hσ)
    · exact hq σ huσ
  | smul z u _ hu =>
    filter_upwards [hu, (reservedProductSectors x).wave_smul n z u] with q hq hmul σ hσ
    apply hq σ
    intro huσ
    apply hσ
    change x.F.wave n (z • u) q = (z • x.F.wave n u) q at hmul
    rw [congrFun hmul σ]
    change z • x.F.wave n u q σ = 0
    rw [huσ, smul_zero]

/-- The physical wave of every reserved superposition has at most two legs.
The total ordinary and rounded frequencies and the rounded-square sum are
uniformly bounded on its support, in the original shell coordinates. -/
theorem reservedSingletSpan_shell_bounds (k : ℕ) {v : x.H.E}
    (hv : v ∈ reservedSingletSpan x a k) (n : ℕ) :
    ∀ᵐ q : Shell n ∂volume, ∀ σ, x.F.wave n v q σ ≠ 0 →
      n ≤ 2 ∧ Body.energy c q ≤ 2 * a.δ k ∧ Guard.A c q ≤ 2 * a.δ k ∧
        Guard.B c q ≤ 2 * (a.δ k)^2 := by
  filter_upwards [reservedSingletSpan_waves x a k hv n] with q hq σ hσ
  obtain ⟨hn, hfreq⟩ := hq σ hσ
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have hδ : 0 ≤ a.δ k := (a.small k).1.1.le
  have hpos (i : Fin n) : 0 ≤ frequency c (q i) := by
    unfold frequency Constants.length
    positivity
  have hround (i : Fin n) : rounded (frequency c (q i)) ≤ frequency c (q i) :=
    (rounded_bounds (hpos i)).2.1
  refine ⟨hn, ?_, ?_, ?_⟩
  · unfold Body.energy
    calc
      _ ≤ ∑ _ : Fin n, a.δ k := Finset.sum_le_sum fun i _ => hfreq i
      _ = (n : ℝ) * a.δ k := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn' hδ
  · unfold Guard.A sumEnergy
    calc
      _ ≤ ∑ _ : Fin n, a.δ k := Finset.sum_le_sum fun i _ => (hround i).trans (hfreq i)
      _ = (n : ℝ) * a.δ k := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn' hδ
  · unfold Guard.B sumEnergy
    calc
      _ ≤ ∑ _ : Fin n, (a.δ k)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hr := rounded_nonneg (hpos i)
        exact (div_le_self (sq_nonneg _) (by linarith)).trans
          (pow_le_pow_left₀ hr ((hround i).trans (hfreq i)) 2)
      _ = (n : ℝ) * (a.δ k)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn' (sq_nonneg _)

/-- The right-hand vector in the coherent factorization lies in the same
physical vacuum-and-singlet span, for arbitrary finite complex weights. -/
theorem reservedInsert_sum_mem_singletSpan (j k : ℕ) (hk : k ∈ Body.neighbours j)
    (s : Finset ℕ) (z : ℕ → ℂ) :
    (∑ m ∈ s, z m • (↑(insertVector a x j k hk m) : x.H.E)) ∈ reservedSingletSpan x a k :=
  (reservedSingletSpan x a k).sum_mem fun m _ =>
    (reservedSingletSpan x a k).smul_mem _ (reservedInsertVector_mem_singletSpan x a j k hk m)

end QG.Scalar.Binding
