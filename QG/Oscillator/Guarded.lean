import QG.Oscillator.Signed
import QG.Oscillator.GuardLower
import QG.Oscillator.GuardWeight

/-! Add one positive diagonal, zero on the band, after the signed
interpolation. Its truncation can grow after the accuracy is fixed.
The resulting weights are uniform in every parameter and accuracy. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel Filter

variable {H : Hilbert} {n r s w J l : ℕ} {hbar a b R ε δ γ L G : ℝ} {σ : Fin n → ℂ}
  {d : Occupation n → ℝ}

/-- The excess over 1+N is reserved for absorbing the signed error. -/
structure WeightControl (r : ℕ) (a L G : ℝ) (d : Occupation n → ℝ) : Prop where
  lower : ∀ j, shiftLevel j ≤ d j
  band : ∀ j, level j ≤ r → d j = shiftLevel j
  steps : LogSteps d L
  upper : ∀ j, d j ≤ G * growth a j
  polynomial : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ j, d j ≤ C * shiftLevel j ^ k

theorem WeightControl.one (h : WeightControl r a L G d) (j) : 1 ≤ d j :=
  (shiftLevel_one _).trans (h.lower _)

theorem WeightControl.cofinite (h : WeightControl r a L G d) : Tendsto d cofinite atTop :=
  tendsto_atTop_mono h.lower shiftLevel_cofinite

theorem WeightControl.base (h : WeightControl r a L G d)
    (hs : LogSteps (shiftLevel (n := n)) L) : WeightControl r a L G (shiftLevel (n := n)) :=
  ⟨fun _ => le_rfl,fun _ _ => rfl,hs,fun j => (h.lower j).trans (h.upper j),h.polynomial.imp
    fun _ hC => hC.imp fun _ h' => ⟨h'.1,fun j => (h.lower j).trans (h'.2 j)⟩⟩

/-- Subtract the prescribed matrix and the added diagonal separately. -/
def signedError (T V : Entries n) (d : Occupation n → ℝ) : Entries n :=
  T - V - diagEntry (d - shiftLevel)

def RelativeEntries (δ : ℝ) (T V : Entries n) (d : Occupation n → ℝ) : Prop :=
  ∀ i j, ‖signedError T V d i j‖ ≤ δ * (d j - shiftLevel j)

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem weylEntry_guard (r s : ℕ) (b : ℝ) (l : ℕ) (γ : ℝ) :
    weylEntry hh U ((γ : ℂ) • guardSymbol n hbar r s b l) =
      diagEntry (guardWeight r s b l γ - shiftLevel) := by
  funext i j
  rw [weylEntry,map_smul,coreEntry_smul,weyl_guardSymbol hh U,coreEntry_weight]
  by_cases he : i = j
  · subst i
    simp [guardWeight,guardValue]
  simp [diagEntry,he]

include hh U in
theorem guardWeight_polynomial (r s : ℕ) (b : ℝ) (l : ℕ) (γ : ℝ) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ j : Occupation n, guardWeight r s b l γ j ≤
      C * shiftLevel j ^ k := by
  obtain ⟨k,C,hC,h⟩ := (SymbolFamily.const (X := Unit)
    ((γ : ℂ) • guardSymbol n hbar r s b l)).entries hh U
  refine ⟨k+1,1+C,by positivity,fun j => ?_⟩
  have h₁ := h () j j
  rw [weylEntry_guard,diagEntry_self,Pi.sub_apply,Complex.norm_real,Real.norm_eq_abs] at h₁
  have h₂ := (le_abs_self _).trans h₁
  have h₃ : shiftLevel j ≤ shiftLevel j ^ (k+1) := by
    simpa using pow_le_pow_right₀ (shiftLevel_one j) (show 1 ≤ k+1 by omega)
  have h₄ := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (shiftLevel_one j) (Nat.le_succ k)) hC.le
  rw [add_mul,one_mul]
  exact (sub_le_iff_le_add'.mp h₂).trans (add_le_add h₃ h₄)

theorem fit_guard (hσ : ∀ k, σ k ^ 2 = 1) (hJ : J+1+4*(r+1) ≤ s)
    (hb : 0 ≤ b) (hγ : 0 ≤ γ) (he : 0 ≤ ε)
    (hd : DiskBound ((γ:ℂ) • guardSymbol n hbar r s b l) R ε)
    (hg : ∀ j : Occupation n, γ * guardValue r s b l j ≤ ε * growth a j) :
    SymbolFit hh U σ J r 0 a R ε 0 0 ((γ:ℂ) • guardSymbol n hbar r s b l) := by
  refine ⟨(RealEven.of_weight hh U hσ (weyl_guardSymbol hh U r s b l)).smul _,
    fun i => by rw [sub_zero]; exact dvd_smul_of_dvd _ (guardSymbol_dvd i r s _ _ _ hJ),
    by rwa [sub_zero],?_,?_,?_⟩
  all_goals simp only [weylEntry_guard,Pi.zero_apply,sub_zero,diagEntry,Pi.sub_apply,
    guardWeight,add_sub_cancel_left]
  · intro i j hij
    by_cases h : i = j
    · subst i; exact Shift.refl _ _
    exact False.elim (hij (ite_eq_right h))
  · intro i j hj
    simp [guardValue_zero _ _ _ _ _ hj]
  · intro i j
    split
    · rw [Complex.norm_real,Real.norm_of_nonneg
        (mul_nonneg hγ (guardValue_nonneg r s hb l j))]
      exact hg j
    rw [norm_zero]
    exact mul_nonneg he (growth_pos _ _).le

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {b₀ : X → ℝ} {P : X → PhasePoly n} {K : X → Entries n}

private theorem guard_choice (hn : 0 < n) (hb : 0 < b)
    (hδ : 0 < δ) (hγ : 0 < γ) (he : 0 < ε) (ht : (2 : ℝ)^(n+1)*ε ≤ δ*γ)
    (s : ℕ) (hslope : Continuous b₀) (hK : ∀ x, BandMatrix σ r (K x))
    (hc : ∀ i j, Continuous fun x => K x i j)
    {M : X → PhasePoly n} (hM : SymbolFamily M)
    (hf : ∀ x, SymbolFit hh U σ J r w (b/2) R ε (P x) (reference (b₀ x) (K x)) (M x)) :
    ∃ l : ℕ, ∀ x, RelativeEntries δ
      (weylEntry hh U (M x + (γ:ℂ) • guardSymbol n hbar r s b l))
      (reference (b₀ x) (K x)) (guardWeight r s b l γ) := by
  obtain ⟨k,C,hC,hpoly⟩ := signed_error_polynomial hh U hslope hK hc hM
  obtain ⟨l,hl⟩ := guard_dominate hn s hb he hC k
  refine ⟨l,fun x i j => ?_⟩
  have hsum (Q : PhasePoly n) :
      weylEntry hh U (M x + Q) i j = weylEntry hh U (M x) i j + weylEntry hh U Q i j := by
    rw [weylEntry,map_add,coreEntry_add]
  simp only [signedError,Pi.sub_apply,hsum,weylEntry_guard]
  rw [add_sub_right_comm,add_sub_cancel_right,guardWeight,add_sub_cancel_left]
  by_cases hj : level j ≤ r
  · rw [(hf x).exact_on i j hj,sub_self,norm_zero,guardValue_zero _ _ _ _ _ hj,mul_zero,mul_zero]
  have ht' := (le_min (hpoly x i j) ((hf x).error i j)).trans (hl j)
  rw [← mul_assoc]
  exact ht'.trans (mul_le_mul ht (guardValue_ge r s hb.le l j (lt_of_not_ge hj))
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (guard1_ge_one s hb.le l (j i)))
    (mul_pos hδ hγ).le)

theorem SymbolFit.weaken {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}
    {M P : PhasePoly n} {V : Entries n}
    (h : SymbolFit hh U σ J r w b R δ P V M)
    (hb : b ≤ a) (hδ : 0 ≤ δ) (hle : δ ≤ ε) :
    SymbolFit hh U σ J r w a R ε P V M :=
  ⟨h.even,h.jet,h.disk.weaken hle,h.shift,h.exact_on,fun i j =>
    (h.error i j).trans (mul_le_mul hle (growth_mono hb j) (growth_pos _ _).le (hδ.trans hle))⟩

/-- Uniform width and diagonal estimates precede both the relative
smallness request and the absolute approximation request. -/
theorem fit_guarded (hn : 0 < n) (hσ : ∀ k, σ k ^ 2 = 1) (J : ℕ)
    (hslope : Continuous b₀) (hP : SymbolFamily P) (hpar : ∀ x, RealEven σ (P x))
    (hK : ∀ x, BandMatrix σ r (K x)) (hc : ∀ i j, Continuous fun x => K x i j)
    (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ (w : ℕ) (L G : ℝ), r ≤ w ∧ 0 < L ∧ 0 < G ∧ LogSteps (shiftLevel (n := n)) L ∧
      ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ d : Occupation n → ℝ, WeightControl r a L G d ∧
        ∃ M, SymbolFamily M ∧ ∀ x,
          SymbolFit hh U σ J r w a R ε (P x) (reference (b₀ x) (K x)) (M x) ∧
          RelativeEntries δ (weylEntry hh U (M x)) (reference (b₀ x) (K x)) d := by
  let s := J+1+4*(r+1)
  obtain ⟨b,hb,hb',hba,G,hG,hg⟩ := guardValue_growth n r s ha
  obtain ⟨A,hA,hd⟩ := guardSymbol_bound n hh r s R hR
  obtain ⟨D,hD,hdg⟩ := growth_absorb (n := n) ha 1
  obtain ⟨L,hL,hl⟩ := guardWeight_logSteps n r s
  obtain ⟨w,hw,hfit⟩ := fit_signed hh U hn hσ J hslope hP hpar hK hc (half_pos hb) hR
  have hbase : LogSteps (shiftLevel (n := n)) L := by
    have hz : guardWeight (n := n) r s b 0 0 = shiftLevel := funext fun j => by
      rw [guardWeight,zero_mul,add_zero]
    rw [← hz]
    exact hl b hb.le hb' 0 0 le_rfl zero_le_one
  refine ⟨w,L,D+G,hw,hL,by positivity,hbase,fun δ ε hδ he => ?_⟩
  obtain ⟨y,hy,hyA,hyG⟩ := choose_tolerance hA hG (half_pos he)
  let γ := min y 1
  have hγ : 0 < γ := lt_min hy zero_lt_one
  have hy' : γ ≤ y := min_le_left _ _
  have hγ' : γ ≤ 1 := min_le_right _ _
  let t := min (ε/2) (δ*γ/(2:ℝ)^(n+1))
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht' : (2:ℝ)^(n+1)*t ≤ δ*γ :=
    (le_div_iff₀' (by positivity : 0 < (2:ℝ)^(n+1))).mp (min_le_right _ _)
  obtain ⟨V,hV,hv⟩ := hfit t ht
  obtain ⟨l,hel⟩ := guard_choice hh U hn hb hδ hγ ht ht' s hslope hK hc hV hv
  have hu (j : Occupation n) : guardWeight r s b l γ j ≤ (D+G)*growth a j := by
    rw [guardWeight,add_mul]
    refine add_le_add ?_ ((mul_le_of_le_one_left (guardValue_nonneg r s hb.le l j) hγ').trans
      (hg l j))
    simpa only [growth,zero_mul,Real.exp_zero,mul_one,pow_one] using hdg j
  let Q := (γ:ℂ) • guardSymbol n hbar r s b l
  have hQ : SymbolFit hh U σ J r 0 a R (ε/2) 0 0 Q := by
    apply fit_guard hh U hσ (le_refl s) hb.le hγ.le (half_pos he).le
    · apply ((hd b hb.le hb' l).smul _).weaken
      rw [Complex.norm_real,Real.norm_of_nonneg hγ.le,mul_comm]
      exact (mul_le_mul_of_nonneg_left hy' hA.le).trans hyA
    · intro j
      refine (mul_le_mul_of_nonneg_left (hg l j) hγ.le).trans ?_
      rw [← mul_assoc,mul_comm γ]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hy' hG.le).trans hyG)
        (growth_pos _ _).le
  refine ⟨_,⟨shiftLevel_le_guardWeight r s hb.le hγ.le l,fun j hj => by
    rw [guardWeight,guardValue_zero r s b l j hj,mul_zero,add_zero],
    hl b hb.le hb' l γ hγ.le hγ',hu,guardWeight_polynomial hh U r s b l γ⟩,
    _,hV.add (SymbolFamily.const Q), fun x => ⟨?_,hel x⟩⟩
  have h := ((hv x).weaken ((half_lt_self hb).le.trans hba) ht.le
    (min_le_left _ _ : t ≤ ε/2)).add hQ
  simpa only [max_eq_left (Nat.zero_le _),add_halves,add_zero] using h

end QG.Oscillator
