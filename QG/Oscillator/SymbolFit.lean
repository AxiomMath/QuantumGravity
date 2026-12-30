import QG.Oscillator.BandSymbol
import QG.Oscillator.JordanEstimate

/-! Simultaneous control of a signed replacement on two different
sets of variables, phase monomials and unbounded occupation indices. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel

variable {H : Hilbert} {n J r w k : ℕ} {σ : Fin n → ℂ} {hbar a R ε δ : ℝ}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

structure SymbolFit (σ : Fin n → ℂ) (J r w : ℕ) (a R ε : ℝ)
    (P : PhasePoly n) (T : Entries n) (M : PhasePoly n) : Prop where
  even : RealEven σ M
  jet : ∀ i : Fin n, modeRadius hbar i ^ (J+1) ∣ M-P
  disk : DiskBound (M-P) R ε
  shift : ∀ i j, weylEntry hh U M i j - T i j ≠ 0 → Shift w i j
  exact_on : ∀ i j, level j ≤ r → weylEntry hh U M i j = T i j
  error : ∀ i j, ‖weylEntry hh U M i j - T i j‖ ≤ ε * growth a j

variable {hh U} {P Q M N : PhasePoly n} {T V : Entries n}

theorem SymbolFit.add (h : SymbolFit hh U σ J r w a R ε P T M)
    (h' : SymbolFit hh U σ J r k a R δ Q V N) :
    SymbolFit hh U σ J r (max w k) a R (ε+δ) (P+Q) (T+V) (M+N) := by
  have he (i j) : weylEntry hh U (M+N) i j - (T+V) i j =
      weylEntry hh U M i j - T i j + (weylEntry hh U N i j - V i j) := by
    simp only [weylEntry,map_add,coreEntry_add,Pi.add_apply]
    abel
  have hp : M+N-(P+Q) = M-P+(N-Q) := by abel
  refine ⟨h.even.add h'.even,fun i => hp.symm ▸ dvd_add (h.jet i) (h'.jet i),
    hp.symm ▸ h.disk.add h'.disk,?_,?_,?_⟩
  · intro i j hij
    by_cases hm : weylEntry hh U M i j - T i j = 0
    · rw [he,hm,zero_add] at hij
      exact (h'.shift i j hij).mono (le_max_right _ _)
    exact (h.shift i j hm).mono (le_max_left _ _)
  · intro i j hj
    rw [← sub_eq_zero,he,h.exact_on i j hj,h'.exact_on i j hj,sub_self,sub_self,add_zero]
  · intro i j
    rw [he,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.error i j) (h'.error i j))

theorem SymbolFit.of_entryBound {b A : ℝ} (he : RealEven σ M)
    (hj : ∀ i : Fin n, modeRadius hbar i ^ (J+1) ∣ M-P)
    (hd : DiskBound (M-P) R ε)
    (hc : ∀ i j, EntryBound w (r+1) b A i j (weylEntry hh U M i j - T i j))
    (hA : 0 ≤ A) (hδ : A * δ ≤ ε) (hb : ∀ j : Occupation n,
      shiftLevel j ^ w * growth b j ≤ δ * growth a j) :
    SymbolFit hh U σ J r w a R ε P T M := by
  refine ⟨he,hj,hd,fun i j hz => ((hc i j).support hz).1,?_,?_⟩
  · intro i j hj
    by_contra hn
    have := ((hc i j).support (sub_ne_zero.mpr hn)).2
    omega
  · exact fun i j => ((hc i j).absorb hA (hb j)).trans
      (mul_le_mul_of_nonneg_right hδ (growth_pos _ _).le)

theorem DiskBound.weaken (h : DiskBound P R ε) (he : ε ≤ δ) : DiskBound P R δ :=
  fun z hz => (h z hz).trans he

theorem choose_tolerance {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ A * δ ≤ ε ∧ B * δ ≤ ε := by
  refine ⟨min (ε/A) (ε/B),by positivity,(le_div_iff₀' hA).mp (min_le_left _ _),
    (le_div_iff₀' hB).mp (min_le_right _ _)⟩

theorem jordan_filter_error (h : JordanEstimate hh U P w a δ)
    {p : Polynomial ℝ} {l : ℕ} (hp : FilterFit hbar (fun _ : Occupation n => 1) a R ε l
      (r+w) p) (he : 0 < ε) (i j : Occupation n) :
    EntryBound w (r+1) a (δ * ε) i j
      (weylEntry hh U (P-P*jointSymbol n hbar p) i j) := by
  let f := fun m : Occupation n => 1 - jointValue p m
  have hf (m) : |f m| ≤ ε * growth a m := by unfold f; rw [abs_sub_comm]; exact hp.error m
  have hd : weight hh U f = 1 - weight hh U (jointValue p) := by
    apply (polyBasis hh U).ext
    intro m
    rw [polyBasis_apply,weight_unitPoly,LinearMap.sub_apply,Module.End.one_apply,weight_unitPoly,
      show f m = 1 - jointValue p m from rfl,Complex.ofReal_sub,sub_smul,Complex.ofReal_one,one_smul]
  have hw : weyl hbar (P-P*jointSymbol n hbar p) =
      jordanAction hbar P (weight hh U f) := by
    rw [map_sub,hd, map_sub,← weyl_joint hh U p]
    change _ - jordanAction hbar (P*jointSymbol n hbar p) 1 = _
    rw [map_mul]
    rfl
  have hu : ∀ m, level m < r+1+w → f m = 0 :=
    fun m hm => sub_eq_zero.mpr (hp.exact_on m (by omega)).symm
  unfold weylEntry
  rw [hw]
  simpa only [Nat.add_sub_cancel] using h (r+1+w) ε he f hu hf i j

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem fit_zero (hn : 0 < n) (hσ : ∀ k, σ k ^ 2 = 1) (J r : ℕ)
    {P : X → PhasePoly n} (hP : SymbolFamily P) (hpar : ∀ x, RealEven σ (P x))
    (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ w : ℕ, ∀ ε : ℝ, 0 < ε → ∃ M, SymbolFamily M ∧
      ∀ x, SymbolFit hh U σ J r w a R ε (P x) 0 (M x) := by
  obtain ⟨A,hA,hd⟩ := hP.disk hR
  obtain ⟨w,B,hB,hj⟩ := hP.jordan hh U (half_pos ha).le
  obtain ⟨D,hD,hg⟩ := growth_absorb (n := n) (half_lt_self ha) w
  refine ⟨w,fun ε he => ?_⟩
  obtain ⟨δ,hδ,hδ₁,hδ₂⟩ := choose_tolerance hA (mul_pos hB hD) he
  obtain ⟨p,hp⟩ := filter_identity hn hh (half_pos ha) R hδ (J+1) (r+w)
  let Z := jointSymbol n hbar p
  have hZ := RealEven.of_weight hh U hσ (weyl_joint hh U p)
  refine ⟨_,hP.sub (hP.mul_const Z),fun x => SymbolFit.of_entryBound
    ((hpar x).sub ((hpar x).mul hZ)) ?_ ?_ ?_ (mul_nonneg hB.le hδ.le)
      (by rwa [mul_right_comm]) hg⟩
  · intro i
    rw [sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (hp.jet i) _)
  · rw [sub_right_comm, sub_self, zero_sub]
    intro z hz
    rw [map_neg,norm_neg]
    exact ((hd x).mul hp.disk z hz).trans hδ₁
  · intro i j
    rw [Pi.zero_apply,Pi.zero_apply,sub_zero]
    exact jordan_filter_error (hj x) hp hδ i j

end QG.Oscillator
