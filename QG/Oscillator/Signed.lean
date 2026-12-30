import QG.Oscillator.BandFit
import QG.Oscillator.BandFloor

/-! Two filters with independent exact occupation data. The degree of
the signed symbol can increase with accuracy. Its matrix width is fixed
before choosing either filter. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel

variable {H : Hilbert} {n r J : ℕ} {hbar a R : ℝ} {σ : Fin n → ℂ}
  {X : Type*} [TopologicalSpace X] {b₀ : X → ℝ}

theorem floor_family (n : ℕ) (hbar : ℝ) (hb : Continuous b₀) :
    SymbolFamily (fun x => floorSymbol n hbar (b₀ x)) :=
  SymbolFamily.term _ (Complex.continuous_ofReal.comp (hb.div_const _))

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem weylEntry_floorSymbol (b : ℝ) :
    weylEntry hh U (floorSymbol n hbar b) = diagEntry (fun m => b * level m) := by
  rw [weylEntry,weyl_floorSymbol hh U,coreEntry_weight]

theorem fit_floor (hσ : ∀ k, σ k ^ 2 = 1) (b : ℝ) :
    SymbolFit hh U σ J r 0 a R 0 (floorSymbol n hbar b)
      (diagEntry (fun m => b * level m)) (floorSymbol n hbar b) := by
  refine ⟨RealEven.of_weight hh U hσ (weyl_floorSymbol hh U _),?_,?_,?_,?_,?_⟩
  · simp
  · rw [sub_self]; exact DiskBound.zero _ _
  all_goals simp [weylEntry_floorSymbol]

variable [CompactSpace X] {P : X → PhasePoly n} {K : X → Entries n}

/-- Signed approximation to the full reference matrix. All partial jets
use the prescribed symbol, including a possible nonzero constant term. -/
theorem fit_signed (hn : 0 < n) (hσ : ∀ k, σ k ^ 2 = 1) (J : ℕ)
    (hb : Continuous b₀) (hP : SymbolFamily P) (hpar : ∀ x, RealEven σ (P x))
    (hK : ∀ x, BandMatrix σ r (K x)) (hc : ∀ i j, Continuous fun x => K x i j)
    (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ w : ℕ, r ≤ w ∧ ∀ ε : ℝ, 0 < ε → ∃ M, SymbolFamily M ∧
      ∀ x, SymbolFit hh U σ J r w a R ε (P x) (reference (b₀ x) (K x)) (M x) := by
  have hf (x : X) : RealEven σ (floorSymbol n hbar (b₀ x)) :=
    RealEven.of_weight hh U hσ (weyl_floorSymbol hh U _)
  obtain ⟨w,hw⟩ := fit_zero hh U hn hσ J r (hP.sub (floor_family n hbar hb))
    (fun x => (hpar x).sub (hf x)) ha hR
  refine ⟨max (max w 0) (2*r),by omega,fun ε he => ?_⟩
  obtain ⟨V,hV,hv⟩ := hw _ (half_pos he)
  obtain ⟨Q,hQ,hq⟩ := fit_band hh U hn hσ J hK hc ha hR (half_pos he)
  refine ⟨_,(hV.add (floor_family n hbar hb)).add hQ,fun x => ?_⟩
  have h := ((hv x).add (fit_floor hh U hσ (b₀ x))).add (hq x)
  rwa [add_zero,add_halves,sub_add_cancel,add_zero,zero_add] at h

/-- The polynomial bound can depend on the chosen signed approximant.
One bound works throughout the parameter space. -/
theorem signed_error_polynomial (hb : Continuous b₀) (hK : ∀ x, BandMatrix σ r (K x))
    (hc : ∀ i j, Continuous fun x => K x i j) {M : X → PhasePoly n} (hM : SymbolFamily M) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ x i j,
      ‖weylEntry hh U (M x) i j - reference (b₀ x) (K x) i j‖ ≤ C * shiftLevel j ^ k := by
  obtain ⟨k,A,hA,h₁⟩ := (hM.sub (floor_family n hbar hb)).entries hh U
  obtain ⟨B,hB,h₂⟩ := band_uniform hK hc
  refine ⟨k,A+B,by positivity,fun x i j => ?_⟩
  have h := h₁ x i j
  rw [weylEntry,map_sub,coreEntry_sub,weyl_floorSymbol hh U,coreEntry_weight] at h
  rw [reference,Pi.add_apply,Pi.add_apply,← sub_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h
    ((h₂ x i j).trans (le_mul_of_one_le_right hB.le (one_le_pow₀ (shiftLevel_one j)))))

end QG.Oscillator
