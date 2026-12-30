import QG.Oscillator.VacuumUnit
import QG.Oscillator.Family
import QG.Oscillator.PartialJets

/-! Real symmetric bands, momentum reversal and scalar parity. All
matrices and symbols use the original unit-frequency list coordinates. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel MvPolynomial
open scoped ComplexConjugate

variable {n r : ℕ} {hbar : ℝ} {H : Hilbert} {σ : Fin n → ℂ}

def scalarSigns (g s : ℕ) (i : Fin (g+s)) : ℂ := if i.val < g then 1 else -1

theorem scalarSigns_sq (g s : ℕ) (i : Fin (g+s)) : scalarSigns g s i ^ 2 = 1 := by
  unfold scalarSigns
  split <;> norm_num

structure RealEven (σ : Fin n → ℂ) (P : PhasePoly n) : Prop where
  real : conjSymbol P = P
  momentum : reverseSymbol P = P
  scalar : flipSymbol σ P = P

structure BandMatrix (σ : Fin n → ℂ) (r : ℕ) (K : Entries n) : Prop where
  real : ∀ i j, star (K i j) = K i j
  symm : ∀ i j, K i j = K j i
  scalar : ∀ i j, occSign σ i * occSign σ j * K i j = K i j
  band : ∀ i j, K i j ≠ 0 → level i ≤ r ∧ level j ≤ r

variable {P Q : PhasePoly n}

theorem RealEven.sub (h : RealEven σ P) (h' : RealEven σ Q) : RealEven σ (P-Q) :=
  ⟨by rw [map_sub,h.real,h'.real],by rw [map_sub,h.momentum,h'.momentum],
   by rw [map_sub,h.scalar,h'.scalar]⟩

theorem RealEven.add (h : RealEven σ P) (h' : RealEven σ Q) : RealEven σ (P+Q) :=
  ⟨by rw [map_add,h.real,h'.real],by rw [map_add,h.momentum,h'.momentum],
   by rw [map_add,h.scalar,h'.scalar]⟩

theorem RealEven.mul (h : RealEven σ P) (h' : RealEven σ Q) : RealEven σ (P*Q) :=
  ⟨by rw [map_mul,h.real,h'.real],by rw [map_mul,h.momentum,h'.momentum],
   by rw [map_mul,h.scalar,h'.scalar]⟩

theorem RealEven.smul (h : RealEven σ P) (a : ℝ) : RealEven σ ((a:ℂ) • P) := by
  refine ⟨?_,by rw [map_smul,h.momentum],by rw [map_smul,h.scalar]⟩
  rw [smul_eq_C_mul,map_mul,h.real]
  simp [conjSymbol]

theorem BandMatrix.hermitian {K : Entries n} (h : BandMatrix σ r K) (i j : Occupation n) :
    conj (K i j) = K j i := (h.real i j).trans (h.symm i j)

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem RealEven.hermitian (h : RealEven σ P) (i j : Occupation n) :
    conj (weylEntry hh U P i j) = weylEntry hh U P j i := by
  simpa only [h.real,starRingEnd_apply,weylEntry] using (coreEntry_weyl_conjSymbol hh U P j i).symm

theorem RealEven.of_weight (hσ : ∀ k, σ k ^ 2 = 1)
    {d : Occupation n → ℝ} (he : weyl hbar P = weight hh U d) : RealEven σ P := by
  refine ⟨conjSymbol_eq_of_entries hh U P ?_,reverseSymbol_eq_of_entries hh U P ?_,
    flipSymbol_eq_of_entries hh U σ hσ P ?_⟩
  all_goals
    intro i j
    simp only [he,coreEntry_weight,diagEntry]
    by_cases h : i = j
    · subst i
      simp [occSign_sq hσ]
    simp [h,Ne.symm h]

/-- Weyl symbol of b₀N, including the zero-point correction. -/
def floorSymbol (n : ℕ) (hbar b₀ : ℝ) : PhasePoly n :=
  (↑(b₀/(2*hbar)) : ℂ) • (radiusSq n - C (↑(hbar * n) : ℂ))

theorem weyl_floorSymbol (b₀ : ℝ) :
    weyl hbar (floorSymbol n hbar b₀) = weight hh U (fun m => b₀ * level m) := by
  rw [floorSymbol,← pow_one (radiusSq n),map_smul,map_sub,radial_weight hh U,weyl_C]
  apply (polyBasis hh U).ext
  intro m
  rw [polyBasis_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,weight_unitPoly,weight_unitPoly,radialEigen_one,← sub_smul,smul_smul]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  ring

def bandSymbol (hbar : ℝ) (r : ℕ) (K : Entries n) (p : Polynomial ℝ) : PhasePoly n :=
  ∑ μ ∈ lowBand n r, ∑ ν ∈ lowBand n r,
    K μ ν • sandwich hbar μ ν (jointSymbol n hbar p)

theorem weylEntry_bandSymbol (K : Entries n) (p : Polynomial ℝ) (i j : Occupation n) :
    weylEntry hh U (bandSymbol hbar r K p) i j =
      ∑ μ ∈ lowBand n r, ∑ ν ∈ lowBand n r,
        K μ ν * weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j := by
  simp only [bandSymbol,weylEntry,map_sum,map_smul,coreEntry_sum,coreEntry_smul]

include hh U in
theorem BandMatrix.even {K : Entries n} (h : BandMatrix σ r K)
    (hσ : ∀ k, σ k ^ 2 = 1) (p : Polynomial ℝ) : RealEven σ (bandSymbol hbar r K p) := by
  let P := bandSymbol hbar r K p
  have ht (i j : Occupation n) : weylEntry hh U P j i = weylEntry hh U P i j := by
    unfold P
    rw [weylEntry_bandSymbol,weylEntry_bandSymbol,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    rw [h.symm ν μ,weylEntry_sandwich_joint_transpose hh U p ν μ j i]
  refine ⟨conjSymbol_eq_of_entries hh U P ?_,reverseSymbol_eq_of_entries hh U P ht,
    flipSymbol_eq_of_entries hh U σ hσ P ?_⟩
  · intro i j
    change star (weylEntry hh U P j i) = weylEntry hh U P i j
    rw [ht]
    simp only [P,weylEntry_bandSymbol,star_sum,star_mul',h.real,weylEntry_sandwich_joint_star]
  · intro i j
    change _ * weylEntry hh U P i j = weylEntry hh U P i j
    simp only [P,weylEntry_bandSymbol,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    rw [mul_left_comm,weylEntry_sandwich_joint_occSign hh U σ hσ,← mul_assoc,
      mul_comm (K μ ν),h.scalar]

theorem BandMatrix.sum_units {K : Entries n} (h : BandMatrix σ r K) (i j : Occupation n) :
    K i j = ∑ μ ∈ lowBand n r, ∑ ν ∈ lowBand n r,
      K μ ν * (if i = μ ∧ j = ν then 1 else 0) := by
  simp only [ite_and,mul_ite,mul_one,mul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq,
    mem_lowBand]
  split
  · split
    · rfl
    · by_contra hn
      exact ‹¬level j ≤ r› (h.band i j hn).2
  · by_contra hn
    exact ‹¬level i ≤ r› (h.band i j hn).1

theorem bandSymbol_dvd (K : Entries n) {p : Polynomial ℝ} {J : ℕ}
    (h : ∀ i : Fin n, modeRadius hbar i ^ (J + 2*r) ∣ jointSymbol n hbar p) (i : Fin n) :
    modeRadius hbar i ^ J ∣ bandSymbol hbar r K p := by
  refine Finset.dvd_sum fun μ hμ => Finset.dvd_sum fun ν hν =>
    dvd_smul_of_dvd _ (pow_dvd_sandwich ?_)
  have := mem_lowBand.mp hμ
  have := mem_lowBand.mp hν
  exact (pow_dvd_pow _ (show J + level μ + level ν ≤ J + 2*r by omega)).trans (h i)

variable {X : Type*} [TopologicalSpace X] {K : X → Entries n}

theorem bandSymbol_family (hbar : ℝ) (r : ℕ)
    (hK : ∀ i j, Continuous fun x => K x i j) (p : Polynomial ℝ) :
    SymbolFamily (fun x => bandSymbol hbar r (K x) p) :=
  SymbolFamily.sum _ _ fun μ _ => SymbolFamily.sum _ _ fun ν _ =>
    SymbolFamily.term _ (hK μ ν)

end QG.Oscillator
