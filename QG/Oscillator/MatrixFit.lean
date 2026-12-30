import QG.Oscillator.BandGround
import QG.Oscillator.TotalGraphs

/-! Uniform graph-controlled matrix replacement on a compact parameter
space. The Hilbert space, basis, reference spectrum and comparison
constants are fixed before the accuracy. -/
noncomputable section
open scoped ComplexConjugate
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n r J h : ℕ} {hbar Δ a R ε : ℝ} {σ : Fin n → ℂ}
  {X : Type*} [TopologicalSpace X]

/-- A compact family is specified by its actual finite-section data.
Only the coefficients on the band matter for the unit vector. -/
structure BandFamily (σ : Fin n → ℂ) (r : ℕ) (b₀ κ : X → ℝ) (K : X → Entries n)
    (f : X → Occupation n → ℂ) (Δ : ℝ) : Prop where
  slope : Continuous b₀
  positive : ∀ x, 0 < b₀ x
  energy : Continuous κ
  coefficients : ∀ i j, Continuous fun x => K x i j
  matrix : ∀ x, BandMatrix σ r (K x)
  nonnegative : ∀ x u, 0 ≤ (finiteMatrixForm (lowBand n r) (K x) u u).re
  gap : 0 < Δ
  eigen : ∀ x, BandGround r (reference (b₀ x) (K x)) (f x) (κ x) Δ
  separation : ∀ x, κ x < b₀ x * ((r : ℝ)+1)

/-- All constants in the two graph estimates are uniform in the accuracy. -/
structure GraphConstants (r : ℕ) where
  width : ℕ
  coercivity : ℝ
  bound : ℝ
  logStep : ℝ
  growthBound : ℝ
  gap : ℝ
  covers : r ≤ width
  coercive : 0 < coercivity
  bounded : 0 < bound
  steps : 0 < logStep
  growth : 0 < growthBound
  separated : 0 < gap

structure MatrixFit (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (σ : Fin n → ℂ)
    (J r h : ℕ) (a R ε : ℝ) (C : GraphConstants r) (d : Occupation n → ℝ)
    (b₀ κ : ℝ) (K : Entries n) (f : Occupation n → ℂ)
    (P M : PhasePoly n) (F A : Spectrum H) : Prop where
  weight : WeightControl r a C.logStep C.growthBound d
  baseSteps : LogSteps (shiftLevel (n := n)) C.logStep
  band : BandBounds σ r C.coercivity C.bound b₀ K
  bottom : |κ| ≤ C.bound
  symbol : SymbolFit hh U σ J r C.width a R ε P (reference b₀ K) M
  sections : SectionControl r C.width h C.coercivity C.bound C.logStep
    (weylEntry hh U M) (reference b₀ K) d
  law : MatrixLaw (occupationBasis hh U) (weylEntry hh U M) A
  ground : TrueGround A (bandVector (occupationBasis hh U) r f) κ C.gap
  referenceSections : SectionControl r C.width h C.coercivity C.bound C.logStep
    (reference b₀ K) (reference b₀ K) shiftLevel
  referenceLaw : MatrixLaw (occupationBasis hh U) (reference b₀ K) F
  referenceGround : TrueGround F (bandVector (occupationBasis hh U) r f) κ C.gap

variable [CompactSpace X] {b₀ κ : X → ℝ} {K : X → Entries n}
    {f : X → Occupation n → ℂ} {P : X → PhasePoly n}

theorem compact_positive_lower {b : X → ℝ} (hc : Continuous b) (hb : ∀ x, 0 < b x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ b x := by
  by_cases h : (Set.univ : Set X).Nonempty
  · obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn h hc.continuousOn
    exact ⟨b x,hb x,fun y => hx (Set.mem_univ y)⟩
  exact ⟨1,zero_lt_one,fun x => (h ⟨x,Set.mem_univ x⟩).elim⟩

theorem BandFamily.uniform (hb : BandFamily σ r b₀ κ K f Δ) :
    ∃ c B δ : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 < B ∧ 0 < δ ∧ δ ≤ Δ ∧
      ∀ x, BandBounds σ r c B (b₀ x) (K x) ∧ |κ x| ≤ B ∧ κ x + δ ≤ b₀ x * ((r:ℝ)+1) := by
  obtain ⟨c,hc,hc'⟩ := compact_positive_lower hb.slope hb.positive
  obtain ⟨γ,hγ,hγ'⟩ := compact_positive_lower
    ((hb.slope.mul continuous_const).sub hb.energy)
    (fun x => sub_pos.mpr (hb.separation x))
  obtain ⟨A,hA,hA'⟩ := band_uniform hb.matrix hb.coefficients
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hb.slope.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hb.energy.continuousOn
  have h₁ : A ≤ max A (max B D) := le_max_left _ _
  have h₂ : B ≤ max A (max B D) := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : D ≤ max A (max B D) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min c (1/2),max A (max B D),min γ Δ,by positivity,min_le_right _ _,
    hA.trans_le h₁,lt_min hγ hb.gap,min_le_right _ _,fun x =>
      ⟨⟨hb.matrix x,hb.nonnegative x,(min_le_left _ _).trans (hc' x),?_,
        fun i j => (hA' x i j).trans h₁⟩,?_,?_⟩⟩
  · exact (le_abs_self _).trans ((hB x (Set.mem_univ x)).trans h₂)
  · exact (hD x (Set.mem_univ x)).trans h₃
  exact add_le_of_le_sub_left ((min_le_left _ _).trans (hγ' x))

/-- The accuracy controls both the polydisk error and the exponentially
weighted matrix errors. The graph order h is arbitrary and positive. -/
theorem graph_fit (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (hn : 0 < n)
    (hσ : ∀ k, σ k ^ 2 = 1) (J : ℕ) (hh' : 1 ≤ h)
    (hb : BandFamily σ r b₀ κ K f Δ) (hP : SymbolFamily P) (hpar : ∀ x, RealEven σ (P x))
    (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ (C : GraphConstants r) (F : X → Spectrum H), ∀ ε : ℝ, 0 < ε →
      ∃ (d : Occupation n → ℝ) (M : X → PhasePoly n) (A : X → Spectrum H),
        SymbolFamily M ∧ ∀ x, MatrixFit hh U σ J r h a R ε C d
          (b₀ x) (κ x) (K x) (f x) (P x) (M x) (F x) (A x) := by
  obtain ⟨c,B,δ,hc,hc',hB,hδ,hle,hbnd⟩ := hb.uniform
  obtain ⟨w,L,G,hw,hL,hG,hbase,hfit⟩ :=
    fit_guarded hh U hn hσ J hb.slope hP hpar hb.matrix hb.coefficients ha hR
  obtain ⟨t,ht,hsec⟩ := section_criterion n r w h hw hL.le hc hc'
  let C : GraphConstants r := ⟨w,c,B,L,G,δ,hw,hc,hB,hL,hG,hδ⟩
  obtain ⟨_,hd₀,_⟩ := hfit t 1 ht zero_lt_one
  have hs₀ (x : X) := hsec (hbnd x).1 (hd₀.base hbase)
    (FittedEntries.reference_fit (hb.matrix x))
  choose F hF using fun x => (hs₀ x).realize (hbnd x).1 (hd₀.base hbase) hh'
    (occupationBasis hh U)
  refine ⟨C,F,fun ε he => ?_⟩
  obtain ⟨d,hd,M,hM,hoth⟩ := hfit t ε ht he
  have hs (x : X) : SectionControl r w h c B L (weylEntry hh U (M x))
      (reference (b₀ x) (K x)) d := by
    obtain ⟨hf,hr⟩ := hoth x
    exact hsec (hbnd x).1 hd ⟨hf.even.hermitian hh U,hf.shift,hf.exact_on,hr⟩
  choose A hA using fun x => (hs x).realize (hbnd x).1 hd hh' (occupationBasis hh U)
  refine ⟨d,M,A,hM,fun x => ?_⟩
  obtain ⟨hb',hk,htop⟩ := hbnd x
  exact ⟨hd,hbase,hb',hk,(hoth x).1,hs x,hA x,
    (hs x).trueGround (hA x) hb' (hb.eigen x) hδ hle htop,hs₀ x,hF x,
    (hs₀ x).trueGround (hF x) hb' (hb.eigen x) hδ hle htop⟩

end QG.Oscillator
