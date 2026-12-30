import QG.Scalar.Scattering.AnnularFrames.CellContinuationBoost
import QG.Scalar.Scattering.AnnularFrames.CellContinuationProjection
import QG.Scalar.Scattering.AnnularFrames.CellAnnularDerivative

/-! One velocity profile for all compressed reference words, both signs
and all continuations. The bounds apply to the actual dyadic section. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame
open private prefixList_totallyBounded from QG.Scalar.Scattering.AnnularFrames.CellFittedContinuationLists

variable {c : Constants} {x : Realized c}

/-- An active dyadic term at energy in layer `i` uses one of the two
annuli assigned to this layer. -/
theorem annular_layer_support (W : AnnularProfile) {i : ℕ} {E : ℝ} {u : Space3}
    (hE : E ∈ Ico ((2 : ℝ)^i) (2^(i+1))) (h : W.atEnergy E u ≠ 0) :
    ∃ j ∈ Finset.Icc i (i+1), ‖u‖ < W.upper j := by
  have hTerm : ∃ j, W.χ (E / (2 : ℝ)^j) ≠ 0 ∧ W.wave j u ≠ 0 := by
    by_contra! hZero
    apply h
    unfold AnnularProfile.atEnergy
    refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
    intro j
    by_cases hj : W.χ (E / (2 : ℝ)^j) = 0
    · simp [hj]
    · simp [hZero j hj]
  obtain ⟨j,hj,hw⟩ := hTerm
  obtain ⟨hl,hu⟩ := W.dyadicSupport (subset_tsupport _ hj)
  have hlo : i ≤ j := by
    by_contra! hji
    have hs := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^j)).mp hu
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hji)
    rw [pow_succ] at hpow
    linarith [hE.1]
  have hhi : j ≤ i+1 := by
    by_contra! hij
    have hs := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2^j)).mp hl
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ _ (i+1)] at hpow
    linarith [hE.2]
  exact ⟨j,Finset.mem_Icc.mpr ⟨hlo,hhi⟩,(W.support j u hw).2⟩

/-- The cutoff on each annulus tests the inverse physical boost over
both adjacent layers, before the finite-rank source is chosen. -/
theorem exists_continuationAnnuli (Y : Unitary x.H x.H)
    (first : ℕ) (hfirst : 0 < first) (L : ℕ → Set x.H.E)
    (hL : ∀ i, TotallyBounded (L i)) :
    ∃ ε : ℕ → ℝ, ∃ hε : ∀ j, 0 < ε j,
      let W := profile first hfirst ε hε
      ∀ i (u : Space3), (∃ j ∈ Finset.Icc (i-1) (i+1), ‖u‖ < W.upper j) →
        ∀ v ∈ L i,
          ‖((Y.trans (x.F.boost (rotationlessBoost u))).trans Y.symm).symm v - v‖ <
            Real.exp (-((2 : ℝ)^i)) := by
  let K (j : ℕ) := ⋃ i ∈ Finset.Icc (j-1) (j+1), closure (L i)
  have hK (j : ℕ) : IsCompact (K j) :=
    (Finset.Icc (j-1) (j+1)).finite_toSet.isCompact_biUnion fun i _ =>
      (hL i).closure.isCompact_of_isClosed isClosed_closure
  choose ε hε hTest using fun j => continuationReferenceInverseBoost_uniform Y (hK j)
    (Real.exp_pos (-((2 : ℝ)^(j+1))))
  refine ⟨ε,hε,?_⟩
  intro W i u hu v hv
  obtain ⟨j,hj,hju⟩ := hu
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  have hij : i ≤ j+1 := by omega
  have hvK : v ∈ K j :=
    mem_iUnion₂.mpr ⟨i,Finset.mem_Icc.mpr ⟨by omega,hij⟩,subset_closure hv⟩
  apply (hTest j u (hju.trans (profile_radius_lt first hfirst ε hε j)) v hvK).trans_le
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ (by norm_num) hij))

/-- In the original particle representation the same annuli work at
every energy in the layer, on every prefix of every signed word. -/
theorem exists_signedContinuationProfile {ι : Type*} (Y : Unitary x.H x.H)
    (first : ℕ) (hfirst : 0 < first) (N : ℕ → ℕ)
    (T : ℕ → Bool → ι → ℕ → Op x.H) (K : ℕ → Bool → Set x.H.E)
    (hK : ∀ i b, TotallyBounded (K i b))
    (hN : ∀ i k, k < N i → ∀ b a, ‖T i b a k‖ ≤ 1)
    (hT : ∀ i k, k < N i → ∀ v,
      TotallyBounded (range (fun p : Bool × ι => T i p.1 p.2 k v))) :
    ∃ ε : ℕ → ℝ, ∃ hε : ∀ i, 0 < ε i,
      let W := profile first hfirst ε hε
      ∀ i (E : ℝ), E ∈ Ico ((2 : ℝ)^i) (2^(i+1)) →
        ∀ u, W.atEnergy E u ≠ 0 → ∀ v ∈ signedContinuationList i (N i) (T i) (K i),
          ‖((Y.trans (x.F.boost (rotationlessBoost u))).trans Y.symm).symm v - v‖ <
            Real.exp (-((2 : ℝ)^i)) := by
  obtain ⟨ε,hε,h⟩ := exists_continuationAnnuli Y first hfirst
    (fun i => signedContinuationList i (N i) (T i) (K i))
    (fun i => prefixList_totallyBounded i (T i) (K i) (hK i) (N i) (hN i) (hT i))
  refine ⟨ε,hε,?_⟩
  intro W i E hE u hu
  obtain ⟨j,hj,hju⟩ := annular_layer_support W hE hu
  exact h i u ⟨j, Finset.mem_Icc.mpr
    ⟨(Nat.sub_le i 1).trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩,hju⟩

end QG.Scalar.Scattering.AnnularFrame
