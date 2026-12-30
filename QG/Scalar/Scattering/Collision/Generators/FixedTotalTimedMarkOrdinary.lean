import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedMarkLogJet
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetCompression

/-! The ordinary contribution has a bounded same-weight price on the low-mass chart. -/

noncomputable section
open Set NormedSpace
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private hasDerivAt_markedCut_of_pairings from QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedMarkLogJet
open private iteratedDeriv_eq_prescribed from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀
local instance timedMarkContinuousSMul : ContinuousSMul ℝ (RestSum →L[ℂ] RestSum) :=
  ⟨show Continuous (fun p : ℝ × (RestSum →L[ℂ] RestSum) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private theorem ordinaryDegreeBudget_lowChart_le {U b : ℝ} (hU : 0 ≤ U) (hU₁ : U ≤ 1)
    (hb₂ : b ≤ 2) (I : Set ℕ) (d : ℕ) :
    ordinaryDegreeBudget U b I d ≤ ordinaryDegreeBudget 1 2 Set.univ d := by
  unfold ordinaryDegreeBudget
  split_ifs with hd he
  · have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd.1
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU hU₁ (by linarith)) (Real.exp_nonneg _)
    · exact Real.exp_monotone (mul_le_mul_of_nonneg_right hb₂ (Nat.cast_nonneg _))
    · positivity
    · positivity
  · exact False.elim (he ⟨hd.1,mem_univ _⟩)
  · positivity
  · exact le_rfl

private theorem timedOrdinary_uniform_price (G : ℝ) (hG : 1 ≤ G) (k : ℕ)
    {U b : ℝ} (hU : 0 ≤ U) (hU₁ : U ≤ 1) (hb₂ : b ≤ 2) (I : Set ℕ) :
    (∑' d, (if k ≤ d then 1 else G) * ordinaryDegreeBudget U b I d) ≤
      G * (∑' d, ordinaryDegreeBudget 1 2 Set.univ d) := by
  let g (d : ℕ) : ℝ := if k ≤ d then 1 else G
  have hg (d : ℕ) : 0 ≤ g d := by unfold g; split <;> linarith
  have hgG (d : ℕ) : g d ≤ G := by unfold g; split <;> linarith
  have hS := (summable_ordinaryDegreeBudget (U := 1) zero_le_one 2 Set.univ).mul_left G
  have hle (d : ℕ) : g d * ordinaryDegreeBudget U b I d ≤ G * ordinaryDegreeBudget 1 2 Set.univ d :=
    mul_le_mul (hgG d) (ordinaryDegreeBudget_lowChart_le hU hU₁ hb₂ I d)
      (ordinaryDegreeBudget_nonneg hU b I d) (by linarith)
  rw [← tsum_mul_left]
  exact (hS.of_nonneg_of_le (fun d => mul_nonneg (hg d) (ordinaryDegreeBudget_nonneg hU b I d))
    hle).tsum_le_tsum hle hS

private theorem fixedTotalWeightDecode_zero_apply (u : RestSum) :
    fixedTotalWeightDecode 0 le_rfl u = u := by
  ext n
  simp only [fixedTotalWeightDecode_apply,neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_smul]

/-- The ordinary finite cutoff jets use one arity reserve and one mass
cap before all orders. Their weighted operator bounds need no inverse gap. -/
theorem exists_fixedTotal_timedOrdinaryFiniteLogJets_fixedCap (A : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
        ∀ (c : Constants) (I : Set ℕ),
          let δ := (1/c.vertex)/2
          ∃ (T : ℕ → ℕ → ℝ → Op₀) (C : ℕ → ℝ),
            (∀ k, 0 ≤ C k) ∧
            ∀ N k x, Real.exp (logMassOfLogCollision c x) ≤ δ →
              (∀ u v : RestSum, ⟪v,T N k x u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A' c I N k u v x) ∧
              HasDerivAt (T N k) (T N (k+1) x) x ∧
              iteratedDeriv k (T N 0) x = T N k x ∧
              (∀ j : ℕ, ContDiffAt ℝ j (T N 0) x) ∧
              ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 →
                FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (T N k x) (C k) := by
  obtain ⟨R,hRa,hRp,hRc,hGen⟩ := exists_fixedTotalRestOrdinary_weightedJet_operators A
    (fun d => min (cap d) (Real.exp (-2))) (fun d => lt_min (hcap d) (Real.exp_pos _))
  refine ⟨R,hRa,hRp,fun d => (hRc d).trans (min_le_left _ _),?_⟩
  intro A' hχ hA' c I
  have hR (d : ℕ) : A'.R d ≤ Real.exp (-2) := (hA' d).trans ((hRc d).trans (min_le_right _ _))
  choose G hG hGen using hGen
  let C (k : ℕ) := G k * (∑' d, ordinaryDegreeBudget 1 2 Set.univ d)
  have hC (k : ℕ) : 0 ≤ C k := mul_nonneg (zero_le_one.trans (hG k))
    (tsum_nonneg (ordinaryDegreeBudget_nonneg zero_le_one 2 Set.univ))
  let d := 1/c.vertex
  have hd : 0 < d := one_div_pos.mpr (vertex_pos c)
  let S : Set ℝ := {x | Real.exp (logMassOfLogCollision c x) < d}
  have hMass : Continuous fun x => Real.exp (logMassOfLogCollision c x) := by
    unfold logMassOfLogCollision
    fun_prop
  have hS : IsOpen S := isOpen_lt hMass continuous_const
  choose U hU hUB using fun N k x => hGen k A' hχ hA' c I x N
  have hBound (N k : ℕ) (x : ℝ) (hx : x ∈ S) (b : ℝ) (hb : 0 ≤ b) (hb₂ : b ≤ 2) :
      ∃ V : Op₀, (fixedTotalWeightDecode b hb).comp V =
        (U N k x).comp (fixedTotalWeightDecode b hb) ∧ ‖V‖ ≤ C k := by
    apply exists_fixedTotalWeightEncode_clm_of_cut_bound b hb _ (hC k)
    intro M
    refine (hUB N k x b hb M).trans (timedOrdinary_uniform_price (G k) (hG k) k
      (mul_nonneg (vertex_pos c).le (Real.exp_nonneg _)) ?_ hb₂ I)
    change c.vertex * Real.exp (logMassOfLogCollision c x) ≤ 1
    exact (le_div_iff₀' (vertex_pos c)).mp (show Real.exp (logMassOfLogCollision c x) ≤ 1/c.vertex from hx.le)
  have hRaw (N k : ℕ) (x : ℝ) (hx : x ∈ S) : ‖U N k x‖ ≤ C k := by
    obtain ⟨V,hV,hVN⟩ := hBound N k x hx 0 le_rfl (by norm_num)
    have hEq : V = U N k x := by
      apply ContinuousLinearMap.ext
      intro u
      have he : fixedTotalWeightDecode 0 le_rfl (V u) =
          U N k x (fixedTotalWeightDecode 0 le_rfl u) := DFunLike.congr_fun hV u
      simpa only [fixedTotalWeightDecode_zero_apply] using he
    exact hEq ▸ hVN
  have hD (N k : ℕ) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (fun y => (U N k y : Op₀)) (U N (k+1) x) x := by
    let J := fixedTotalRestOrdinaryFiniteLogJet A' c I N
    have hJ (l : ℕ) (u v : RestSum) (y : ℝ) : HasDerivAt (J l u v) (J (l+1) u v y) y :=
      hasDerivAt_fixedTotalRestOrdinaryFiniteLogJet A' c I N l u v y hR
    exact hasDerivAt_markedCut_of_pairings S hS (U N k) (U N (k+1)) (U N (k+2))
      (J k) (J (k+1)) (J (k+2)) (fun y _ => hU N k y) (fun y _ => hU N (k+1) y)
      (fun y _ => hU N (k+2) y) (hJ k) (hJ (k+1)) hx (hC (k+2)) (hRaw N (k+2))
  refine ⟨U,C,hC,?_⟩
  intro N k x hx
  have hxS : x ∈ S := hx.trans_lt (by linarith)
  refine ⟨hU N k x,hD N k x hxS,
    iteratedDeriv_eq_prescribed hS (U N) k (fun i _ => hD N i) k le_rfl x hxS,?_,?_⟩
  · intro j
    have h := contDiffOn_of_prescribed_logJets hS (U N) j
      (fun k _ y hy => (hD N k y hy).continuousAt.continuousWithinAt) (fun k _ => hD N k)
    exact (h x hxS).contDiffAt (hS.mem_nhds hxS)
  · intro a b hb hba ha
    obtain ⟨V,hV,hVN⟩ := hBound N k x hxS b hb (hba.le.trans ha)
    let D := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future)
      (a-b) (sub_nonneg.mpr hba.le)
    refine ⟨V.comp D, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro u
      change fixedTotalWeightDecode b hb (V (D u)) =
        U N k x (fixedTotalWeightDecode a (hb.trans hba.le) u)
      have he : fixedTotalWeightDecode b hb (V (D u)) =
          U N k x (fixedTotalWeightDecode b hb (D u)) := DFunLike.congr_fun hV (D u)
      rw [he]
      dsimp only [D]
      simp only [fixedTotalWeightDecode_add,show b+(a-b) = a by ring]
    · apply ContinuousLinearMap.opNorm_le_bound _ (hC k)
      intro u
      change ‖V (D u)‖ ≤ C k * ‖u‖
      exact (V.le_of_opNorm_le hVN (D u)).trans (mul_le_mul_of_nonneg_left
        (norm_fixedTotalWeightDecode_apply_le _ _ _) (hC k))

theorem exists_fixedTotal_timedOrdinaryFiniteLogJets (A : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → (∀ d, A'.R d ≤ R d) →
        ∀ (c : Constants) (I : Set ℕ),
          ∃ δ > (0 : ℝ), ∃ (T : ℕ → ℕ → ℝ → Op₀) (C : ℕ → ℝ),
            (∀ k, 0 ≤ C k) ∧
            ∀ N k x, Real.exp (logMassOfLogCollision c x) ≤ δ →
              (∀ u v : RestSum, ⟪v,T N k x u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A' c I N k u v x) ∧
              HasDerivAt (T N k) (T N (k+1) x) x ∧
              iteratedDeriv k (T N 0) x = T N k x ∧
              (∀ j : ℕ, ContDiffAt ℝ j (T N 0) x) ∧
              ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 →
                FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb (T N k x) (C k) := by
  obtain ⟨R,hRA,hRp,hRc,hJets⟩ := exists_fixedTotal_timedOrdinaryFiniteLogJets_fixedCap A cap hcap
  exact ⟨R,hRA,hRp,hRc,fun A' hχ hR c I =>
    ⟨_,half_pos (one_div_pos.mpr (vertex_pos c)),hJets A' hχ hR c I⟩⟩

end QG.Scalar.Scattering
