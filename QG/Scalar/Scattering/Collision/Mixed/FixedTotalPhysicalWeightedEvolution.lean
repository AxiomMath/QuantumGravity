import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSmallMassCountAction
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedPerturbedEvolution

/-! The physical finite occupation exponentials and their realized full
trial group on decreasing positive occupation weights. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private cut cut_apply from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private trialQuarticMarked_compressionIntegrable from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialCore
open private fixedTotalLiftElement_congr_active from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescription
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary
open private tendsto_rpow_log_pow from QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

variable {P : Four} {hP : P ∈ futureCone}
local notation "Fibre" => FixedTotalOccupationSum P hP
local notation "Core" => fixedTotalFiniteOccupations P hP

private theorem cut_as_fixedTotalOccupationCut (N : ℕ) (u : Fibre) :
    (cut N u : Fibre) = fixedTotalOccupationCut N u := by
  ext n
  rw [cut_apply, fixedTotalOccupationCut_apply]

private theorem fixedTotalOccupationCoreElement_cut (M : BlockLaw) (N : ℕ)
    (u v : Fibre) :
    fixedTotalOccupationCoreElement M (cut N u) (cut N v) =
      fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) := by
  have hzero (w : Fibre) (m : ℕ) (hm : N < m) : ((cut N w : Fibre) m) = 0 := by
    rw [cut_apply, ite_eq_right (Nat.not_le_of_lt hm)]
  have hwave (w : Fibre) (m : ℕ) (hm : m ≤ N) :
      fixedTotalOccupationSumWave (cut N w : Fibre) m = fixedTotalOccupationSumWave w m := by
    simp only [fixedTotalOccupationSumWave, cut_apply, ite_eq_left hm]
  rw [fixedTotalOccupationCoreElement_eq M _ _ (hzero u) (hzero v)]
  unfold fixedTotalLiftElement
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun b hb => ?_
  have hn' := Finset.mem_range.mp hn
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  rw [fixedTotalLifted_congr_ae M a b n P
    ((hwave u (a+n) (by omega)).eventuallyEq)
    ((hwave v (b+n) (by omega)).eventuallyEq)]

private theorem ordinary_budget_small {U a β : ℝ} (hU : U ∈ Icc 0 1) (hβ : β ≤ a) :
    (∑' d, ordinaryDegreeBudget U β univ d) ≤ U^2 * ∑' d, ordinaryDegreeBudget 1 a univ d := by
  rw [← tsum_mul_left]
  refine (summable_ordinaryDegreeBudget hU.1 β univ).tsum_le_tsum ?_
    ((summable_ordinaryDegreeBudget zero_le_one a univ).mul_left _)
  intro d
  by_cases hd : 5 ≤ d
  · have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow := Real.rpow_le_rpow_of_exponent_ge' hU.1 hU.2 (by norm_num : (0 : ℝ) ≤ 2)
      (show (2 : ℝ) ≤ (d : ℝ)-2-1/4 by linarith)
    have hexp := Real.exp_monotone (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) d))
    simp only [ordinaryDegreeBudget, hd, mem_univ, and_self, ite_true, Real.one_rpow, mul_one]
    calc
      _ ≤ Real.exp (-(d : ℝ)^3) * U ^ (2 : ℝ) * Real.exp (a*d) := by
        have hU₀ := hU.1
        gcongr
      _ = _ := by rw [Real.rpow_two]; ring
  · simp [ordinaryDegreeBudget, hd]

private theorem tendsto_smallMassCountPrice :
    Tendsto (fun E : ℝ => E^2 * (1+|Real.log E|)^6) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun E : ℝ => E ^ (7/4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (7/4 : ℝ) (.inr (by norm_num))).continuousWithinAt
      (s := Ioi 0)
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (7/4 : ℝ) ≠ 0)] using h
  have h := hpow.mul (tendsto_rpow_log_pow 6)
  rw [mul_zero] at h
  refine h.congr' ?_
  have hE : ∀ᶠ E : ℝ in 𝓝[>] 0, E ∈ Ioo (0 : ℝ) 1 :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1, (show (1 : ℝ) ∈ Ioi 0 by norm_num), Subset.rfl⟩
  filter_upwards [hE] with E hE
  have hlog : Real.log E ≤ 0 := Real.log_nonpos hE.1.le hE.2.le
  rw [Real.log_div one_ne_zero hE.1.ne', Real.log_one, zero_sub, abs_of_nonpos hlog,
    ← mul_assoc, ← Real.rpow_add hE.1, show (7/4 : ℝ)+(1/4) = 2 by norm_num, Real.rpow_two]

/-- On the physical screened occupation sum, the literal full Wick
cutoff exponentials converge strongly between strictly decreasing
positive number weights, uniformly bounded at times of modulus at most
one. The mass threshold may depend on the two weights, the collision
data, and the common bound on the measurable trial profiles. -/
theorem exists_trialPrescribed_fixedTotal_weighted_evolution
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ (c : Constants) {B b a : ℝ}, 0 ≤ B → ∀ hb : 0 ≤ b, ∀ hba : b < a,
          ∃ ε > (0 : ℝ), ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
            ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ ε →
              let H := fixedTotalOccupationSumHilbert P hP
              let D := fixedTotalFiniteOccupations P hP
              let M := trialPrescribedBlock A c β
              ∃ (S : Spectrum H) (G : BoundedInteraction.Group H) (T : ℕ → Op H),
                Stone S G.U ∧ IsGraphCore S.operator D ∧
                (∃ hD : D ≤ S.operator.domain, ∀ u v : D,
                  ⟪v.val, S.operator ⟨u.val, hD u.property⟩⟫_ℂ = fixedTotalOccupationCoreElement M u v) ∧
                (∀ N (u v : H.E), ⟪v, T N u⟫_ℂ = fixedTotalLiftElement M P N
                  (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) ∧
                ∀ s : ℝ, |s| ≤ 1 → ∀ u : H.E,
                  let x := fixedTotalWeightDecode a (hb.trans hba.le) u
                  ∃ (v : ℕ → H.E) (w : H.E),
                    (∀ N, fixedTotalWeightDecode b hb (v N) = exp (s • (Complex.I • T N)) x ∧
                      ‖v N‖ ≤ 2*‖u‖) ∧
                    fixedTotalWeightDecode b hb w = G.U s x ∧ ‖w‖ ≤ 2*‖u‖ ∧
                    Tendsto v atTop (𝓝 w) := by
  obtain ⟨R,hR,hRp,hRc,hOrd⟩ := exists_fixedTotal_weighted_ordinary_operator cap hcap
  refine ⟨R,hR,hRp,hRc,?_⟩
  intro A hA hratio hRs c B b a hB hb hba
  obtain ⟨ε₀,hε₀,C,hC,hAction⟩ :=
    exists_trialQuarticMarked_fixedTotal_smallMassCountAction A c hratio hRs B hB
  let Q := ∑' d, ordinaryDegreeBudget 1 a univ d
  have hQ : 0 ≤ Q := tsum_nonneg (ordinaryDegreeBudget_nonneg zero_le_one a univ)
  let L (E : ℝ) := (c.vertex*E)^2 * Q
  let K (E : ℝ) := C * (E^2 * (1+|Real.log E|)^6)
  have hL0 : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun E : ℝ => E) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [L,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),Function.comp_def] using
      (((h.const_mul c.vertex).pow 2).mul_const Q)
  have hK0 : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    simpa only [K,mul_zero] using tendsto_smallMassCountPrice.const_mul C
  have hsmall : ∀ᶠ E : ℝ in 𝓝[>] 0,
      (3*K E*Real.exp a*(2*(a-b)+1) + (a-b)*L E) * Real.exp 1 < (a-b)/4 := by
    have hp := hK0.const_mul 3 |>.mul_const (Real.exp a) |>.mul_const (2*(a-b)+1)
    have h := (hp.add (hL0.const_mul (a-b))).mul_const (Real.exp 1)
    simp only [mul_zero,zero_mul,add_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity : 0 < (a-b)/4))
  obtain ⟨ε₁,hε₁,hBound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  let ε := min ε₀ (min ε₁ (c.vertex)⁻¹)
  refine ⟨ε, lt_min hε₀ (lt_min hε₁ (inv_pos.mpr (vertex_pos c))), ?_⟩
  intro β hβ hβB P hP hPε H D M
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hPε₀ : P.1 ≤ ε₀ := hPε.trans (min_le_left _ _)
  have hPε₁ : P.1 ≤ ε₁ := hPε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU : c.vertex * P.1 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity [vertex_pos c], ?_⟩
    have h := hPε.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left h (vertex_pos c).le).trans_eq (mul_inv_cancel₀ (vertex_pos c).ne')
  obtain ⟨hIO,O,hO,hOentry,hOweight⟩ := hOrd A hA c hE.le hP le_rfl univ
  obtain ⟨F,S,G,hFC,hcore,hFcut,hFentry,hG,hS,hSCore,hSD,hSEntry⟩ :=
    hAction β hβ hβB hP hPε₀
  let G₀ : BoundedInteraction.Group H := ⟨F.unitaryGroup,F.unitaryGroup_add,F.unitaryGroup_continuous⟩
  have hG₀ : G = G₀ := by
    cases G
    cases hG
    rfl
  let T (N : ℕ) := F.compression N +
    (fixedTotalOccupationCut N).comp (O.comp (fixedTotalOccupationCut N))
  obtain ⟨U,hUstone,hUgraph⟩ := G.exists_perturbedSpectrum hS hO
  have hUoperator : U.operator = addBoundedCollision S.operator O := by
    apply LinearPMap.eq_of_eq_graph
    ext ⟨u,v⟩
    rw [← graphMem, ← graphMem, hUgraph, addBoundedCollision_graph]
  have hUD : D ≤ U.operator.domain := by rw [hUoperator]; exact hSD
  have hIQ := trialQuarticMarked_compressionIntegrable A c β hβ hβB hratio hRs hP
  have hM (i j : ℕ) : M (2+i) (2+j) =
      (trialQuarticMarkedBlock A c β + higherOrdinaryBlock A c univ) (2+i) (2+j) :=
    trialPrescribedBlock_eq_trialQuarticMarked_add_higherOrdinary A c β _ _ (by omega) (by omega)
  have hsum (u v : D) : fixedTotalOccupationCoreElement M u v =
      fixedTotalOccupationCoreElement (trialQuarticMarkedBlock A c β) u v +
      fixedTotalOccupationCoreElement (higherOrdinaryBlock A c univ) u v := by
    calc
      _ = fixedTotalOccupationCoreElement
          (trialQuarticMarkedBlock A c β + higherOrdinaryBlock A c univ) u v :=
        fixedTotalLiftElement_congr_active M _ hM P _ _ _
      _ = _ := fixedTotalOccupationCoreElement_add_blocks _ _ hIQ hIO u v
  refine ⟨U,G.perturb O hO,T,hUstone,hUoperator.symm ▸ addBoundedCollision_graphCore O hSCore,
    ⟨hUD,?_⟩,?_,?_⟩
  · intro u v
    have hgraph : Graph U.operator u (S.operator ⟨u, hSD u.property⟩ + O u) :=
      (hUgraph _ _).mpr (by rw [add_sub_cancel_right]; exact ⟨hSD u.property,rfl⟩)
    rw [graphValue hgraph (hUD u.property), inner_add_right,hSEntry,hOentry,hsum]
  · intro N u v
    have hinner :
        ⟪v, fixedTotalOccupationCut N (O (fixedTotalOccupationCut N u))⟫_ℂ =
          ⟪(cut N v : H.E), O (cut N u : H.E)⟫_ℂ := by
      calc
        _ = ⟪fixedTotalOccupationCut N v, O (fixedTotalOccupationCut N u)⟫_ℂ :=
          inner_fixedTotalWeightCut_swap 0 le_rfl N v _
        _ = _ := by rw [cut_as_fixedTotalOccupationCut N u, cut_as_fixedTotalOccupationCut N v]
    change ⟪v,F.compression N u + fixedTotalOccupationCut N
      (O (fixedTotalOccupationCut N u))⟫_ℂ = _
    rw [inner_add_right,hFentry,hinner,hOentry]
    exact (hsum (cut N u) (cut N v)).symm.trans (fixedTotalOccupationCoreElement_cut M N u v)
  · intro s hs u
    have hFC' : F.C = K P.1 := hFC.trans (by dsimp only [K]; ring)
    have hLs : 0 ≤ L P.1 := mul_nonneg (sq_nonneg _) hQ
    have hstep : |s| * (3*F.C*Real.exp a*(2*(a-b)+1) + (a-b)*L P.1) * Real.exp 1 ≤ (a-b)/4 := by
      calc
        _ ≤ (3*K P.1*Real.exp a*(2*(a-b)+1) + (a-b)*L P.1) * Real.exp 1 := by
          rw [hFC']
          nth_rw 2 [← one_mul (3*K P.1*Real.exp a*(2*(a-b)+1) + (a-b)*L P.1)]
          gcongr
        _ ≤ _ := (hBound ⟨hE,hPε₁⟩).le
    have hO' (e : ℝ) (he : 0 ≤ e) (hea : e ≤ a) (N : ℕ) :
        ‖(fixedTotalWeightCut e he N).comp (O.comp (fixedTotalWeightDecode e he))‖ ≤ L P.1 :=
      (hOweight e he N).trans (ordinary_budget_small hU hea)
    simpa only [hG₀] using exists_fixedTotal_weighted_perturbed_evolution hb hba F hcore hFcut
      O hO hLs hO' s hstep u

end QG.Scalar.Scattering
