import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestWeightedGroupLink
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSmallMassCountAction

/-! A geometric mass threshold for every timed occupation-weight gap. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private cut from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private trialQuarticMarked_compressionIntegrable from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialCore
open private fixedTotalLiftElement_congr_active from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescription
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary
open private cut_as_fixedTotalOccupationCut fixedTotalOccupationCoreElement_cut
  ordinary_budget_small tendsto_smallMassCountPrice
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalWeightedEvolution

set_option maxHeartbeats 1800000 in
/-- One positive mass threshold works for all gaps between occupation
weights in `[0,2]` when the modulus of elapsed time fits in the gap.
The literal finite Wick exponentials converge strongly between these
weights to the physical signed Stone group. -/
theorem exists_trialPrescribed_fixedTotal_timedWeighted_evolution_uniform
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (base : CollisionData), base.ratio = ratio →
        ∀ (c : Constants) {B : ℝ}, 0 ≤ B →
          ∃ ε > (0 : ℝ), ∀ (widths : CollisionData), (∀ d, widths.R d ≤ R d) →
            widths.Rs ≤ 1/2 →
            let A := withExitRadii base widths
            ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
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
                ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 →
                  ∀ s : ℝ, |s| ≤ a-b → ∀ u : H.E,
                  let x := fixedTotalWeightDecode a (hb.trans hba.le) u
                  ∃ (v : ℕ → H.E) (w : H.E),
                    (∀ N, fixedTotalWeightDecode b hb (v N) = exp (s • (Complex.I • T N)) x ∧
                      ‖v N‖ ≤ 2*‖u‖) ∧
                    fixedTotalWeightDecode b hb w = G.U s x ∧ ‖w‖ ≤ 2*‖u‖ ∧
                    Tendsto v atTop (𝓝 w) := by
  obtain ⟨R,hR,hRp,hRc,hOrd⟩ := exists_fixedTotal_weighted_ordinary_operator cap hcap
  refine ⟨R,hR,hRp,hRc,?_⟩
  intro base hratio c B hB
  obtain ⟨ε₀,hε₀,C,hC,hAction⟩ :=
    exists_trialQuarticMarked_fixedTotal_smallMassCountAction_uniform base c hratio B hB
  let Q := ∑' d, ordinaryDegreeBudget 1 2 univ d
  have hQ : 0 ≤ Q := tsum_nonneg (ordinaryDegreeBudget_nonneg zero_le_one 2 univ)
  let L (E : ℝ) := (c.vertex*E)^2 * Q
  let K (E : ℝ) := C * (E^2 * (1+|Real.log E|)^6)
  have hL0 : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun E : ℝ => E) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [L,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),Function.comp_def] using
      (((h.const_mul c.vertex).pow 2).mul_const Q)
  have hK0 : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    simpa only [K,mul_zero] using tendsto_smallMassCountPrice.const_mul C
  have hsmall : ∀ᶠ E : ℝ in 𝓝[>] 0,
      (3*K E*Real.exp 2*5 + 2*L E) * Real.exp 1 < 1/4 := by
    have hp := hK0.const_mul 3 |>.mul_const (Real.exp 2) |>.mul_const 5
    have h := (hp.add (hL0.const_mul 2)).mul_const (Real.exp 1)
    simp only [mul_zero,zero_mul,add_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  obtain ⟨ε₁,hε₁,hBound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  let ε := min ε₀ (min ε₁ (c.vertex)⁻¹)
  refine ⟨ε, lt_min hε₀ (lt_min hε₁ (inv_pos.mpr (vertex_pos c))), ?_⟩
  intro widths hA hRs A β hβ hβB P hP hPε H D M
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hPε₀ : P.1 ≤ ε₀ := hPε.trans (min_le_left _ _)
  have hPε₁ : P.1 ≤ ε₁ := hPε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU : c.vertex * P.1 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity [vertex_pos c], ?_⟩
    have h := hPε.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left h (vertex_pos c).le).trans_eq (mul_inv_cancel₀ (vertex_pos c).ne')
  obtain ⟨hIO,O,hO,hOentry,hOweight⟩ := hOrd A hA c hE.le hP le_rfl univ
  obtain ⟨F,S,G,hFC,hcore,hFcut,hFentry,hG,hS,hSCore,hSD,hSEntry⟩ :=
    hAction widths hRs β hβ hβB hP hPε₀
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
  · intro a b hb hba ha s hs u
    have hGap : 0 ≤ a-b := sub_nonneg.mpr hba.le
    have hGap₂ : a-b ≤ 2 := (sub_le_self a hb).trans ha
    have hFC' : F.C = K P.1 := hFC.trans (by dsimp only [K]; ring)
    have hKs : 0 ≤ K P.1 := by dsimp only [K]; positivity
    have hLs : 0 ≤ L P.1 := mul_nonneg (sq_nonneg _) hQ
    have hPrice : 3*K P.1*Real.exp a*(2*(a-b)+1) + (a-b)*L P.1 ≤
        3*K P.1*Real.exp 2*5 + 2*L P.1 := by
      have hExp := Real.exp_le_exp.mpr ha
      have hFactor : 2*(a-b)+1 ≤ 5 := by linarith
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ 3*K P.1))
          hFactor (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right hGap₂ hLs)
    have hStep : |s| * (3*F.C*Real.exp a*(2*(a-b)+1) + (a-b)*L P.1) * Real.exp 1 ≤ (a-b)/4 := by
      rw [hFC']
      calc
        _ ≤ (a-b) * (3*K P.1*Real.exp 2*5 + 2*L P.1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hs hPrice (by positivity) hGap) (Real.exp_nonneg _)
        _ = (a-b) * ((3*K P.1*Real.exp 2*5 + 2*L P.1) * Real.exp 1) := mul_assoc _ _ _
        _ ≤ (a-b) * (1/4) := mul_le_mul_of_nonneg_left (hBound ⟨hE,hPε₁⟩).le hGap
        _ = _ := by ring
    have hO' (e : ℝ) (he : 0 ≤ e) (hea : e ≤ a) (N : ℕ) :
        ‖(fixedTotalWeightCut e he N).comp (O.comp (fixedTotalWeightDecode e he))‖ ≤ L P.1 :=
      (hOweight e he N).trans (ordinary_budget_small hU (hea.trans ha))
    simpa only [hG₀] using exists_fixedTotal_weighted_perturbed_evolution hb hba F hcore hFcut
      O hO hLs hO' s hStep u

theorem exists_trialPrescribed_fixedTotal_timedWeighted_evolution
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ (c : Constants) {B : ℝ}, 0 ≤ B →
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
                ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 →
                  ∀ s : ℝ, |s| ≤ a-b → ∀ u : H.E,
                  let x := fixedTotalWeightDecode a (hb.trans hba.le) u
                  ∃ (v : ℕ → H.E) (w : H.E),
                    (∀ N, fixedTotalWeightDecode b hb (v N) = exp (s • (Complex.I • T N)) x ∧
                      ‖v N‖ ≤ 2*‖u‖) ∧
                    fixedTotalWeightDecode b hb w = G.U s x ∧ ‖w‖ ≤ 2*‖u‖ ∧
                    Tendsto v atTop (𝓝 w) := by
  obtain ⟨R,hR,hRp,hRc,hUniform⟩ := exists_trialPrescribed_fixedTotal_timedWeighted_evolution_uniform cap hcap
  refine ⟨R,hR,hRp,hRc,?_⟩
  intro A hA hratio hRs c B hB
  obtain ⟨ε,hε,hProp⟩ := hUniform A hratio c hB
  exact ⟨ε,hε,hProp A hA hRs⟩

end QG.Scalar.Scattering
