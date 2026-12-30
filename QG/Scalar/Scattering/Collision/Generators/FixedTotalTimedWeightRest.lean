import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedWeightEvolution

/-! Timed weight bounds for the exact Wick exponentials and their physical rest limit. -/

noncomputable section
open Filter NormedSpace Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private exp_fixedTotalWickCutToRest exists_weightDecodeOperator
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestWeightedGroupLink

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

private theorem exists_fixedTotalRestWeightLink_at_time {P : Four} (hP : P ∈ futureCone)
    (T : ℕ → Op (fixedTotalOccupationSumHilbert P hP))
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P hP))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ)
    (h : ∀ u : FixedTotalOccupationSum P hP,
      let x := fixedTotalWeightDecode a ha u
      ∃ (v : ℕ → FixedTotalOccupationSum P hP) (w : FixedTotalOccupationSum P hP),
        (∀ N, fixedTotalWeightDecode b hb (v N) = exp (s • (Complex.I • T N)) x ∧
          ‖v N‖ ≤ 2*‖u‖) ∧
        fixedTotalWeightDecode b hb w = G.U s x ∧ ‖w‖ ≤ 2*‖u‖ ∧ Tendsto v atTop (𝓝 w)) :
    let da := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) a ha
    let db := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) b hb
    ∃ (E : ℕ → Op H₀) (U : Op H₀),
      (∀ N u, db (E N u) = exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N))) (da u)) ∧
      (∀ u, db (U u) = (fixedTotalRestGroup P hP G).U s (da u)) ∧
      (∀ N, ‖E N‖ ≤ 2) ∧ ‖U‖ ≤ 2 ∧
      ∀ u, Tendsto (fun N => E N u) atTop (𝓝 (U u)) := by
  intro da db
  let e := fixedTotalOccupationSumUnitary P hP
  have hD (u : RestSum) :
      fixedTotalWeightDecode b hb (e u) = e (db u) := fixedTotalWeightDecode_sumUnitary P hP b hb u
  have hRest (u : RestSum) :
      ∃ (v : ℕ → RestSum) (w : RestSum),
        (∀ N, db (v N) = exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N))) (da u) ∧
          ‖v N‖ ≤ 2*‖u‖) ∧
        db w = (fixedTotalRestGroup P hP G).U s (da u) ∧ ‖w‖ ≤ 2*‖u‖ ∧ Tendsto v atTop (𝓝 w) := by
    obtain ⟨v,w,hv,hw,hwn,ht⟩ := h (e u)
    refine ⟨fun N => e.symm (v N), e.symm w, fun N => ⟨?_,?_⟩, ?_, ?_, ?_⟩
    · apply e.injective
      rw [← hD, e.apply_symm_apply, (hv N).1, exp_fixedTotalWickCutToRest,
        e.apply_symm_apply, fixedTotalWeightDecode_sumUnitary]
    · simpa only [e.norm_map, e.symm.norm_map] using (hv N).2
    · apply e.injective
      rw [← hD, e.apply_symm_apply, hw, fixedTotalRestGroup_apply,
        e.apply_symm_apply, fixedTotalWeightDecode_sumUnitary]
    · simpa only [e.norm_map, e.symm.norm_map] using hwn
    · exact (e.symm.continuous.tendsto w).comp ht
  have hE (N : ℕ) : ∃ E : Op H₀,
      (∀ u, db (E u) = exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N))) (da u)) ∧ ‖E‖ ≤ 2 := by
    apply exists_weightDecodeOperator b hb
      ((exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N)))).comp da) 2 (by norm_num)
    intro u
    obtain ⟨v,_,hv,_⟩ := hRest u
    exact ⟨v N,hv N⟩
  obtain ⟨U,hU,hUn⟩ := exists_weightDecodeOperator b hb
    (((fixedTotalRestGroup P hP G).U s).toContinuousLinearEquiv.toContinuousLinearMap.comp da) 2
    (by norm_num) (fun u => by
      obtain ⟨_,w,_,hw,hwn,_⟩ := hRest u
      exact ⟨w,hw,hwn⟩)
  choose E hE hEn using hE
  refine ⟨E,U,hE,hU,hEn,hUn,fun u => ?_⟩
  obtain ⟨v,w,hv,hw,_,ht⟩ := hRest u
  have hv' (N : ℕ) : v N = E N u :=
    fixedTotalWeightDecode_injective b hb ((hv N).1.trans (hE N u).symm)
  have hw' : w = U u := fixedTotalWeightDecode_injective b hb (hw.trans (hU u).symm)
  rw [hw'] at ht
  exact ht.congr hv'

set_option maxHeartbeats 1600000 in
/-- The uniform timed bound applies to any family with the literal finite
Wick entries and to any Stone group with the prescribed Wick graph core.
Both the finite maps and their strong limit have decoded norm at most two. -/
theorem exists_trialPrescribed_fixedTotal_restTimedWeighted_evolution_uniform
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
              ∀ (S : Spectrum H) (G : BoundedInteraction.Group H) (T : ℕ → Op H),
                Stone S G.U → IsGraphCore S.operator D →
                ∀ hD : D ≤ S.operator.domain,
                (∀ u v : D,
                  ⟪v.val, S.operator ⟨u.val,hD u.property⟩⟫_ℂ = fixedTotalOccupationCoreElement M u v) →
                (∀ N (u v : H.E), ⟪v,T N u⟫_ℂ = fixedTotalLiftElement M P N
                  (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) →
                ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 →
                  ∀ s : ℝ, |s| ≤ a-b →
                  let da := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future)
                    a (hb.trans hba.le)
                  let db := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) b hb
                  ∃ (E : ℕ → Op H₀) (U : Op H₀),
                    (∀ N u, db (E N u) =
                      exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N))) (da u)) ∧
                    (∀ u, db (U u) = (fixedTotalRestGroup P hP G).U s (da u)) ∧
                    (∀ N, ‖E N‖ ≤ 2) ∧ ‖U‖ ≤ 2 ∧
                    ∀ u, Tendsto (fun N => E N u) atTop (𝓝 (U u)) := by
  obtain ⟨R,hR,hRp,hRc,hE⟩ := exists_trialPrescribed_fixedTotal_timedWeighted_evolution_uniform cap hcap
  refine ⟨R,hR,hRp,hRc,?_⟩
  intro base hratio c B hB
  obtain ⟨ε,hε,hProp⟩ := hE base hratio c hB
  refine ⟨ε,hε,?_⟩
  intro widths hA hRs A β hβ hβB P hP hPε H D M S G T hStone hCore hD hCoreEntry hCutEntry a b hb hba ha s hs
  obtain ⟨S₀,G₀,T₀,hStone₀,hCore₀,⟨hD₀,hCoreEntry₀⟩,hCutEntry₀,hTime⟩ :=
    hProp widths hA hRs β hβ hβB hP hPε
  have hT (N : ℕ) : T N = T₀ N := fixedTotalWickCut_unique M N _ _ (hCutEntry N) (hCutEntry₀ N)
  have hG (u : H.E) : G.U s u = G₀.U s u :=
    fixedTotalWickGroups_apply_eq M hStone hStone₀ hCore hCore₀ hD hD₀ hCoreEntry hCoreEntry₀ s u
  apply exists_fixedTotalRestWeightLink_at_time hP T G (hb.trans hba.le) hb s
  intro u x
  obtain ⟨v,w,hv,hw,hwn,ht⟩ := hTime hb hba ha s hs u
  exact ⟨v,w,fun N => ⟨by rw [hT N]; exact (hv N).1,(hv N).2⟩,by rw [hG]; exact hw,hwn,ht⟩

theorem exists_trialPrescribed_fixedTotal_restTimedWeighted_evolution
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ (c : Constants) {B : ℝ}, 0 ≤ B →
        ∃ ε > (0 : ℝ), ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
          ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ ε →
            let H := fixedTotalOccupationSumHilbert P hP
            let D := fixedTotalFiniteOccupations P hP
            let M := trialPrescribedBlock A c β
            ∀ (S : Spectrum H) (G : BoundedInteraction.Group H) (T : ℕ → Op H),
              Stone S G.U → IsGraphCore S.operator D →
              ∀ hD : D ≤ S.operator.domain,
              (∀ u v : D,
                ⟪v.val, S.operator ⟨u.val,hD u.property⟩⟫_ℂ = fixedTotalOccupationCoreElement M u v) →
              (∀ N (u v : H.E), ⟪v,T N u⟫_ℂ = fixedTotalLiftElement M P N
                (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) →
              ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 →
                ∀ s : ℝ, |s| ≤ a-b →
                let da := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future)
                  a (hb.trans hba.le)
                let db := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) b hb
                ∃ (E : ℕ → Op H₀) (U : Op H₀),
                  (∀ N u, db (E N u) =
                    exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N))) (da u)) ∧
                  (∀ u, db (U u) = (fixedTotalRestGroup P hP G).U s (da u)) ∧
                  (∀ N, ‖E N‖ ≤ 2) ∧ ‖U‖ ≤ 2 ∧
                  ∀ u, Tendsto (fun N => E N u) atTop (𝓝 (U u)) := by
  obtain ⟨R,hR,hRp,hRc,hUniform⟩ := exists_trialPrescribed_fixedTotal_restTimedWeighted_evolution_uniform cap hcap
  refine ⟨R,hR,hRp,hRc,?_⟩
  intro A hA hratio hRs c B hB
  obtain ⟨ε,hε,hProp⟩ := hUniform A hratio c hB
  exact ⟨ε,hε,hProp A hA hRs⟩

end QG.Scalar.Scattering
