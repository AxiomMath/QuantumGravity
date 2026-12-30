import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalSignedCutFamily
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrbitContinuity
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalGroupUniqueness

/-! Put the propagated cutoff and realized groups on the common rest weights. -/

noncomputable section
open Filter NormedSpace Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

private theorem exp_fixedTotalWickCutToRest (P : Four) (hP : P ∈ futureCone)
    (T : Op (fixedTotalOccupationSumHilbert P hP)) (s : ℝ) (u : RestSum) :
    exp (s • (Complex.I • fixedTotalWickCutToRest P hP T)) u =
      (fixedTotalOccupationSumUnitary P hP).symm
        (exp (s • (Complex.I • T)) (fixedTotalOccupationSumUnitary P hP u)) := by
  let e := (fixedTotalOccupationSumUnitary P hP).symm.toContinuousLinearEquiv
  let C := e.conjContinuousAlgEquiv
  have hC (X : Op (fixedTotalOccupationSumHilbert P hP)) :
      (C X : Op H₀) = fixedTotalWickCutToRest P hP X := by
    rfl
  have hc : Continuous C := (e.arrowCongr e).continuous
  have hS : C (s • (Complex.I • T)) = s • (Complex.I • fixedTotalWickCutToRest P hP T) := by
    rw [hC]
    apply ContinuousLinearMap.ext
    intro v
    change e (s • (Complex.I • T (e.symm v))) = s • (Complex.I • e (T (e.symm v)))
    have hsr (z : FixedTotalOccupationSum P hP) : e (s • z) = s • e z := map_real_smul e e.continuous s z
    rw [hsr, e.map_smul]
  let : NormedAlgebra ℚ (Op (fixedTotalOccupationSumHilbert P hP)) := NormedAlgebra.restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Op H₀) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [← hS, ← map_exp C hc]
  exact e.conjContinuousAlgEquiv_apply_apply _ u

private theorem exists_weightDecodeOperator {P : Four} {hP : P ∈ futureCone}
    (β : ℝ) (hβ : 0 ≤ β)
    (A : Op (fixedTotalOccupationSumHilbert P hP)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u : FixedTotalOccupationSum P hP, ∃ v : FixedTotalOccupationSum P hP,
      fixedTotalWeightDecode β hβ v = A u ∧ ‖v‖ ≤ C * ‖u‖) :
    ∃ B : Op (fixedTotalOccupationSumHilbert P hP),
      (∀ u, fixedTotalWeightDecode β hβ (B u) = A u) ∧ ‖B‖ ≤ C := by
  choose f hf using h
  let fₗ : FixedTotalOccupationSum P hP →ₗ[ℂ] FixedTotalOccupationSum P hP :=
    { toFun := f
      map_add' := fun u v => (fixedTotalWeightDecode_injective β hβ) (by
        rw [(hf _).1, map_add, map_add, (hf u).1, (hf v).1])
      map_smul' := fun z u => (fixedTotalWeightDecode_injective β hβ) (by
        rw [(hf _).1, RingHom.id_apply, map_smul, map_smul, (hf u).1]) }
  exact ⟨fₗ.mkContinuous C (fun u => (hf u).2), fun u => (hf u).1,
    fₗ.mkContinuous_norm_le hC (fun u => (hf u).2)⟩

/-- The physical propagation witnesses give bounded linear links and strong
cutoff convergence in the common rest representation. Each link decodes
to the same original group or its exact finite-count exponential. -/
theorem exists_fixedTotalRestWeightedGroupLink {P : Four} (hP : P ∈ futureCone)
    (T : ℕ → Op (fixedTotalOccupationSumHilbert P hP))
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P hP))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ s : ℝ, |s| ≤ 1 → ∀ u : FixedTotalOccupationSum P hP,
      let x := fixedTotalWeightDecode α hα u
      ∃ (v : ℕ → FixedTotalOccupationSum P hP) (w : FixedTotalOccupationSum P hP),
        (∀ N, fixedTotalWeightDecode β hβ (v N) = exp (s • (Complex.I • T N)) x ∧
          ‖v N‖ ≤ 2*‖u‖) ∧
        fixedTotalWeightDecode β hβ w = G.U s x ∧ ‖w‖ ≤ 2*‖u‖ ∧ Tendsto v atTop (𝓝 w)) :
    ∃ (E : ℕ → ℝ → Op H₀) (U : ℝ → Op H₀), ∀ s : ℝ, |s| ≤ 1 →
      (∀ N u, fixedTotalWeightDecode β hβ (E N s u) =
        exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N)))
          (fixedTotalWeightDecode α hα u)) ∧
      (∀ u, fixedTotalWeightDecode β hβ (U s u) =
        (fixedTotalRestGroup P hP G).U s (fixedTotalWeightDecode α hα u)) ∧
      (∀ N, ‖E N s‖ ≤ 2) ∧ ‖U s‖ ≤ 2 ∧
      ∀ u, Tendsto (fun N => E N s u) atTop (𝓝 (U s u)) := by
  let e := fixedTotalOccupationSumUnitary P hP
  let dα := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) α hα
  let dβ := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) β hβ
  have hD (u : RestSum) :
      fixedTotalWeightDecode β hβ (e u) = e (dβ u) := fixedTotalWeightDecode_sumUnitary P hP β hβ u
  have hRest (s : ℝ) (hs : |s| ≤ 1) (u : RestSum) :
      ∃ (v : ℕ → RestSum) (w : RestSum),
        (∀ N, dβ (v N) = exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N))) (dα u) ∧
          ‖v N‖ ≤ 2*‖u‖) ∧
        dβ w = (fixedTotalRestGroup P hP G).U s (dα u) ∧ ‖w‖ ≤ 2*‖u‖ ∧
        Tendsto v atTop (𝓝 w) := by
    obtain ⟨v,w,hv,hw,hwn,ht⟩ := h s hs (e u)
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
  have hE (s : ℝ) (hs : |s| ≤ 1) (N : ℕ) :
      ∃ E : Op H₀, (∀ u, dβ (E u) =
        exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N))) (dα u)) ∧ ‖E‖ ≤ 2 := by
    apply exists_weightDecodeOperator β hβ
      ((exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N)))).comp dα) 2 (by norm_num)
    intro u
    obtain ⟨v,_,hv,_⟩ := hRest s hs u
    exact ⟨v N,hv N⟩
  have hU (s : ℝ) (hs : |s| ≤ 1) :
      ∃ U : Op H₀, (∀ u, dβ (U u) = (fixedTotalRestGroup P hP G).U s (dα u)) ∧ ‖U‖ ≤ 2 := by
    apply exists_weightDecodeOperator β hβ
      (((fixedTotalRestGroup P hP G).U s).toContinuousLinearEquiv.toContinuousLinearMap.comp dα) 2 (by norm_num)
    intro u
    obtain ⟨_,w,_,hw,hwn,_⟩ := hRest s hs u
    exact ⟨w,hw,hwn⟩
  choose E hE₀ hEn using hE
  choose U hU₀ hUn using hU
  refine ⟨fun N s => if hs : |s| ≤ 1 then E s hs N else 0,
    fun s => if hs : |s| ≤ 1 then U s hs else 0, fun s hs => ?_⟩
  simp only [dite_eq_left hs]
  refine ⟨fun N => hE₀ s hs N, hU₀ s hs, hEn s hs, hUn s hs, fun u => ?_⟩
  obtain ⟨v,w,hv,hw,_,ht⟩ := hRest s hs u
  have hv' (N : ℕ) : v N = E s hs N u :=
    (fixedTotalWeightDecode_injective β hβ) ((hv N).1.trans (hE₀ s hs N u).symm)
  have hw' : w = U s hs u :=
    (fixedTotalWeightDecode_injective β hβ) (hw.trans (hU₀ s hs u).symm)
  rw [hw'] at ht
  exact ht.congr hv'

set_option maxHeartbeats 1800000 in
/-- A finite family of strict occupation-weight losses uses one small mass
threshold, one exact Wick cutoff family, and one realized physical trial
group. Every link is uniformly bounded for both signs of time. -/
theorem exists_trialPrescribed_fixedTotal_restWeightedGroupLinks
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ (c : Constants) (B : ℝ), 0 ≤ B →
          ∀ {ι : Type} [Fintype ι] (_i₀ : ι) (a b : ι → ℝ)
            (hb : ∀ i, 0 ≤ b i) (hba : ∀ i, b i < a i),
          ∃ ε > (0 : ℝ), ∀ (profile : ℝ → ℝ), Measurable profile →
            (∀ t > 0, |profile t| ≤ B) →
            ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ ε →
            let H := fixedTotalOccupationSumHilbert P hP
            let D := fixedTotalFiniteOccupations P hP
            let M := trialPrescribedBlock A c profile
            ∃ (S : Spectrum H) (G : BoundedInteraction.Group H) (T : ℕ → Op H),
              Stone S G.U ∧ IsGraphCore S.operator D ∧
              (∃ hD : D ≤ S.operator.domain, ∀ u v : D,
                ⟪v.val, S.operator ⟨u.val,hD u.property⟩⟫_ℂ = fixedTotalOccupationCoreElement M u v) ∧
              (∀ N (u v : H.E), ⟪v,T N u⟫_ℂ = fixedTotalLiftElement M P N
                (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) ∧
              (∀ N u, fixedTotalOccupationCut N (fixedTotalWickCutToRest P hP (T N) u) =
                fixedTotalWickCutToRest P hP (T N) u) ∧
              ∃ (E : ι → ℕ → ℝ → Op H₀) (U : ι → ℝ → Op H₀),
                ∀ i (s : ℝ), |s| ≤ 1 →
                  let da := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future)
                    (a i) ((hb i).trans (hba i).le)
                  let db := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) (b i) (hb i)
                  (∀ N u, db (E i N s u) = exp (s • (Complex.I • fixedTotalWickCutToRest P hP (T N))) (da u)) ∧
                  (∀ u, db (U i s u) = (fixedTotalRestGroup P hP G).U s (da u)) ∧
                  (∀ N, ‖E i N s‖ ≤ 2) ∧ ‖U i s‖ ≤ 2 ∧
                  ∀ u, Tendsto (fun N => E i N s u) atTop (𝓝 (U i s u)) := by
  classical
  obtain ⟨R,hR,hRp,hRc,hE⟩ := exists_trialPrescribed_fixedTotal_weighted_evolution cap hcap
  refine ⟨R,hR,hRp,hRc,?_⟩
  intro A hA hRatio hRs c B hB ι _ i₀ a b hb hba
  have hLocal (i : ι) := hE A hA hRatio hRs c hB (hb i) (hba i)
  choose ε hε hLocal using hLocal
  obtain ⟨j,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι) ε ⟨i₀,Finset.mem_univ _⟩
  refine ⟨ε j,hε j,?_⟩
  intro profile hp hBp P hP hPε H D M
  have hPε' (i : ι) : P.1 ≤ ε i := hPε.trans (hmin i (Finset.mem_univ _))
  have hSrc (i : ι) := hLocal i profile hp hBp hP (hPε' i)
  choose S G T hStone hGraph hEntry hCut hProp using hSrc
  choose hD hEntry using hEntry
  have hT (i : ι) (N : ℕ) : T i N = T i₀ N :=
    fixedTotalWickCut_unique M N _ _ (hCut i N) (hCut i₀ N)
  have hG (i : ι) (s : ℝ) (u : H.E) : (G i).U s u = (G i₀).U s u :=
    fixedTotalWickGroups_apply_eq M (hStone i) (hStone i₀) (hGraph i) (hGraph i₀)
      (hD i) (hD i₀) (hEntry i) (hEntry i₀) s u
  have hLinks (i : ι) :=
    exists_fixedTotalRestWeightedGroupLink hP (T i) (G i) ((hb i).trans (hba i).le) (hb i) (hProp i)
  choose E U hLinks using hLinks
  refine ⟨S i₀,G i₀,T i₀,hStone i₀,hGraph i₀,⟨hD i₀,hEntry i₀⟩,hCut i₀,
    fun N => fixedTotalWickCutToRest_supported M N _ (hCut i₀ N),E,U,?_⟩
  intro i s hs da db
  obtain ⟨hEN,hUR,hEn,hUn,ht⟩ := hLinks i s hs
  refine ⟨fun N u => ?_, fun u => ?_, hEn,hUn,ht⟩
  · simpa only [hT i N] using hEN N u
  · rw [hUR, fixedTotalRestGroup_apply, fixedTotalRestGroup_apply, hG]

end QG.Scalar.Scattering
