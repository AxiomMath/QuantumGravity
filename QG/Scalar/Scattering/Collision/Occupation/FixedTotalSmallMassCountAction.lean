import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialSmallMassCore
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
import QG.Scalar.Scattering.PhaseSpace.CollisionRadii
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMark

/-! The actual quartic and marked count action, with a small lab-energy
coefficient in its linear occupation bound. -/

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral BoundedInteraction

open private Occupied cut cut_apply cut_inner compression compression_apply compression_on_core
  fixedTotalOccupationAction from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private dense_fixedTotalCoreRange from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore
open private trialQuarticBlock_zero symmetric_trialQuarticBlock trialQuarticBlock_integrable
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore

/-- On the exact screened occupation sum, the quartic and marked trial
generator has a one-step unitary realization. The linear occupation price
is uniform over bounded profiles and is of order E²(1+|log E|)⁶
on the indicated lab-energy interval. -/
theorem exists_trialQuarticMarked_fixedTotal_smallMassCountAction_uniform
    (base : CollisionData) (c : Constants) (hRatio : base.ratio = ratio)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (widths : CollisionData), widths.Rs ≤ 1/2 →
      let A := withExitRadii base widths
      ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
      ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ ε →
      let H := fixedTotalOccupationSumHilbert P hP
      let D := fixedTotalFiniteOccupations P hP
      ∃ (F : FiniteCount.Action H) (S : Spectrum H) (G : BoundedInteraction.Group H),
        F.C = C * P.1^2 * (1+|Real.log P.1|)^6 ∧
        (∀ n (u : H.E), u ∈ F.core n ↔ ∀ m > n, u m = 0) ∧
        (∀ N (u : H.E), F.compression N u ∈ F.core N) ∧
        (∀ N (u v : H.E), ⟪v, F.compression N u⟫_ℂ =
          fixedTotalOccupationCoreElement (trialQuarticMarkedBlock A c β) (cut N u) (cut N v)) ∧
        G.U = F.unitaryGroup ∧ Stone S G.U ∧ IsGraphCore S.operator D ∧
        ∃ hD : D ≤ S.operator.domain, ∀ u v : D,
          ⟪v.val, S.operator ⟨u.val, hD u.property⟩⟫_ℂ =
            fixedTotalOccupationCoreElement (trialQuarticMarkedBlock A c β) u v := by
  obtain ⟨ε, hε, Cq, hCq, hQ⟩ := exists_fixedTotalTrialPairLifted_small_count_bound base c B hB
  obtain ⟨Co, hCo, ho⟩ := exists_fixedTotalOriginalMark_bound base c hRatio
  obtain ⟨Ca, hCa, ha⟩ := exists_fixedTotalAddedMark_bound_uniform c
  let C := Cq + (2*Co + 2*Ca) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨ε, hε, C, hC, ?_⟩
  intro widths hRs A β hβ hβB P hP hPε H D
  have hOriginal : originalMarkBlock A c = originalMarkBlock base c := rfl
  have hPair : trialPrescribedBlock A c β 2 2 = trialPrescribedBlock base c β 2 2 := rfl
  have ho := ho (P := P) hP
  rw [← hOriginal] at ho
  have ha := ha A hRs (P := P) hP
  let Q := trialQuarticBlock A c β
  let O := originalMarkBlock A c
  let A' := addedMarkBlock A c
  let M := Q + (O + A')
  have hP₀ : 0 < P.1 := (norm_nonneg _).trans_lt hP
  let L := (1 + |Real.log P.1|)^6
  let K := C * P.1^2 * L
  have hL : 1 ≤ L := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hK : 0 < K := by dsimp only [K, L]; positivity
  have hsO : FixedTotalMarkedSupport O := fixedTotalOriginalMark_support A c
  have hsA : FixedTotalMarkedSupport A' := fixedTotalAddedMark_support A c
  have hIQ : ∀ N, FixedTotalCompressionIntegrable Q P hP N := trialQuarticBlock_integrable A c β hβ hβB
  have hIO : ∀ N, FixedTotalCompressionIntegrable O P hP N :=
    fixedTotalMarked_compressionIntegrable O hsO
      (fun n u v => (ho n u v).1) (fun n u v => (ho n u v).2.1)
  have hIA : ∀ N, FixedTotalCompressionIntegrable A' P hP N :=
    fixedTotalMarked_compressionIntegrable A' hsA
      (fun n u v => (ha n u v).1) (fun n u v => (ha n u v).2.1)
  have hIM (N : ℕ) : FixedTotalCompressionIntegrable (O+A') P hP N :=
    fixedTotalCompressionIntegrable_add O A' (hIO N) (hIA N)
  have hI (N : ℕ) : FixedTotalCompressionIntegrable M P hP N :=
    fixedTotalCompressionIntegrable_add Q (O+A') (hIQ N) (hIM N)
  have hsym : SymmetricBlocks M :=
    symmetricBlocks_add (symmetric_trialQuarticBlock A c β)
      (symmetricBlocks_add (symmetric_originalMarkBlock A c) (symmetric_addedMarkBlock A c))
  have hstep (a b : ℕ) (hab : a+1 < b) : M (2+a) (2+b) = 0 := by
    simp only [Pi.add_apply, M, Q, O, A', trialQuarticBlock_zero A c β a b (by omega),
      fixedTotalMarked_upper_step _ hsO a b hab, fixedTotalMarked_upper_step _ hsA a b hab, add_zero]
  have hcQ := trialQuarticBlock_column_bound_of_lifted A c β hP
    (show 0 ≤ Cq * P.1^2 * L by positivity)
    (by
      intro n u v
      have hLift : fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 n
          (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) =
          fixedTotalLifted (trialPrescribedBlock base c β) P 0 0 n
            (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) := by
        simp only [fixedTotalLifted, fixedTotalEntry, hPair]
      rw [hLift]
      exact hQ β hβ hβB P.1 ⟨hP₀, hPε⟩ hP le_rfl n u v)
  have hcO := fixedTotalMarkedCore_column_bound O hsO (show 0 ≤ Co * P.1^2 by positivity)
    (fun n u v => (ho n u v).2.2.1) (fun n u v => (ho n u v).2.2.2)
  have hcA := fixedTotalMarkedCore_column_bound A' hsA (show 0 ≤ Ca * P.1^2 by positivity)
    (fun n u v => (ha n u v).2.2.1) (fun n u v => (ha n u v).2.2.2)
  have hbound (n : ℕ) (u v : D) (hu : ∀ m > n, u.val m = 0) :
      ‖fixedTotalOccupationCoreElement M u v‖ ≤ K * ((n : ℝ)+1) * ‖u‖ * ‖v‖ := by
    change ‖fixedTotalOccupationCoreElement (Q+(O+A')) u v‖ ≤ _
    rw [fixedTotalOccupationCoreElement_add_blocks Q (O+A') hIQ hIM,
      fixedTotalOccupationCoreElement_add_blocks O A' hIO hIA]
    have hsmall : Cq * P.1^2 * L + (2*(Co*P.1^2) + 2*(Ca*P.1^2)) ≤ K := by
      have hL' := mul_le_mul_of_nonneg_left hL (show 0 ≤ (2*Co + 2*Ca) * P.1^2 by positivity)
      have hnon : 0 ≤ P.1^2 * L := by dsimp only [L]; positivity
      dsimp only [K, C]
      nlinarith only [hL', hnon]
    refine ((norm_add_le _ _).trans (add_le_add (hcQ n u v hu)
      ((norm_add_le _ _).trans (add_le_add (hcO n u v hu) (hcA n u v hu))))).trans ?_
    have hN := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hsmall (show 0 ≤ (n : ℝ)+1 by positivity)) (norm_nonneg u)) (norm_nonneg v)
    convert hN using 1
    ring
  have hB' (u : D) : ∃ K' : ℝ, ∀ v : D, ‖fixedTotalOccupationCoreElement M u v‖ ≤ K' * ‖v‖ :=
    ⟨K * ((u.property.choose : ℝ)+1) * ‖u‖,
      fun v => hbound u.property.choose u v u.property.choose_spec⟩
  let T := fixedTotalOccupationCoreOperator M hsym hI hB'
  have hsa : IsSelfAdjoint T.closure :=
    fixedTotalOccupationCoreOperator_selfAdjoint_of_upper_step M hsym hI hB' hstep hK.le hbound
  have hnorm (N : ℕ) (u : T.domain) (hu : u.val ∈ Occupied N) :
      ‖T u‖ ≤ K * ((N : ℝ)+1) * ‖u‖ :=
    rieszCoreOperator_norm_le dense_fixedTotalCoreRange
      (fixedTotalOccupationCoreForm M hsym hI) hB' u (K * ((N : ℝ)+1) * ‖u‖) (by positivity)
      (fun v => hbound N u v hu)
  let hprop (n : ℕ) (u : T.domain) (hu : u.val ∈ Occupied n) : T u ∈ Occupied (n+1) :=
    fixedTotalOccupationCoreOperator_upper_step M hsym hI hB' hstep u hu
  let F := fixedTotalOccupationAction T rfl
    (fixedTotalOccupationCoreOperator_symmetric M hsym hI hB') hK hnorm hprop
  let G : BoundedInteraction.Group H := ⟨F.unitaryGroup, F.unitaryGroup_add, F.unitaryGroup_continuous⟩
  have hderiv (u : T.domain) :
      HasDerivAt (fun s => G.U s u) (Complex.I • T u) 0 := by
    let n := u.property.choose
    have hu : u.val ∈ F.core n := u.property.choose_spec
    have hd := F.unitaryGroup_hasDerivAt_zero (n := n) (v := u.val) hu
    change HasDerivAt (fun s => G.U s u)
      (Complex.I • compression T rfl K hK.le hnorm (n+1) u.val) 0 at hd
    rwa [compression_on_core T rfl K hK.le hnorm hprop (le_rfl : n+1 ≤ n+1) u hu] at hd
  obtain ⟨S, hS, hT⟩ := G.exists_spectrum_eq_closure T hsa hderiv
  have hD : D ≤ S.operator.domain := by rw [hT]; exact T.le_closure.1
  refine ⟨F, S, G, rfl, fun _ _ => Iff.rfl, ?_, ?_, rfl, hS,
    hT.symm ▸ fixedTotalOccupationCoreOperator_graphCore M hsym hI hB' hsa, hD, ?_⟩
  · intro N u m hm
    change compression T rfl K hK.le hnorm N u m = 0
    have he := compression_apply (P := P) (hP := hP) T rfl K hK.le hnorm N u
    rw [he, cut_apply, ite_eq_right (Nat.not_le_of_lt hm)]
  · intro N u v
    let w : T.domain := ⟨(cut N u : H.E), (cut N u).property⟩
    have he : F.compression N u = (cut N (T w) : H.E) :=
      compression_apply (P := P) (hP := hP) T rfl K hK.le hnorm N u
    calc
      ⟪v, F.compression N u⟫_ℂ = ⟪v, (cut N (T w) : H.E)⟫_ℂ := by rw [he]
      _ = ⟪(cut N v : H.E), T w⟫_ℂ := (cut_inner N v (T w)).symm
      _ = _ := fixedTotalOccupationCoreOperator_inner M hsym hI hB' (cut N u) (cut N v)
  · intro u v
    have hg : Graph S.operator u (T u) := by
      rw [hT]
      exact graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure (T.mem_graph u))
    rw [graphValue hg (hD u.property)]
    exact fixedTotalOccupationCoreOperator_inner M hsym hI hB' u v

theorem exists_trialQuarticMarked_fixedTotal_smallMassCountAction
    (A : CollisionData) (c : Constants) (hA : A.ratio = ratio) (hRs : A.Rs ≤ 1/2)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
      ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ ε →
      let H := fixedTotalOccupationSumHilbert P hP
      let D := fixedTotalFiniteOccupations P hP
      ∃ (F : FiniteCount.Action H) (S : Spectrum H) (G : BoundedInteraction.Group H),
        F.C = C * P.1^2 * (1+|Real.log P.1|)^6 ∧
        (∀ n (u : H.E), u ∈ F.core n ↔ ∀ m > n, u m = 0) ∧
        (∀ N (u : H.E), F.compression N u ∈ F.core N) ∧
        (∀ N (u v : H.E), ⟪v, F.compression N u⟫_ℂ =
          fixedTotalOccupationCoreElement (trialQuarticMarkedBlock A c β) (cut N u) (cut N v)) ∧
        G.U = F.unitaryGroup ∧ Stone S G.U ∧ IsGraphCore S.operator D ∧
        ∃ hD : D ≤ S.operator.domain, ∀ u v : D,
          ⟪v.val, S.operator ⟨u.val, hD u.property⟩⟫_ℂ =
            fixedTotalOccupationCoreElement (trialQuarticMarkedBlock A c β) u v := by
  obtain ⟨ε,hε,C,hC,hAction⟩ :=
    exists_trialQuarticMarked_fixedTotal_smallMassCountAction_uniform A c hA B hB
  exact ⟨ε,hε,C,hC,hAction A hRs⟩

end QG.Scalar.Scattering
