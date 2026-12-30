import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialCore
import QG.Scalar.Scattering.Collision.Generators.BandedInteraction
import QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup

/-! The physical fixed-total dynamics from symmetric occupation compressions. -/

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral BoundedInteraction

variable {P : Four} {hP : P ∈ futureCone}
local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP
local notation "Core" => fixedTotalFiniteOccupations P hP

private def Occupied (N : ℕ) : Submodule ℂ Fibre where
  carrier := {u | ∀ n > N, u n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {u v} hu hv n hn := by
    change u n + v n = 0
    rw [hu n hn, hv n hn, zero_add]
  smul_mem' z u hu n hn := by
    change z • u n = 0
    rw [hu n hn, smul_zero]

local notation "Graded" => @Occupied P hP

private def cut (N : ℕ) : Fibre →ₗ[ℂ] Core where
  toFun u := ⟨∑ n ∈ Finset.range (N+1), lp.single 2 n (u n), ⟨N, by
    intro n hn
    simp only [lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => lp.single_apply_ne _ _ _ (by
      have hi' := Finset.mem_range.mp hi
      omega)⟩⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_add, Finset.sum_add_distrib]
    rfl
  map_smul' z u := by
    apply Subtype.ext
    change (∑ n ∈ Finset.range (N+1), lp.single 2 n (z • u n) : Fibre) =
      z • ∑ n ∈ Finset.range (N+1), lp.single 2 n (u n)
    simp only [lp.single_smul, Finset.smul_sum]

private theorem cut_apply (N n : ℕ) (u : Fibre) :
    ((cut N u : Fibre) n) = if n ≤ N then u n else 0 := by
  classical
  change (∑ i ∈ Finset.range (N+1), lp.single 2 i (u i) : Fibre) n = _
  simp only [lp.coeFn_sum, Finset.sum_apply]
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))
      (fun i _ hi => lp.single_apply_ne _ _ _ (Ne.symm hi)), lp.single_apply_self]
  · rw [ite_eq_right hn]
    exact Finset.sum_eq_zero fun i hi => lp.single_apply_ne _ _ _ (by
      have hi' := Finset.mem_range.mp hi
      omega)

private theorem cut_eq {N : ℕ} {u : Fibre} (hu : u ∈ Occupied N) : (cut N u : Fibre) = u := by
  ext n
  rw [cut_apply]
  split_ifs with hn
  · rfl
  · exact (hu n (Nat.lt_of_not_ge hn)).symm

private theorem cut_inner (N : ℕ) (u v : Fibre) :
    ⟪(cut N u : Fibre), v⟫_ℂ = ⟪u, (cut N v : Fibre)⟫_ℂ := by
  change ⟪(∑ n ∈ Finset.range (N+1), lp.single 2 n (u n) : Fibre), v⟫_ℂ =
    ⟪u, (∑ n ∈ Finset.range (N+1), lp.single 2 n (v n) : Fibre)⟫_ℂ
  simp only [sum_inner, inner_sum, lp.inner_single_left, lp.inner_single_right]

private theorem cut_norm_le (N : ℕ) (u : Fibre) : ‖(cut N u : Fibre)‖ ≤ ‖u‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
  simp only [← Real.rpow_two, ← ENNReal.toReal_ofNat (n := 2), lp.norm_rpow_eq_tsum hp]
  apply Summable.tsum_le_tsum _ ((lp.memℓp (cut N u : Fibre)).summable hp) ((lp.memℓp u).summable hp)
  intro n
  rw [cut_apply]
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero, Real.zero_rpow hp.ne'] using
      (Real.rpow_nonneg (norm_nonneg (u n)) (2 : ℝ≥0∞).toReal)

private def compression (T : PartialOp H) (hD : T.domain = Core)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ N (u : T.domain), u.val ∈ Occupied N → ‖T u‖ ≤ C * ((N : ℝ)+1) * ‖u‖)
    (N : ℕ) : Op H := by
  let J : Core →ₗ[ℂ] T.domain := LinearMap.codRestrict T.domain (fixedTotalFiniteOccupations P hP).subtype (by
    rw [hD]
    exact Subtype.property)
  let A : Fibre →ₗ[ℂ] Fibre := (fixedTotalFiniteOccupations P hP).subtype.comp
    ((cut N).comp (T.toFun.comp (J.comp (cut N))))
  refine A.mkContinuous (C * ((N : ℝ)+1)) fun u => ?_
  let v := J (cut N u)
  have hv : v.val ∈ Occupied N := by
    intro n hn
    change ((cut N u : Fibre) n) = 0
    rw [cut_apply, ite_eq_right (Nat.not_le_of_lt hn)]
  exact (cut_norm_le N (T v)).trans ((hb N v hv).trans
    (mul_le_mul_of_nonneg_left (cut_norm_le N u) (by positivity)))

private theorem compression_apply (T : PartialOp H) (hD : T.domain = Core)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ N (u : T.domain), u.val ∈ Occupied N → ‖T u‖ ≤ C * ((N : ℝ)+1) * ‖u‖)
    (N : ℕ) (u : Fibre) :
    compression T hD C hC hb N u =
      (cut N (T ⟨(cut N u : Fibre), by rw [hD]; exact (cut N u).property⟩) : Fibre) := rfl

private theorem compression_norm_le (T : PartialOp H) (hD : T.domain = Core)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ N (u : T.domain), u.val ∈ Occupied N → ‖T u‖ ≤ C * ((N : ℝ)+1) * ‖u‖)
    (N : ℕ) : ‖compression T hD C hC hb N‖ ≤ C * ((N : ℝ)+1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [compression_apply]
  let v : T.domain := ⟨(cut N u : Fibre), by rw [hD]; exact (cut N u).property⟩
  change ‖(cut N (T v) : Fibre)‖ ≤ C * ((N : ℝ)+1) * ‖u‖
  have hv : v.val ∈ Occupied N := by
    intro n hn
    change (cut N u : Fibre) n = 0
    rw [cut_apply, ite_eq_right (Nat.not_le_of_lt hn)]
  exact (cut_norm_le N (T v)).trans ((hb N v hv).trans
    (mul_le_mul_of_nonneg_left (cut_norm_le N u) (by positivity)))

private theorem compression_on_core (T : PartialOp H) (hD : T.domain = Core)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ N (u : T.domain), u.val ∈ Occupied N → ‖T u‖ ≤ C * ((N : ℝ)+1) * ‖u‖)
    (hs : ∀ n (u : T.domain), u.val ∈ Occupied n → T u ∈ Occupied (n+1))
    {N n : ℕ} (hN : n+1 ≤ N) (u : T.domain) (hu : u.val ∈ Occupied n) :
    compression T hD C hC hb N u.val = T u := by
  have hcut : (cut N u.val : Fibre) = u.val := cut_eq fun j hj => hu j (by omega)
  have hu' : (⟨(cut N u.val : Fibre), hcut.symm ▸ u.property⟩ : T.domain) = u :=
    Subtype.ext hcut
  rw [compression_apply, hu']
  exact cut_eq fun j hj => hs n u hu j (by omega)

attribute [local irreducible] cut compression

private def fixedTotalOccupationAction (T : PartialOp H) (hD : T.domain = Core)
    (hSym : T.IsFormalAdjoint T) {C : ℝ} (hC : 0 < C)
    (hb : ∀ N (u : T.domain), u.val ∈ Occupied N → ‖T u‖ ≤ C * ((N : ℝ)+1) * ‖u‖)
    (hs : ∀ n (u : T.domain), u.val ∈ Occupied n → T u ∈ Occupied (n+1)) :
    FiniteCount.Action H := by
  let M : ℕ → Op H := compression (P := P) (hP := hP) T hD C hC.le hb
  have hform (N : ℕ) : IsSelfAdjoint (M N) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    let a : T.domain := ⟨(cut N u : Fibre), by rw [hD]; exact (cut N u).property⟩
    let b : T.domain := ⟨(cut N v : Fibre), by rw [hD]; exact (cut N v).property⟩
    change ⟪M N u, v⟫_ℂ = ⟪u, M N v⟫_ℂ
    have hu : M N u = (cut N (T a) : Fibre) :=
      compression_apply (P := P) (hP := hP) T hD C hC.le hb N u
    have hv : M N v = (cut N (T b) : Fibre) :=
      compression_apply (P := P) (hP := hP) T hD C hC.le hb N v
    rw [hu, hv]
    change ⟪(cut N (T a) : Fibre), v⟫_ℂ = ⟪u, (cut N (T b) : Fibre)⟫_ℂ
    rw [cut_inner N (T a) v, ← cut_inner N u (T b)]
    exact hSym a b
  have he {n N : ℕ} {v : Fibre} (hN : n+1 ≤ N) (hv : v ∈ Graded n) :
      M N v = T ⟨v, by rw [hD]; exact ⟨n, hv⟩⟩ := by
    let u : T.domain := ⟨v, by rw [hD]; exact ⟨n, hv⟩⟩
    exact compression_on_core (P := P) (hP := hP) T hD C hC.le hb hs hN u hv
  have hprop {n N : ℕ} {v : Fibre} (hN : n+1 ≤ N) (hv : v ∈ Graded n) :
      M N v ∈ Graded (n+1) := by rw [he hN hv]; exact hs n _ hv
  have hcons {n N : ℕ} {v : Fibre} (hN : n+1 ≤ N) (hv : v ∈ Graded n) :
      M N v = M (n+1) v := (he hN hv).trans (he (le_rfl : n+1 ≤ n+1) hv).symm
  have hnorm (N : ℕ) : ‖M N‖ ≤ C * ((N : ℝ)+1) :=
    compression_norm_le (P := P) (hP := hP) T hD C hC.le hb N
  have hmono : Monotone Graded := fun n m h v hv j hj => hv j (h.trans_lt hj)
  have hdense : Dense (⋃ n, (Graded n : Set Fibre)) :=
    (dense_fixedTotalFiniteOccupations P hP).mono fun v hv => by
      obtain ⟨N, hN⟩ := hv
      exact mem_iUnion.mpr ⟨N, hN⟩
  exact {
    core := Graded
    mono := hmono
    dense := hdense
    compression := M
    selfAdjoint := hform
    C := C
    C_pos := hC
    norm_le := hnorm
    propagate := hprop
    consistent := hcons }

/-- The exact Stone group of the one-step fixed-total generator. -/
private theorem exists_fixedTotalOccupation_spectrum (T : PartialOp H) (hD : T.domain = Core)
    (hsa : IsSelfAdjoint T.closure) (hSym : T.IsFormalAdjoint T) {C : ℝ} (hC : 0 < C)
    (hb : ∀ N (u : T.domain), u.val ∈ Occupied N → ‖T u‖ ≤ C * ((N : ℝ)+1) * ‖u‖)
    (hs : ∀ n (u : T.domain), u.val ∈ Occupied n → T u ∈ Occupied (n+1)) :
    ∃ (S : Spectrum H) (G : BoundedInteraction.Group H), Stone S G.U ∧ S.operator = T.closure := by
  let A := fixedTotalOccupationAction (P := P) (hP := hP) T hD hSym hC hb hs
  let G : BoundedInteraction.Group H := ⟨A.unitaryGroup, A.unitaryGroup_add, A.unitaryGroup_continuous⟩
  have hderiv : ∀ u : T.domain, HasDerivAt (fun t => G.U t u) (Complex.I • T u) 0 := by
    intro u
    have hu : u.val ∈ Core := Eq.mp (congrArg (fun d : Submodule ℂ Fibre => u.val ∈ d) hD) u.property
    obtain ⟨N, hN⟩ := hu
    have hN' : u.val ∈ A.core N := hN
    have hd := A.unitaryGroup_hasDerivAt_zero (n := N) (v := u.val) hN'
    change HasDerivAt (fun t => G.U t u)
      (Complex.I • compression (P := P) (hP := hP) T hD C hC.le hb (N+1) u.val) 0 at hd
    rwa [compression_on_core (P := P) (hP := hP) T hD C hC.le hb hs (le_rfl : N+1 ≤ N+1) u hN] at hd
  obtain ⟨S, hS, hT⟩ := G.exists_spectrum_eq_closure T hsa hderiv
  exact ⟨S, G, hS, hT⟩

open private dense_fixedTotalCoreRange from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore

private theorem exists_fixedTotalSpectrum_of_column_bound (M : BlockLaw) (hM : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hstep : ∀ a b, a+1 < b → M (2+a) (2+b) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hcolumn : ∀ N (u v : Core), (∀ m > N, u.val m = 0) →
      ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ((N : ℝ)+1) * ‖u‖ * ‖v‖) :
    ∃ (S : Spectrum H) (G : BoundedInteraction.Group H), Stone S G.U ∧ IsGraphCore S.operator Core ∧
      ∃ hD : Core ≤ S.operator.domain, ∀ u v : Core,
        ⟪(v : Fibre), S.operator ⟨u, hD u.property⟩⟫_ℂ = fixedTotalOccupationCoreElement M u v := by
  have hB (u : Core) : ∃ K : ℝ, ∀ v : Core, ‖fixedTotalOccupationCoreElement M u v‖ ≤ K * ‖v‖ :=
    ⟨C * ((u.property.choose : ℝ)+1) * ‖u‖,
      fun v => hcolumn u.property.choose u v u.property.choose_spec⟩
  let T := fixedTotalOccupationCoreOperator M hM hI hB
  have hsa : IsSelfAdjoint T.closure :=
    fixedTotalOccupationCoreOperator_selfAdjoint_of_upper_step M hM hI hB hstep hC hcolumn
  have hnorm (N : ℕ) (u : T.domain) (hu : u.val ∈ Occupied N) :
      ‖T u‖ ≤ (C+1) * ((N : ℝ)+1) * ‖u‖ := by
    have h := rieszCoreOperator_norm_le dense_fixedTotalCoreRange
      (fixedTotalOccupationCoreForm M hM hI) hB u (C * ((N : ℝ)+1) * ‖u‖) (by positivity)
      (fun v => hcolumn N u v hu)
    exact h.trans (by gcongr; linarith)
  obtain ⟨S,G,hS,hT⟩ := exists_fixedTotalOccupation_spectrum T rfl hsa
    (fixedTotalOccupationCoreOperator_symmetric M hM hI hB) (C := C+1) (by positivity) hnorm
    (fun n u hu => fixedTotalOccupationCoreOperator_upper_step M hM hI hB hstep u hu)
  have hsub : Core ≤ S.operator.domain := by rw [hT]; exact T.le_closure.1
  refine ⟨S, G, hS, hT.symm ▸ fixedTotalOccupationCoreOperator_graphCore M hM hI hB hsa, hsub, ?_⟩
  intro u v
  have hg : Graph S.operator u (T u) := by
    rw [hT]
    exact graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure (T.mem_graph u))
  rw [graphValue hg (hsub u.property)]
  exact fixedTotalOccupationCoreOperator_inner M hM hI hB u v

open private trialQuarticBlock_zero symmetric_trialQuarticBlock trialQuarticBlock_integrable
  trialQuarticBlock_column_bound from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore

private theorem exists_trialQuarticMarked_fixedTotal_spectrum (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    (hA : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) :
    ∃ (S : Spectrum H) (G : BoundedInteraction.Group H), Stone S G.U ∧ IsGraphCore S.operator Core ∧
      ∃ hD : Core ≤ S.operator.domain, ∀ u v : Core,
        ⟪(v : Fibre), S.operator ⟨u, hD u.property⟩⟫_ℂ =
          fixedTotalOccupationCoreElement (trialQuarticMarkedBlock A c β) u v := by
  obtain ⟨Cq, hCq, hq⟩ := trialQuarticBlock_column_bound A c β hβ hB hP
  obtain ⟨Co, hCo, ho⟩ := exists_fixedTotalOriginalMark_bound A c hA
  obtain ⟨Ca, hCa, ha⟩ := exists_fixedTotalAddedMark_bound A c hRs
  let Q := trialQuarticBlock A c β
  let O := originalMarkBlock A c
  let A' := addedMarkBlock A c
  have hsO : FixedTotalMarkedSupport O := fixedTotalOriginalMark_support A c
  have hsA : FixedTotalMarkedSupport A' := fixedTotalAddedMark_support A c
  have hIQ : ∀ N, FixedTotalCompressionIntegrable Q P hP N := trialQuarticBlock_integrable A c β hβ hB
  have hIO : ∀ N, FixedTotalCompressionIntegrable O P hP N :=
    fixedTotalMarked_compressionIntegrable O hsO
      (fun n u v => (ho hP n u v).1) (fun n u v => (ho hP n u v).2.1)
  have hIA : ∀ N, FixedTotalCompressionIntegrable A' P hP N :=
    fixedTotalMarked_compressionIntegrable A' hsA
      (fun n u v => (ha hP n u v).1) (fun n u v => (ha hP n u v).2.1)
  have hIM (N : ℕ) : FixedTotalCompressionIntegrable (O+A') P hP N :=
    fixedTotalCompressionIntegrable_add O A' (hIO N) (hIA N)
  have hoC : 0 ≤ Co * P.1 ^ 2 := by positivity
  have haC : 0 ≤ Ca * P.1 ^ 2 := by positivity
  have hcO := fixedTotalMarkedCore_column_bound O hsO hoC
    (fun n u v => (ho hP n u v).2.2.1) (fun n u v => (ho hP n u v).2.2.2)
  have hcA := fixedTotalMarkedCore_column_bound A' hsA haC
    (fun n u v => (ha hP n u v).2.2.1) (fun n u v => (ha hP n u v).2.2.2)
  refine exists_fixedTotalSpectrum_of_column_bound (Q + (O + A'))
    (symmetricBlocks_add (symmetric_trialQuarticBlock A c β)
      (symmetricBlocks_add (symmetric_originalMarkBlock A c) (symmetric_addedMarkBlock A c)))
    (fun N => fixedTotalCompressionIntegrable_add Q (O+A') (hIQ N) (hIM N)) ?_
    (C := Cq + (2*(Co*P.1^2) + 2*(Ca*P.1^2))) (by positivity) ?_
  · intro a b hab
    simp only [Pi.add_apply, Q, O, A', trialQuarticBlock_zero A c β a b (by omega),
      fixedTotalMarked_upper_step _ hsO a b hab, fixedTotalMarked_upper_step _ hsA a b hab, add_zero]
  · intro N u v hN
    rw [fixedTotalOccupationCoreElement_add_blocks Q (O+A') hIQ hIM,
      fixedTotalOccupationCoreElement_add_blocks O A' hIO hIA]
    exact ((norm_add_le _ _).trans (add_le_add (hq N u v hN)
      ((norm_add_le _ _).trans (add_le_add (hcO N u v hN) (hcA N u v hN))))).trans_eq (by ring)

open private trialQuarticMarked_compressionIntegrable from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialCore
open private fixedTotalLiftElement_congr_active from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescription

/-- The full trial prescription has a strongly continuous unitary group
with the physical Wick generator on the screened finite-occupation graph core. -/
theorem exists_trialPrescribed_fixedTotal_spectrum (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (β : ℝ → ℝ), Measurable β →
        ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ {P : Four} (hP : P ∈ futureCone),
        let Hₚ := fixedTotalOccupationSumHilbert P hP
        let D := fixedTotalFiniteOccupations P hP
        ∃ (S : Spectrum Hₚ) (G : BoundedInteraction.Group Hₚ), Stone S G.U ∧ IsGraphCore S.operator D ∧
          ∃ hD : D ≤ S.operator.domain, ∀ u v : D,
            ⟪(v : Hₚ.E), S.operator ⟨u, hD u.property⟩⟫_ℂ =
              fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v := by
  obtain ⟨R, hR, hr, hcapR, hOrd⟩ := exists_fixedTotalHigherOrdinary_bounded cap hcap
  refine ⟨R, hR, hr, hcapR, ?_⟩
  intro A hA c β hβ B hB hratio hRs P hP Hₚ D
  let Q := trialQuarticMarkedBlock A c β
  let O := higherOrdinaryBlock A c univ
  have hP₀ : 0 ≤ P.1 := (norm_nonneg _).trans hP.le
  obtain ⟨hIO, _, K, hK, _, hKentry⟩ := hOrd A hA c hP₀ hP le_rfl univ
  obtain ⟨S, G, hS, hSC, hSD, hSQ⟩ := exists_trialQuarticMarked_fixedTotal_spectrum
    (hP := hP) A c β hβ hB hratio hRs
  obtain ⟨T, hT, hg⟩ := G.exists_perturbedSpectrum hS hK
  have hTK : T.operator = addBoundedCollision S.operator K := by
    apply LinearPMap.eq_of_eq_graph
    ext ⟨u,v⟩
    rw [← graphMem, ← graphMem, hg, addBoundedCollision_graph]
  have hTD : D ≤ T.operator.domain := by rw [hTK]; exact hSD
  refine ⟨T, G.perturb K hK, hT, hTK.symm ▸ addBoundedCollision_graphCore K hSC, hTD, ?_⟩
  intro u v
  have hv : Graph T.operator u (S.operator ⟨u, hSD u.property⟩ + K u) :=
    (hg _ _).mpr (by rw [add_sub_cancel_right]; exact ⟨hSD u.property,rfl⟩)
  have hIQ := trialQuarticMarked_compressionIntegrable A c β hβ hB hratio hRs hP
  have he (a b : ℕ) : trialPrescribedBlock A c β (2+a) (2+b) = (Q+O) (2+a) (2+b) :=
    trialPrescribedBlock_eq_trialQuarticMarked_add_higherOrdinary A c β _ _ (by omega) (by omega)
  have hcore : fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v =
      fixedTotalOccupationCoreElement (Q+O) u v :=
    fixedTotalLiftElement_congr_active _ _ he P _ _ _
  rw [graphValue hv (hTD u.property), inner_add_right, hSQ, hKentry, hcore,
    fixedTotalOccupationCoreElement_add_blocks Q O hIQ hIO]

end QG.Scalar.Scattering
