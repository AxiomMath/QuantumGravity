import QG.Scalar.BlackHoles.Microscopic.Partners.VisitInterpolation
import QG.Canonical.BlackHoles.PartnerComparison
import QG.Recognition.ScalarLaws
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Signed integer comparison and its transfer to the partner walk. -/

noncomputable section

open MeasureTheory Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Recognition
open scoped Classical BigOperators ComplexConjugate ContDiff

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 900000

open private cis_phase_norm cis_phase_add cis_phase_conj cis_scaled_borel
  spectral_cis_nat_apply spectral_conj_cis_nat_apply visitAngular_fourier_moment
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitInterpolation
open private cis_two_pi_int from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private boundedAdd boundedSmul boundedSub bbSub from QG.Spectral.Continuous

/-- The positive and negative powers read the two unitary iterates. -/
def partnerSignedIterate {K : Hilbert} (U : Unitary K K) (n : ℤ) (v : K.E) : K.E :=
  match n with
  | .ofNat m => U^[m] v
  | .negSucc m => U.symm^[m.succ] v

private theorem spectral_cis_int_apply {K : Hilbert} (R : Spectrum K) (U : Unitary K K)
    (hR : R.bounded cis = unitaryOp U) (n : ℤ) (v : K.E) :
    R.bounded (fun u => cis ((n : ℝ)*u)) v = partnerSignedIterate U n v := by
  cases n with
  | ofNat m =>
    change R.bounded (fun u => cis (((m : ℤ) : ℝ)*u)) v = U^[m] v
    simpa only [partnerSignedIterate, Int.cast_natCast] using
      spectral_cis_nat_apply R U hR m v
  | negSucc m =>
    simpa only [partnerSignedIterate, Int.cast_negSucc, Nat.cast_succ, cis_phase_conj, neg_mul] using
      spectral_conj_cis_nat_apply R U hR m.succ v

private theorem fractional_int_add (χ : ℝ → ℝ) (n : ℤ) (l u : ℝ) :
    IdleLaw.fractional χ ((n : ℝ)+l) u = cis ((n : ℝ)*u) • IdleLaw.fractional χ l u := by
  have h₁ : cis (((n : ℝ)+l)*u) = cis ((n : ℝ)*u) * cis (l*u) := by
    rw [add_mul, cis_phase_add]
  have hn : cis ((n : ℝ)*(u-2*Real.pi)) = cis ((n : ℝ)*u) := by
    rw [show (n : ℝ)*(u-2*Real.pi) = (n : ℝ)*u + 2*Real.pi*((-n : ℤ) : ℝ) by push_cast; ring,
      cis_phase_add, cis_two_pi_int, mul_one]
  have h₂ : cis (((n : ℝ)+l)*(u-2*Real.pi)) =
      cis ((n : ℝ)*u) * cis (l*(u-2*Real.pi)) := by
    rw [add_mul, cis_phase_add, hn]
  unfold IdleLaw.fractional
  split
  · rw [h₁, mul_smul]
  split
  · rw [h₂, mul_smul]
  dsimp only
  have hd : (![cis ((n : ℝ)*u) * cis (l*u), cis ((n : ℝ)*u) * cis (l*(u-2*Real.pi))] :
      Fin 2 → ℂ) = cis ((n : ℝ)*u) • ![cis (l*u), cis (l*(u-2*Real.pi))] := by
    funext i
    fin_cases i <;> rfl
  rw [h₁, h₂, hd, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

private theorem sum_phase_borel (a : ℤ → ℂ) (n : ℤ) (window : Finset ℤ) :
    IsBoundedBorel (fun u => ∑ q ∈ window, a q * cis (((n+q : ℤ) : ℝ)*u)) := by
  induction window using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using bbConst (X := ℝ) 0
  | insert q window hq ih =>
    simp only [Finset.sum_insert hq]
    change IsBoundedBorel (((fun _ => a q) * (fun u => cis (((n+q : ℤ) : ℝ)*u))) +
      (fun u => ∑ q ∈ window, a q * cis (((n+q : ℤ) : ℝ)*u)))
    exact bbAdd (bbMul (bbConst (X := ℝ) (a q)) (cis_scaled_borel ((n+q : ℤ) : ℝ))) ih

private theorem bounded_sum_phase {K : Hilbert} (R : Spectrum K) (U : Unitary K K)
    (hR : R.bounded cis = unitaryOp U) (a : ℤ → ℂ) (n : ℤ) (window : Finset ℤ) (v : K.E) :
    R.bounded (fun u => ∑ q ∈ window, a q * cis (((n+q : ℤ) : ℝ)*u)) v =
      ∑ q ∈ window, a q • partnerSignedIterate U (n+q) v := by
  induction window using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : R.bounded (fun _ => 0) = 0 := norm_le_zero_iff.mp
      (boundedNorm R (bbConst 0) le_rfl (fun _ => norm_zero.le))
    rw [hzero, _root_.zero_apply]
  | insert q window hq ih =>
    simp only [Finset.sum_insert hq]
    change R.bounded ((a q • (fun u => cis (((n+q : ℤ) : ℝ)*u))) +
      (fun u => ∑ p ∈ window, a p * cis (((n+p : ℤ) : ℝ)*u))) v = _
    rw [boundedAdd R (bbSmul _ (cis_scaled_borel _)) (sum_phase_borel _ _ _),
      boundedSmul R _ (cis_scaled_borel _), spectral_cis_int_apply R U hR, ih]

private theorem bounded_on_circle {K : Hilbert} (R : Spectrum K)
    (hR : R.P (Ico 0 (2*Real.pi)) = 1) {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ u ∈ Ico 0 (2*Real.pi), ‖f u‖ ≤ ε) (v : K.E) :
    ‖R.bounded f v‖ ≤ ε * ‖v‖ := by
  let J := Ico (0 : ℝ) (2*Real.pi)
  have hJ : MeasurableSet J := measurableSet_Ico
  have hzero : R.law v Jᶜ = 0 := by
    let := R.finite v
    have hu : (R.law v).real univ = (R.law v).real J := by
      rw [R.mass v _ MeasurableSet.univ, R.mass v _ hJ, R.unit, hR]
    have hm : R.law v univ = R.law v J :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hu
    rw [measure_compl hJ (measure_ne_top _ _), ← hm, tsub_self]
  have hae : ∀ᵐ u ∂(R.law v), u ∈ J := by rwa [ae_iff]
  have he : f =ᵐ[R.law v] J.indicator f := by
    filter_upwards [hae] with u hu using (indicator_of_mem hu f).symm
  rw [boundedCongr R hf (bbInd hJ hf) he]
  apply ((R.bounded (J.indicator f)).le_opNorm v).trans
  refine mul_le_mul_of_nonneg_right (boundedNorm R (bbInd hJ hf) hε ?_) (norm_nonneg _)
  intro u
  by_cases hu : u ∈ J
  · simpa only [indicator_of_mem hu] using h u hu
  · simpa only [indicator_of_notMem hu, norm_zero] using hε

private theorem phase_sum_remainder {f : ℝ → ℂ} (hf : Continuous f)
    (hend : f (2*Real.pi) = f 0) (hs : Summable (fun q => ‖visitFourierCoeff f q‖))
    (n : ℤ) (window : Finset ℤ) {u : ℝ} (hu : u ∈ Ico 0 (2*Real.pi)) :
    ‖cis ((n : ℝ)*u) * f u -
      ∑ q ∈ window, visitFourierCoeff f q * cis (((n+q : ℤ) : ℝ)*u)‖ ≤
      ∑' q : {q : ℤ // q ∉ window}, ‖visitFourierCoeff f q.val‖ := by
  let a (q : ℤ) := visitFourierCoeff f q * cis (((n+q : ℤ) : ℝ)*u)
  have hn (q : ℤ) : ‖a q‖ = ‖visitFourierCoeff f q‖ := by
    simp [a, cis_phase_norm]
  have habs : Summable (fun q => ‖a q‖) := hs.congr fun q => (hn q).symm
  have ha : HasSum a (cis ((n : ℝ) * u) * f u) := by
    refine ((visitFourier_hasSum hf hend hs hu).mul_left (cis ((n : ℝ)*u))).congr_fun ?_
    intro q
    simp only [a, Int.cast_add, add_mul, cis_phase_add]
    ring
  change ‖_ - ∑ q ∈ window, a q‖ ≤ _
  rw [← ha.tsum_eq, ← ha.summable.sum_add_tsum_subtype_compl window, add_sub_cancel_left]
  calc
    _ ≤ ∑' q : {q : ℤ // q ∉ window}, ‖a q.val‖ :=
      norm_tsum_le_tsum_norm (habs.subtype {q : ℤ | q ∉ window})
    _ = _ := tsum_congr fun q => hn q.val

/-- The physical circle calculus truncates the launched angular series to a
finite sum of signed iterates with precisely the omitted absolute tail. -/
theorem partnerTurn_truncation {K : Hilbert} (R : Spectrum K) (U : Unitary K K)
    (hsupp : R.P (Ico 0 (2*Real.pi)) = 1) (hR : R.bounded cis = unitaryOp U)
    {χ : ℝ → ℝ} (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2))
    (n : ℤ) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (window : Finset ℤ) (v : K.E) :
    let f := fun u => IdleLaw.fractional χ l u i 0
    ‖R.bounded (fun u => IdleLaw.fractional χ ((n : ℝ)+l) u i 0) v -
      ∑ q ∈ window, visitFourierCoeff f q • partnerSignedIterate U (n+q) v‖ ≤
      (∑' q : {q : ℤ // q ∉ window}, ‖visitFourierCoeff f q.val‖) * ‖v‖ := by
  let f := fun u => IdleLaw.fractional χ l u i 0
  have hf : Continuous f :=
    (visitFirstColumn_contDiff hχ i).continuous.comp (continuous_const.prodMk continuous_id)
  have hend : f (2*Real.pi) = f 0 := by
    simpa only [iteratedDeriv_zero] using visitFirstColumn_endpoint χ l i 0
  obtain ⟨_, _, htail⟩ := visitFirstColumn_fourier_tail hχ i 0
  have hs := (htail l hl).1
  dsimp only
  rw [← bounded_sum_phase R U hR]
  have hmeas : Measurable χ := (hχ.2.1 0).continuous.measurable
  have hfull := visitFractional_boundedBorel hmeas ((n : ℝ)+l) i 0
  have hsmall := sum_phase_borel (visitFourierCoeff f) n window
  rw [← boundedSub R hfull hsmall]
  refine bounded_on_circle R hsupp (bbSub hfull hsmall) (tsum_nonneg fun _ => norm_nonneg _) ?_ v
  intro u hu
  change ‖IdleLaw.fractional χ ((n : ℝ)+l) u i 0 - _‖ ≤ _
  rw [fractional_int_add, Matrix.smul_apply, smul_eq_mul]
  exact phase_sum_remainder hf hend hs n window hu

private theorem iterate_difference_le {K : Hilbert} (A B : Unitary K K)
    (v : K.E) (N : ℕ) (e : ℕ → ℝ)
    (h : ∀ j < N, ‖A (B^[j] v) - B (B^[j] v)‖ ≤ e j) :
    ‖A^[N] v - B^[N] v‖ ≤ ∑ j ∈ Finset.range N, e j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Finset.sum_range_succ]
    calc
      _ ≤ ‖A (A^[N] v) - A (B^[N] v)‖ + ‖A (B^[N] v) - B (B^[N] v)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖A^[N] v - B^[N] v‖ + ‖A (B^[N] v) - B (B^[N] v)‖ := by
        rw [← map_sub A, A.norm_map]
      _ ≤ _ := add_le_add (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h N (Nat.lt_succ_self N))

section Partner

open QG.Canonical

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ} {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
  (W : PartnerWalk.Data Y P)

private theorem partnerVisit_symm (v : W.K.E) :
    W.U.symm v = W.C.symm (W.Sfull.symm v) := by
  apply W.U.injective
  rw [W.U.apply_symm_apply, W.visit, W.C.apply_symm_apply, W.Sfull.apply_symm_apply]

private theorem partnerVisitPhys_symm (v : W.K.E) :
    W.Uphys.symm v = W.Cphys.symm (W.Sfull.symm v) := by
  apply W.Uphys.injective
  rw [W.Uphys.apply_symm_apply, W.visitPhys, W.Cphys.apply_symm_apply, W.Sfull.apply_symm_apply]

/-- Telescope the forward difference on the reference orbit. At each visited
step its crossing portion lies in the stated vacuum-slot submodules, with an
arbitrary residual on which the two contact maps agree. -/
theorem partnerForward_telescoping (v : W.K.E) (N : ℕ)
    (levels : ℕ → Finset ℕ) (a : ℕ → ℕ → W.K.E) (r : ℕ → W.K.E)
    (hdecomp : ∀ j < N, W.U^[j] v = r j + ∑ m ∈ levels j, a j m)
    (hfixed : ∀ j < N, W.Cphys (r j) = W.C (r j))
    (hsupp : ∀ j < N, ∀ m ∈ levels j,
      PartnerPorts.crosses s m ∧ a j m ∈ PartnerWalk.vacuumLevel Y W.body m) :
    ‖W.Uphys^[N] v - W.U^[N] v‖ ≤
      ∑ j ∈ Finset.range N, ∑ m ∈ levels j, 2 * Real.sqrt (1 - P.transmission m) * ‖a j m‖ := by
  apply iterate_difference_le
  intro j hj
  rw [W.visitPhys, W.visit, ← map_sub W.Sfull, W.Sfull.norm_map]
  rw [hdecomp j hj, map_add W.Cphys, map_add W.C, hfixed j hj,
    add_sub_add_left_eq_sub, map_sum W.Cphys, map_sum W.C,
    ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
    (W.compareVacuum m (hsupp j hj m hm).1 _ (hsupp j hj m hm).2).1)

/-- The corresponding reverse support is read after undoing the common free
step. The contact estimate then uses the inverse maps on those vectors. -/
theorem partnerReverse_telescoping (v : W.K.E) (N : ℕ)
    (levels : ℕ → Finset ℕ) (a : ℕ → ℕ → W.K.E) (r : ℕ → W.K.E)
    (hdecomp : ∀ j < N, W.Sfull.symm (W.U.symm^[j] v) = r j + ∑ m ∈ levels j, a j m)
    (hfixed : ∀ j < N, W.Cphys.symm (r j) = W.C.symm (r j))
    (hsupp : ∀ j < N, ∀ m ∈ levels j,
      PartnerPorts.crosses s m ∧ a j m ∈ PartnerWalk.vacuumLevel Y W.body m) :
    ‖W.Uphys.symm^[N] v - W.U.symm^[N] v‖ ≤
      ∑ j ∈ Finset.range N, ∑ m ∈ levels j, 2 * Real.sqrt (1 - P.transmission m) * ‖a j m‖ := by
  apply iterate_difference_le
  intro j hj
  rw [partnerVisitPhys_symm, partnerVisit_symm, hdecomp j hj,
    map_add W.Cphys.symm, map_add W.C.symm, hfixed j hj,
    add_sub_add_left_eq_sub, map_sum W.Cphys.symm, map_sum W.C.symm,
    ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
    (W.compareVacuum m (hsupp j hj m hm).1 _ (hsupp j hj m hm).2).2)

private theorem partnerTurn_transfer {χ : ℝ → ℝ} (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2))
    (t : ℝ) (i : Fin 2) (window : Finset ℤ) (v : W.K.E)
    {ε A τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hv : ‖v‖ ≤ 1)
    (hsigned : ∀ q ∈ window,
      ‖partnerSignedIterate W.Uphys (⌊t/period d⌋+q) v -
        partnerSignedIterate W.U (⌊t/period d⌋+q) v‖ ≤ ε)
    (hcap : ∑ q ∈ window, ‖visitFourierCoeff
      (fun u => IdleLaw.fractional χ (Int.fract (t/period d)) u i 0) q‖ ≤ A)
    (htail : (∑' q : {q : ℤ // q ∉ window}, ‖visitFourierCoeff
      (fun u => IdleLaw.fractional χ (Int.fract (t/period d)) u i 0) q.val‖) ≤ τ) :
    ‖PartnerComparison.turnComponentPhys W χ t i v - W.turnComponent χ t i v‖ ≤ A*ε + 2*τ := by
  let n := ⌊t/period d⌋
  let l := Int.fract (t/period d)
  let a := visitFourierCoeff (fun u => IdleLaw.fractional χ l u i 0)
  let phys := ∑ q ∈ window, a q • partnerSignedIterate W.Uphys (n+q) v
  let ref := ∑ q ∈ window, a q • partnerSignedIterate W.U (n+q) v
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hcount : (n : ℝ) + l = t/period d := by unfold n l Int.fract; ring
  have hp : ‖PartnerComparison.turnComponentPhys W χ t i v - phys‖ ≤ τ := by
    have h := partnerTurn_truncation W.circlePhys W.Uphys W.spectralPhys.1 W.spectralPhys.2
      hχ n l hl i window v
    rw [hcount] at h
    exact h.trans ((mul_le_mul_of_nonneg_right htail (norm_nonneg _)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hτ))
  have hr : ‖W.turnComponent χ t i v - ref‖ ≤ τ := by
    have h := partnerTurn_truncation W.circle W.U W.spectral.1 W.spectral.2 hχ n l hl i window v
    rw [hcount] at h
    exact h.trans ((mul_le_mul_of_nonneg_right htail (norm_nonneg _)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hτ))
  have hmid : ‖phys - ref‖ ≤ A*ε := by
    unfold phys ref
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ window, ‖a q‖ * ε := by
        apply Finset.sum_le_sum
        intro q hq
        rw [← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_left (hsigned q hq) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hcap hε
  calc
    _ ≤ ‖PartnerComparison.turnComponentPhys W χ t i v - phys‖ +
      (‖phys - ref‖ + ‖ref - W.turnComponent χ t i v‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ ≤ _ := by
      rw [norm_sub_rev ref]
      linarith only [hp, hr, hmid]

private theorem norm_linear_sub_le {K L : Hilbert} (B : Between K L) (hB : ‖B‖ ≤ 1)
    (v w : K.E) : ‖B v - B w‖ ≤ ‖v-w‖ := by
  rw [← map_sub]
  exact B.le_of_opNorm_le hB _ |>.trans_eq (one_mul _)

private theorem partnerProjection_star {K L : Hilbert} (J : Iso K L) :
    IsStarProjection (projector J) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · ext v
    change J (J.toContinuousLinearMap.adjoint (J (J.toContinuousLinearMap.adjoint v))) =
      J (J.toContinuousLinearMap.adjoint v)
    rw [adjointIso]
  · rw [projector, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

private theorem partnerOngoing_transfer (χ : ℝ → ℝ) (t : ℝ) (i : Fin 2) (v : W.K.E) :
    ‖PartnerComparison.ongoingPhys W χ t i v - W.ongoing χ t i v‖ ≤
      ‖PartnerComparison.turnComponentPhys W χ t i v - W.turnComponent χ t i v‖ := by
  have hE : ‖W.energy.bounded (forward 1 t)‖ ≤ 1 :=
    boundedNorm _ (forwardBB _ _) zero_le_one (fun u => by rw [forwardWave, waveNorm])
  unfold PartnerComparison.ongoingPhys PartnerWalk.Data.ongoing
  exact (norm_linear_sub_le _ ((partnerProjection_star W.empty).one_sub.norm_le _) _ _).trans
    (norm_linear_sub_le _ hE _ _)

private theorem partnerLastSector_transfer {χ : ℝ → ℝ} (hχ : Measurable χ)
    (t : ℝ) (i : Fin 3) (v : W.K.E) {e : ℝ}
    (h : ∀ j : Fin 2, ‖PartnerComparison.turnComponentPhys W χ t j v -
      W.turnComponent χ t j v‖ ≤ e) :
    ‖PartnerComparison.lastSectorPhys W χ t i v - W.lastSector χ t i v‖ ≤ 2*e := by
  have hE : ‖W.empty.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact W.empty.norm_toContinuousLinearMap_le
  unfold PartnerComparison.lastSectorPhys PartnerWalk.Data.lastSector
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 2, e := Finset.sum_le_sum fun j _ => by
      have hB := boundedNorm Y.emitted (visitLastTurn_boundedBorel hχ (t/period d) i j)
        zero_le_one (fun u => visitLastTurn_entry_norm_le χ (t/period d) u i j)
      exact (norm_linear_sub_le _ hB _ _).trans
        ((norm_linear_sub_le _ hE _ _).trans (h j))
    _ = _ := by simp [two_mul]

private def partnerWindow (Q : ℕ) : Finset ℤ := Finset.Icc (-(Q : ℤ)) Q

private theorem partnerWindow_mem (Q : ℕ) (q : ℤ) :
    q ∈ partnerWindow Q ↔ q.natAbs ≤ Q := by
  rw [partnerWindow, Finset.mem_Icc]
  omega

private theorem partnerWindow_time {B T : ℝ} (hT : 0 < T) {t : ℝ} (ht : |t| ≤ B)
    (Q : ℕ) {q : ℤ} (hq : q ∈ partnerWindow Q) :
    ((⌊t/T⌋+q : ℤ).natAbs : ℝ) ≤ B/T + 1 + Q := by
  have hq' : (q.natAbs : ℝ) ≤ Q :=
    Nat.cast_le.mpr ((partnerWindow_mem Q q).mp hq)
  have hn : ((⌊t/T⌋ : ℤ).natAbs : ℝ) ≤ B/T + 1 := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    have hf : ((⌊t/T⌋ : ℤ) : ℝ) = t/T - Int.fract (t/T) := by rw [Int.fract, sub_sub_cancel]
    rw [hf]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hT, abs_of_nonneg (Int.fract_nonneg (t/T))]
    exact add_le_add (div_le_div_of_nonneg_right ht hT.le) (Int.fract_lt_one _).le
  calc
    _ ≤ ((⌊t/T⌋ : ℤ).natAbs : ℝ) + (q.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_add_le ⌊t/T⌋ q
    _ ≤ _ := add_le_add hn hq'

/-- The two real-time cut columns share a summable coefficient budget and a
polynomial Fourier tail bound. These constants depend on the ramp and order. -/
theorem partnerFourier_constants {χ : ℝ → ℝ} (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2))
    (k : ℕ) :
    ∃ A ≥ 0, ∃ C ≥ 0, ∀ (i : Fin 2) (l : ℝ), l ∈ Icc (0 : ℝ) 1 → ∀ Q : ℕ,
      (∑ q ∈ partnerWindow Q, ‖visitFourierCoeff (fun u => IdleLaw.fractional χ l u i 0) q‖) ≤ A ∧
      (∑' q : {q : ℤ // q ∉ partnerWindow Q},
        ‖visitFourierCoeff (fun u => IdleLaw.fractional χ l u i 0) q.val‖) ≤ C/(1+(Q : ℝ))^k := by
  choose A hA hp using fun i : Fin 2 => visitAngular_fourier_moment
    (visitFirstColumn_contDiff hχ i) (fun l k => visitFirstColumn_endpoint χ l i k) 0
  choose C hC hc using fun i : Fin 2 => visitFirstColumn_fourier_tail hχ i k
  have hA' (i : Fin 2) : A i ≤ ∑ j, A j :=
    Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
  have hC' (i : Fin 2) : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  refine ⟨∑ j, A j, Finset.sum_nonneg (fun j _ => hA j),
    ∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), fun i l hl Q => ⟨?_, ?_⟩⟩
  · obtain ⟨hs, ht⟩ := hp i l hl
    simp only [pow_zero, one_mul] at hs ht
    exact (hs.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans (ht.trans (hA' i))
  · refine ((hc i l hl).2 (partnerWindow Q) (by positivity) ?_).trans
      (div_le_div_of_nonneg_right (hC' i) (by positivity))
    intro q hq
    have hlt : Q < q.natAbs := lt_of_not_ge (fun h => hq ((partnerWindow_mem Q q).mpr h))
    have hle : (Q : ℝ) ≤ q.natAbs := Nat.cast_le.mpr hlt.le
    linarith only [hle]

/-- A common Fourier budget and two signed integer estimates give the
canonical real-time comparison on the same coherent entrance. -/
theorem partnerClose_of_Fourier {χ : ℝ → ℝ} (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2))
    (k : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hFourier : ∀ (i : Fin 2) (l : ℝ), l ∈ Icc (0 : ℝ) 1 → ∀ Q : ℕ,
      (∑ q ∈ partnerWindow Q, ‖visitFourierCoeff (fun u => IdleLaw.fractional χ l u i 0) q‖) ≤ A ∧
      (∑' q : {q : ℤ // q ∉ partnerWindow Q},
        ‖visitFourierCoeff (fun u => IdleLaw.fractional χ l u i 0) q.val‖) ≤ C/(1+(Q : ℝ))^k) :
    ∀ (m Q : ℕ) {bound N ε δ : ℝ},
      0 < period d → 0 ≤ ε → bound ≤ N → bound/period d + 1 + Q ≤ N →
      ε ≤ δ → 2 * (A*ε + 2*(C/(1+(Q : ℝ))^k)) ≤ δ →
      (∀ v ∈ PartnerComparison.initialBall W m, ∀ n : ℕ, (n : ℝ) ≤ N →
        ‖W.Uphys^[n] v - W.U^[n] v‖ ≤ ε) →
      (∀ v ∈ PartnerComparison.initialBall W m, ∀ n : ℕ, (n : ℝ) ≤ N →
        ‖W.Uphys.symm^[n] v - W.U.symm^[n] v‖ ≤ ε) →
      PartnerComparison.Close W m χ bound δ := by
  intro m Q bound N ε δ hT hε hN hQ hδ hδ' hforward hreverse
  let τ := C/(1+(Q : ℝ))^k
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have he : 0 ≤ A*ε + 2*τ := by positivity
  have hsigned (v : W.K.E) (hv : v ∈ PartnerComparison.initialBall W m) (n : ℤ)
      (hn : (n.natAbs : ℝ) ≤ N) :
      ‖partnerSignedIterate W.Uphys n v - partnerSignedIterate W.U n v‖ ≤ ε := by
    cases n with
    | ofNat n => exact hforward v hv n hn
    | negSucc n => exact hreverse v hv n.succ hn
  have hturn (v : W.K.E) (hv : v ∈ PartnerComparison.initialBall W m)
      (t : ℝ) (ht : |t| ≤ bound) (i : Fin 2) :
      ‖PartnerComparison.turnComponentPhys W χ t i v - W.turnComponent χ t i v‖ ≤ A*ε + 2*τ := by
    have hF := hFourier i (Int.fract (t/period d))
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ Q
    exact partnerTurn_transfer W hχ t i (partnerWindow Q) v hε hτ hv.2
      (fun q hq => hsigned v hv _ ((partnerWindow_time hT ht Q hq).trans hQ)) hF.1 hF.2
  have hsingle : A*ε + 2*τ ≤ δ := by linarith only [he, hδ']
  exact ⟨fun v hv n hn => (hforward v hv n (hn.trans hN)).trans hδ,
    fun v hv n hn => (hreverse v hv n (hn.trans hN)).trans hδ,
    fun v hv t ht i => (hturn v hv t ht i).trans hsingle,
    fun v hv t ht i => (partnerOngoing_transfer W χ t i v).trans ((hturn v hv t ht i).trans hsingle),
    fun v hv t ht i => (partnerLastSector_transfer W (hχ.2.1 0).continuous.measurable
      t i v (hturn v hv t ht)).trans hδ'⟩

/-- Two-sided comparison up to integer count `N` supplies the entire
canonical comparison at real times `|t| ≤ bound`. Truncation keeps the modes
`-Q,…,Q`. For the integer comparison use the same coherent initial ball on
both sides, through the larger of the two integer horizons in the hypotheses. -/
theorem partnerClose_of_integer {χ : ℝ → ℝ} (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2))
    (k : ℕ) :
    ∃ A ≥ 0, ∃ C ≥ 0, ∀ (m Q : ℕ) {bound N ε δ : ℝ},
      0 < period d → 0 ≤ ε → bound ≤ N → bound/period d + 1 + Q ≤ N →
      ε ≤ δ → 2 * (A*ε + 2*(C/(1+(Q : ℝ))^k)) ≤ δ →
      (∀ v ∈ PartnerComparison.initialBall W m, ∀ n : ℕ, (n : ℝ) ≤ N →
        ‖W.Uphys^[n] v - W.U^[n] v‖ ≤ ε) →
      (∀ v ∈ PartnerComparison.initialBall W m, ∀ n : ℕ, (n : ℝ) ≤ N →
        ‖W.Uphys.symm^[n] v - W.U.symm^[n] v‖ ≤ ε) →
      PartnerComparison.Close W m χ bound δ := by
  obtain ⟨A, hA, C, hC, hFourier⟩ := partnerFourier_constants hχ k
  exact ⟨A, hA, C, hC, partnerClose_of_Fourier W hχ k hA hC hFourier⟩

end Partner

end QG.Scalar.Microscopic
