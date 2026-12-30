import QG.Scalar.Scattering.LateTime.Waves.LateWave
import QG.Scalar.Scattering.LateTime.Waves.LateHardSymmetrize
import QG.Scalar.Scattering.Collision.Generators.Core
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Uniform Cartesian first jets for the initial compact smooth trial. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private cartesian_rescale dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

private def lateTrialInvJac (c : Constants) {n : ℕ} (q : Shell n) : ℂ := (jac c q : ℂ)⁻¹

private theorem lateTrialInvJac_smoothAt (c : Constants) {n : ℕ} {q : Shell n}
    (hq : ∀ j, q j ≠ 0) : ContDiffAt ℝ 1 (lateTrialInvJac c) q := by
  have hj : ContDiffAt ℝ 1 (fun k : Shell n => jac c k) q := by
    unfold jac
    apply contDiffAt_prod
    intro j _
    have hn := (contDiffAt_apply ℝ Space3 (n := 1) j q).norm ℝ (hq j)
    have hpos : 0 < (2 * Real.pi)^3 * 2 * ‖q j‖ / c.hbar^3 := by
      have := norm_pos_iff.mpr (hq j)
      have := Real.pi_pos
      have := c.quantum
      positivity
    exact (Real.contDiffAt_sqrt hpos.ne').comp q ((contDiffAt_const.mul hn).div_const _)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q hj).inv
    (Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hq).ne')

private def lateTrialUnweight (c : Constants) {n : ℕ} (u : Sector n) (i : Spins n)
    (q : Shell n) : ℂ := u q i * lateTrialInvJac c q

private theorem lateTrialUnweight_bound {c : Constants} {n : ℕ} {P : Set (Shell n)}
    {F : Set (Sector n)} (hP : IsCompact P) (hp : ∀ q ∈ P, ∀ j, q j ≠ 0)
    (hF : SmoothPackets c F P) :
    ∃ M ≥ (0 : ℝ), ∀ u ∈ F, ∀ i, ContDiff ℝ 1 (lateTrialUnweight c u i) ∧
      ∀ q, ‖lateTrialUnweight c u i q‖ ≤ M ∧ ‖fderiv ℝ (lateTrialUnweight c u i) q‖ ≤ M := by
  let S : Set (Shell n) := {q | ∀ j, q j ≠ 0}
  have hS : IsOpen S := by
    have he : S = ⋂ j : Fin n, (fun q : Shell n => q j) ⁻¹' ({0} : Set Space3)ᶜ := by
      ext q
      simp [S]
    rw [he]
    exact isOpen_iInter_of_finite fun j => isClosed_singleton.isOpen_compl.preimage (continuous_apply j)
  have hJs : ContDiffOn ℝ 1 (lateTrialInvJac c) S :=
    fun _ hq => (lateTrialInvJac_smoothAt c hq).contDiffWithinAt
  obtain ⟨J₀, hJ₀⟩ := hP.exists_bound_of_continuousOn (hJs.continuousOn.mono hp)
  obtain ⟨J₁, hJ₁⟩ := hP.exists_bound_of_continuousOn
    ((hJs.continuousOn_fderiv_of_isOpen hS (by norm_num)).mono hp)
  obtain ⟨B₀, hB₀⟩ := hF.2 0
  obtain ⟨B₁, hB₁⟩ := hF.2 1
  let J := max 0 (max J₀ J₁)
  let B := max 0 (max B₀ B₁)
  have hJ : 0 ≤ J := le_max_left _ _
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨2 * J * B, by positivity, fun u hu i => ?_⟩
  have huS := (hF.1 u hu).2.2 i 1
  have hzero (q : Shell n) (hq : q ∉ P) :
      lateTrialUnweight c u i =ᶠ[𝓝 q] Function.const (Shell n) 0 := by
    filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hq] with k hk
    have h : u k i = 0 := by
      by_contra hn
      exact hk (fastFive_mem_of_smooth_ne_zero hP.isClosed hF hu hn)
    simp [lateTrialUnweight, h]
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ P
    · exact huS.contDiffAt.mul (lateTrialInvJac_smoothAt c (hp q hq))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero q hq)
  · intro q
    by_cases hq : q ∈ P
    · have hu₀ : ‖u q i‖ ≤ B :=
        (by simpa only [norm_iteratedFDeriv_zero] using hB₀ u hu i q : ‖u q i‖ ≤ B₀).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hu₁ : ‖fderiv ℝ (fun q => u q i) q‖ ≤ B :=
        (by simpa only [norm_iteratedFDeriv_one] using hB₁ u hu i q :
          ‖fderiv ℝ (fun q => u q i) q‖ ≤ B₁).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hJq₀ : ‖lateTrialInvJac c q‖ ≤ J :=
        (hJ₀ q hq).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hJq₁ : ‖fderiv ℝ (lateTrialInvJac c) q‖ ≤ J :=
        (hJ₁ q hq).trans ((le_max_right _ _).trans (le_max_right _ _))
      constructor
      · rw [lateTrialUnweight, norm_mul]
        have hb := mul_le_mul hu₀ hJq₀ (norm_nonneg _) hB
        nlinarith only [hb, mul_nonneg hJ hB]
      · unfold lateTrialUnweight
        rw [fderiv_fun_mul (huS.contDiffAt.differentiableAt (by norm_num))
          ((lateTrialInvJac_smoothAt c (hp q hq)).differentiableAt (by norm_num))]
        apply (norm_add_le _ _).trans
        rw [norm_smul, norm_smul]
        have ha := mul_le_mul hu₀ hJq₁ (norm_nonneg _) hB
        have hb := mul_le_mul hJq₀ hu₁ (norm_nonneg _) hJ
        linarith only [ha, hb]
    · have hz := hzero q hq
      rw [hz.eq_of_nhds, hz.fderiv_eq, fderiv_const, Pi.zero_apply]
      exact ⟨by simpa using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hJ) hB,
        by simpa using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hJ) hB⟩

/-- Small dilations of a fixed compact packet family produce the initial finite-count wave. -/
theorem late_trial_wave {c : Constants} {x : Realized c} (p : Packets x) {n : ℕ}
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P)
    (hp : ∀ k ∈ P, ∀ i, k i ≠ 0) (hF : SmoothPackets c F P) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ L ≥ n,
      LateWave x L (a * ρ) 0 (C / a^(2*n+1)) (p.trial a u) := by
  let Q := permutedShellSet P
  have hQ : IsCompact Q := compact_permutedShellSet hP
  have hq : ∀ q ∈ Q, ∀ i, q i ≠ 0 := by
    rintro q ⟨σ, hσ⟩ i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hp _ hσ (σ.symm i)
  have hG := late_smooth_symmetrize hP hF
  obtain ⟨M, hM, hbound⟩ := lateTrialUnweight_bound hQ hq hG
  obtain ⟨R₀, hR₀⟩ := hQ.exists_bound_of_continuousOn continuousOn_id
  let R := max 1 R₀
  let ρ := (n : ℝ) * R + 1
  let C := M * max 1 c.hbar
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hC : 0 ≤ C := mul_nonneg hM (zero_le_one.trans (le_max_left _ _))
  have hc := c.quantum
  refine ⟨ρ, hρ, C, hC, ?_⟩
  have heps : 0 < min 1 (c.hbar / R) := lt_min zero_lt_one (div_pos hc hR)
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT heps)] with a ha
  have ha₀ : 0 < a := ha.1
  have ha₁ : a ≤ 1 := ha.2.le.trans (min_le_left _ _)
  have haR : a * R ≤ c.hbar := (le_div_iff₀ hR).mp (ha.2.le.trans (min_le_right _ _))
  have haInv : 0 < a⁻¹ := inv_pos.mpr ha₀
  have hb : 1 ≤ a⁻¹ := (one_le_inv₀ ha₀).2 ha₁
  intro u hu L hL
  let v := symmetrize u
  let U := dilatedSector a⁻¹ (cartesian c v)
  let J : Shell n →L[ℝ] Shell n := (c.hbar * a⁻¹) • ContinuousLinearMap.id ℝ (Shell n)
  let w : ℂ := (((a⁻¹ * Real.sqrt a⁻¹)^n : ℝ) : ℂ)
  have hrep (i : Spins n) : (fun k => U k i) = fun k => w * lateTrialUnweight c v i (J k) := by
    funext k
    simp [U, w, J, lateTrialUnweight, lateTrialInvJac, dilatedSector, cartesian,
      div_eq_mul_inv, smul_smul]
  have hv : v ∈ symmetrize '' F := mem_image_of_mem _ hu
  have hOrd := ordered_rescale c a ha₀ u (hF.1 u hu).2.1
  have hout (m : ℕ) (hm : n ≠ m) : x.F.wave m (p.trial a u) =ᵐ[volume] 0 := p.others n _ hOrd m hm
  refine ⟨(finiteCount_iff L _).2 (fun m hm => hout m (hL.trans_lt hm).ne), fun m _ => ?_⟩
  by_cases hm : n = m
  · subst m
    refine ⟨U, ?_, ?_⟩
    · have hs := p.same n _ hOrd
      have he : symmetrize (rescalePacket a u) = rescalePacket a v :=
        funext fun k => funext (symmetrize_rescalePacket a u k)
      rw [← fastTimed_cartesian_symmetrize, he, cartesian_rescale c a ha₀ v] at hs
      exact hs
    · have hw : ‖w‖ ≤ (a⁻¹)^(2*n) := by
        dsimp only [w]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hb)) haInv.le
      have hJ : ‖J‖ ≤ c.hbar * a⁻¹ := by
        dsimp only [J]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc.le haInv.le)]
        exact mul_le_of_le_one_right (mul_nonneg hc.le haInv.le) ContinuousLinearMap.norm_id_le
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        rw [hrep i]
        exact contDiff_const.mul ((hbound v hv i).1.comp J.contDiff)
      · intro k hk
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
        have hi' : v (J k) i ≠ 0 := by
          intro hz
          exact hi (by rw [congrFun (hrep i) k]; simp [lateTrialUnweight, hz])
        have hmem := fastFive_mem_of_smooth_ne_zero hQ.isClosed hG hv hi'
        have hJk : ‖J k‖ ≤ R := (hR₀ (J k) hmem).trans (le_max_right _ _)
        have hscale : (a / c.hbar) • J k = k := by
          change (a / c.hbar) • ((c.hbar * a⁻¹) • k) = k
          rw [smul_smul, ← mul_assoc, div_mul_cancel₀ _ hc.ne', mul_inv_cancel₀ ha₀.ne', one_smul]
        have hkR : ‖k‖ ≤ (a / c.hbar) * R := by
          calc
            ‖k‖ = (a / c.hbar) * ‖J k‖ := by
              conv_lhs => rw [← hscale]
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha₀.le hc.le)]
            _ ≤ _ := mul_le_mul_of_nonneg_left hJk (div_nonneg ha₀.le hc.le)
        have hk₁ : (a / c.hbar) * R ≤ 1 := by
          rw [div_mul_eq_mul_div]
          exact (div_le_one hc).mpr haR
        refine ⟨hkR.trans hk₁, ?_, fun i j _ => Real.sqrt_nonneg _⟩
        rw [Boson.freeTotal_time]
        calc
          _ ≤ ∑ _i : Fin n, a * R := Finset.sum_le_sum fun i _ => by
            refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm k i).trans hkR) hc.le).trans_eq ?_
            field_simp [hc.ne']
          _ = (n : ℝ) * (a * R) := by simp [nsmul_eq_mul]
          _ ≤ a * ρ := by dsimp only [ρ]; nlinarith only [ha₀]
      · intro k i
        have hMi := ((hbound v hv i).2 (J k)).1
        rw [congrFun (hrep i) k, norm_mul]
        have hMC : M ≤ C := by dsimp only [C]; exact le_mul_of_one_le_right hM (le_max_left _ _)
        calc
          _ ≤ (a⁻¹)^(2*n+1) * C := mul_le_mul
            (hw.trans (pow_le_pow_right₀ hb (Nat.le_succ _))) (hMi.trans hMC) (norm_nonneg _) (by positivity)
          _ = _ := by rw [inv_pow, div_eq_mul_inv, mul_comm]
      · intro k i
        have hMi := ((hbound v hv i).2 (J k)).2
        have hD := ((hbound v hv i).1.differentiable (by norm_num) (J k)).hasFDerivAt.comp k J.hasFDerivAt
        have hderiv : fderiv ℝ (fun k => w * lateTrialUnweight c v i (J k)) k =
            w • (fderiv ℝ (lateTrialUnweight c v i) (J k)).comp J := (hD.const_mul w).fderiv
        rw [hrep i, hderiv, norm_smul]
        calc
          _ ≤ ‖w‖ * (‖fderiv ℝ (lateTrialUnweight c v i) (J k)‖ * ‖J‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ (a⁻¹)^(2*n) * (M * (max 1 c.hbar * a⁻¹)) := by
            have hJ' := hJ.trans (mul_le_mul_of_nonneg_right (le_max_right 1 c.hbar) haInv.le)
            exact mul_le_mul hw (mul_le_mul hMi hJ' (norm_nonneg _) hM) (by positivity) (by positivity)
          _ = _ := by rw [pow_succ, inv_pow, div_eq_mul_inv]; dsimp only [C]; ring
  · exact ⟨0, hout m hm, LateWaveJet.zero c m _ _ (div_nonneg hC (pow_nonneg ha₀.le _))⟩

end QG.Scalar.Scattering
