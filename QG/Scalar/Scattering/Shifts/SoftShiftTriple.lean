import QG.Scalar.Scattering.Collision.Generators.FullHardStationary
import QG.Scalar.Scattering.Shifts.SoftShiftReach
import QG.Scalar.Scattering.Shifts.SoftShiftMove
import QG.Scalar.Scattering.Shifts.SoftShiftTravel
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian

/-! The support of the physical raising column at the common hard scale. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private trialWaveSupport trialWaveSupport_at trialWaveSupport_off
  trialWaveSupport_compact inject_waveSupported from QG.Scalar.Scattering.Collision.Generators.FullHardStationary
open private softShift_supported_free from QG.Scalar.Scattering.Shifts.SoftShiftReach
open private permutedShellSet_perm_mem from QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability
open private activePermutation append_comp_activePermutation
  from QG.Scalar.Scattering.Shifts.HardShiftSpectatorDomain

private theorem softShift_triple_compact {P : Set (Shell 2)} (hP : IsCompact P) (ε : ℝ) :
    IsCompact {y : Shell 3 | firstTwo y ∈ P ∧ ‖y 2‖ ∈ Iic ε} := by
  let join (z : Shell 2 × Space3) : Shell 3 := Fin.snoc z.1 z.2
  have hjoin : Continuous join := by
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [join, Fin.snoc_last] using
        (continuous_snd : Continuous (Prod.snd : Shell 2 × Space3 → Space3))
    · simpa only [join, Fin.snoc_castSucc, Function.comp_def] using
        (continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : Shell 2 × Space3 → Shell 2))
  have hsplit :
      {y : Shell 3 | firstTwo y ∈ P ∧ ‖y 2‖ ∈ Iic ε} =
        join '' (P ×ˢ closedBall (0 : Space3) ε) := by
    ext y
    constructor
    · intro hy
      refine ⟨(firstTwo y, y 2), ⟨hy.1, ?_⟩, ?_⟩
      · simpa only [mem_closedBall, dist_zero_right, mem_Iic] using hy.2
      · funext j
        fin_cases j <;> rfl
    · rintro ⟨⟨q, l⟩, h, rfl⟩
      have hl : ‖l‖ ∈ Iic ε := by
        simpa only [mem_closedBall, dist_zero_right, mem_Iic] using h.2
      have hq : firstTwo (join (q,l)) = q := by
        funext j
        fin_cases j <;> rfl
      exact ⟨hq ▸ h.1, hl⟩
  rw [hsplit]
  exact (hP.prod (isCompact_closedBall _ _)).image hjoin

private theorem softShift_triple_perm (y : Shell 3) (σ : Equiv.Perm (Fin 2)) :
    firstTwo (y ∘ activePermutation 1 σ) = firstTwo y ∘ σ ∧
      (y ∘ activePermutation 1 σ) 2 = y 2 := by
  have hcat : Fin.append (firstTwo y) (fun _ : Fin 1 => y 2) = y := by
    funext j
    fin_cases j <;> rfl
  have h := append_comp_activePermutation (firstTwo y) (fun _ : Fin 1 => y 2) σ
  rw [hcat] at h
  rw [h]
  refine ⟨?_, rfl⟩
  funext j
  fin_cases j <;> rfl

set_option maxHeartbeats 1000000 in
/-- Each nonzero wave of the shifted hard trial has two legs in the enlarged
hard region and a third leg of at most the prescribed scaled radius. -/
theorem softShift_raise_triple {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2) {U V P : Set (Shell 2)} (h : Hard U V)
    (hPc : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ q ∈ U, ∀ y, dist y q ≤ δ → y ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {u : Sector 2}, supported U u → ∀ t : ℝ,
      ∀ᵐ k ∂volume,
        x.F.wave 3 (delayFreeConjugate x (hardShiftGatedRaising hB hb) t (p.trial a u)) k ≠ 0 →
        a⁻¹ • (c.hbar • k) ∈ permutedShellSet {y : Shell 3 | firstTwo y ∈ P ∧ ‖y 2‖ ∈ Iic ε} := by
  let T := {y : Shell 3 | firstTwo y ∈ P ∧ ‖y 2‖ ∈ Iic ε}
  have hT : IsCompact T := softShift_triple_compact hPc ε
  have htotal : Continuous (fun q : Shell 2 => (total q).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨D₀, hD₀⟩ := h.1.bddAbove_image htotal.continuousOn
  let D := max D₀ 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have hEU : ∀ q ∈ U, (total q).1 ≤ D := fun q hq =>
    (hD₀ (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  obtain ⟨d, hd, hleg, _, _⟩ := h.2.2
  have h₂D : 0 < 2*D := by positivity
  filter_upwards [self_mem_nhdsWithin, softShift_radius c hB h₂D hε,
    softShift_travel c hB hb h₂D hδ] with a ha hrad htravel u hu t
  have ha' : 0 < a := ha
  let I := (fun q : Shell 2 => a • q) '' U
  let O := (fun y : Shell 3 => a • y) '' T
  have hO : IsCompact O := hT.image (continuous_const_smul a)
  have hSym (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
      k ∘ σ ∈ trialWaveSupport c O n ↔ k ∈ trialWaveSupport c O n := by
    by_cases hn : n = 3
    · subst n
      rw [trialWaveSupport_at]
      exact permutedShellSet_perm_mem O σ (c.hbar • k)
    · simp only [trialWaveSupport_off c O hn, mem_empty_iff_false]
  have hMeas (n : ℕ) : MeasurableSet (trialWaveSupport c O n) :=
    (trialWaveSupport_compact (c := c) hO n).measurableSet
  have hmove (n : ℕ) (s : Shell n) (k : Shell 3) (hk : massShell k)
      (hm : hardShiftMask c B (arguments k) ≠ 0) (i : Fin 2) (z : Sample)
      (hz : activeSample k z)
      (hLeft : Fin.append (c.hbar⁻¹ • incoming c k i z.1 z.2) s ∈ trialWaveSupport c I (2+n)) :
      Fin.append (c.hbar⁻¹ • k) s ∈ trialWaveSupport c O (3+n) := by
    have hn : n = 0 := by
      by_contra hne
      rw [trialWaveSupport_off c I (by omega : 2+n ≠ 2)] at hLeft
      exact hLeft
    subst n
    let l := incoming c k i z.1 z.2
    change Fin.append (c.hbar⁻¹ • l) s ∈ trialWaveSupport c I 2 at hLeft
    change Fin.append (c.hbar⁻¹ • k) s ∈ trialWaveSupport c O 3
    rw [trialWaveSupport_at, Fin.append_right_nil _ _ rfl] at hLeft ⊢
    change c.hbar • (c.hbar⁻¹ • l) ∈ permutedShellSet I at hLeft
    change c.hbar • (c.hbar⁻¹ • k) ∈ permutedShellSet O
    rw [smul_inv_smul₀ c.quantum.ne'] at hLeft ⊢
    obtain ⟨σ, q, hq, hσ⟩ := hLeft
    have hlE : (total l).1 ≤ D*a := calc
      _ = (total (l ∘ σ)).1 := congrArg Prod.fst (total_perm σ l).symm
      _ = a * (total q).1 := by rw [← hσ, total_smul a ha'.le]; rfl
      _ ≤ _ := by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hEU q hq) ha'.le
    have hband := (hardShiftMask_incomingBand c hB hb hk hm i hz.1 z.2).2.2.1
    have he : energy k ≤ 2*D*a := by
      change energy k/2 ≤ (total l).1 at hband
      linarith only [hband, hlE]
    let y := a⁻¹ • k
    let τ := activePermutation 1 σ
    have hperm := softShift_triple_perm y σ
    have hqeq : a⁻¹ • (l ∘ σ) = q := by rw [← hσ, inv_smul_smul₀ ha'.ne']
    have hfirst (j : Fin 2) : firstTwo y j = a⁻¹ • k j.castSucc := by
      fin_cases j <;> rfl
    have hdist : dist (firstTwo (y ∘ τ)) q ≤ δ := by
      apply (dist_pi_le_iff hδ.le).mpr
      intro j
      rw [hperm.1, Function.comp_apply, hfirst, ← congrFun hqeq j]
      simp only [Pi.smul_apply, Function.comp_apply]
      rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr ha').le, inv_mul_le_iff₀ ha',
        mul_comm a δ, dist_comm]
      exact htravel k hk hm he i z hz (σ j)
    have hy₂ : ‖(y ∘ τ) 2‖ ∈ Iic ε := by
      change ‖(y ∘ τ) 2‖ ≤ ε
      rw [hperm.2]
      change ‖a⁻¹ • k 2‖ ≤ ε
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha').le, inv_mul_le_iff₀ ha', mul_comm a ε]
      exact hrad k hk hm he
    refine ⟨τ, y ∘ τ, ⟨hP q hq _ hdist, hy₂⟩, ?_⟩
    change (a • y) ∘ τ = k ∘ τ
    rw [show a • y = k from smul_inv_smul₀ ha'.ne' k]
  have hOrd := ordered_cartesian_supported c h.1
    (fun q hq j => norm_pos_iff.mp (hd.trans_le ((hleg q hq).1 j))) hu
  have hTrial : CollisionWaveSupported x (trialWaveSupport c I) (p.trial a u) :=
    inject_waveSupported p (supported_rescale hu ha') (ordered_rescale c a ha' u hOrd)
  have hR := softShift_raise_reach hB hb hSym hMeas hmove (softShift_supported_free hTrial t)
  rw [delayFreeConjugate_apply]
  have hOut := softShift_supported_free hR (-t) 3
  rw [trialWaveSupport_at] at hOut
  filter_upwards [hOut] with k hk hn
  obtain ⟨σ, y, hy, hyEq⟩ := hk hn
  refine ⟨σ, ?_⟩
  change a⁻¹ • ((c.hbar • k) ∘ σ) ∈ T
  rw [← hyEq, inv_smul_smul₀ ha'.ne']
  exact hy

end QG.Scalar.Scattering
