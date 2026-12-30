import QG.Scalar.Scattering.Shifts.SoftShiftRegion
import QG.Scalar.Scattering.Shifts.HardShiftEnergyBand
import QG.Scalar.Scattering.LowerClock.LowerClockConjugatePhase

/-! A single physical shift moves the whole momentum support by at
most the active displacement and the new radius. Spectators cost zero. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift
open private lowerClock_freeTotal_append from QG.Scalar.Scattering.LowerClock.LowerClockConjugatePhase

variable {c : Constants} {B D ε a : ℝ}

private theorem softLegs_scaled {r n : ℕ} (c : Constants) (a : ℝ) (p : Shell r) (s : Shell n) :
    a⁻¹ • (c.hbar • Fin.append (c.hbar⁻¹ • p) s) =
      Fin.append (a⁻¹ • p) (a⁻¹ • (c.hbar • s)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Pi.smul_apply,Fin.append_left,smul_inv_smul₀ c.quantum.ne']
  simp only [Pi.smul_apply,Fin.append_right]

private theorem softLegs_step {n : ℕ} (c : Constants) (ha : 0 < a)
    {p : Shell 2} {q : Shell 3} (hr : radius q ≤ ε*a)
    (hm : ∀ j : Fin 2, dist (p j) (q j.castSucc) ≤ ε*a) (s : Shell n) :
    let legs {m : ℕ} (u : Shell m) := softLegs (a⁻¹ • (c.hbar • u))
    dist (legs (Fin.append (c.hbar⁻¹ • p) s)) (legs (Fin.append (c.hbar⁻¹ • q) s)) ≤ ε := by
  dsimp only
  rw [softLegs_scaled,softLegs_scaled]
  refine (softLegs_append_le _ _ _).trans (softLegs_triple ?_ ?_)
  · rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha,
      mul_comm]
    exact hr
  intro j
  rw [Pi.smul_apply,Pi.smul_apply,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr ha).le,
    inv_mul_le_iff₀ ha,mul_comm]
  exact hm j

theorem softShift_radius (c : Constants) (hB : 0 < B) (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k : Shell 3, massShell k →
      hardShiftMask c B (arguments k) ≠ 0 → energy k ≤ D*a → radius k ≤ ε*a := by
  have hl : Tendsto (fun a : ℝ => D * (D*a/c.mass)^4) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa using ((((ht.const_mul D).div_const c.mass).pow 4).const_mul D)
  filter_upwards [self_mem_nhdsWithin,hl.eventually (ge_mem_nhds hε)]
    with a ha hsmall k hk hm hE
  have ha' : 0 < a := ha
  have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hk)
  have hw : arguments k ∈ positiveWindow := ⟨he,hk.2,norm_pos_iff.mpr (hk.1 2)⟩
  have hcap : radius k / energy k ≤ (energy k / c.mass)^4 :=
    (hardShiftMask_support c hB ⟨subset_tsupport _ hm,hw⟩).2.2.2
  have hc := planck_pos c
  calc
    _ ≤ (energy k / c.mass)^4 * energy k := (div_le_iff₀ he).mp hcap
    _ ≤ (D*a / c.mass)^4 * (D*a) := by gcongr
    _ = D * (D*a/c.mass)^4 * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall ha'.le

theorem softShift_move (hB : 0 < B) (hb : B ≤ c.mass/2) (ha : 0 < a)
    (U : Set (Shell 2)) (δ : ℝ)
    (hr : ∀ k : Shell 3, massShell k → hardShiftMask c B (arguments k) ≠ 0 →
      energy k ≤ 2*D*a → radius k ≤ ε*a)
    (ht : ∀ k : Shell 3, massShell k → hardShiftMask c B (arguments k) ≠ 0 →
      energy k ≤ 2*D*a → ∀ i : Fin 2, ∀ z : Sample, activeSample k z →
        ∀ j : Fin 2, dist (incoming c k i z.1 z.2 j) (k j.castSucc) ≤ ε*a)
    (n : ℕ) (s : Shell n) (k : Shell 3) (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0)
    (i : Fin 2) (z : Sample) (hz : activeSample k z) :
    let l := Fin.append (c.hbar⁻¹ • incoming c k i z.1 z.2) s
    let r := Fin.append (c.hbar⁻¹ • k) s
    let P := softShiftRegion c U a D δ
    let Q := softShiftRegion c U a (2*D) (δ+ε)
    (l ∈ P (2+n) → r ∈ Q (3+n)) ∧ (r ∈ P (3+n) → l ∈ Q (2+n)) := by
  intro l r P Q
  have hpair := (hardShiftMask_incomingBand c hB hb hk hm i hz.1 z.2).2.2
  have hs : 0 ≤ (freeTotal c.hbar s).1 := by
    rw [freeTotal_eq_total]
    simp only [total,Prod.fst_sum,nullVec]
    positivity
  have hl : (freeTotal c.hbar l).1 =
      (total (incoming c k i z.1 z.2)).1 + (freeTotal c.hbar s).1 :=
    congrArg Prod.fst (lowerClock_freeTotal_append c _ _)
  have hr' : (freeTotal c.hbar r).1 = energy k + (freeTotal c.hbar s).1 :=
    congrArg Prod.fst (lowerClock_freeTotal_append c _ _)
  have hdist (he : energy k ≤ 2*D*a) :
      dist (softLegs (a⁻¹ • (c.hbar • l))) (softLegs (a⁻¹ • (c.hbar • r))) ≤ ε :=
    softLegs_step c ha (hr k hk hm he) (ht k hk hm he i z hz) s
  constructor
  · rintro ⟨he,hmem⟩
    obtain ⟨v,hv,hd⟩ := mem_thickening_iff.mp hmem
    have h := hdist (by linarith only [he,hl,hpair.1,hs])
    rw [dist_comm] at h
    exact ⟨by linarith only [he,hl,hr',hpair.1,hs],
      mem_thickening_iff.mpr ⟨v,hv,(dist_triangle _ _ _).trans_lt
        ((add_lt_add_of_le_of_lt h hd).trans_eq (add_comm _ _))⟩⟩
  rintro ⟨he,hmem⟩
  obtain ⟨v,hv,hd⟩ := mem_thickening_iff.mp hmem
  have h := hdist (by linarith only [he,hr',hs,(hardShiftMask_incomingBand c hB hb hk hm i
    hz.1 z.2).1.1,hpair.2])
  exact ⟨by linarith only [he,hl,hr',hpair.2,hs],
    mem_thickening_iff.mpr ⟨v,hv,(dist_triangle _ _ _).trans_lt
      ((add_lt_add_of_le_of_lt h hd).trans_eq (add_comm _ _))⟩⟩

end QG.Scalar.Scattering
