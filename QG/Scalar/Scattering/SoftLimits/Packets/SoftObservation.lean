import QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil
import QG.Scalar.Scattering.SoftLimits.Packets.SoftWindow
import QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
import QG.Scalar.Scattering.Shifts.HardShiftNull

/-! Geometry and clocks on the two hard and one soft observation scales. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private softDilation softDilation_apply from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial

/-- Keep the moving total in hard units until the last dilation. -/
def softShiftShell (a : ℝ) (p : Shell 2) (l : Space3) : Shell 3 :=
  a • Fin.snoc p (a^5 • l)

theorem softShiftShell_apply (a : ℝ) (p : Shell 2) (l : Space3) :
    softShiftShell a p l = ![a • p 0, a • p 1, a^6 • l] := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change a • (a^5 • l) = a^6 • l
    rw [smul_smul,← pow_succ']

theorem softShiftShell_dilation {a : ℝ} (ha : 0 < a) (k : Shell 3) :
    softDilation ha k = softShiftShell a (firstTwo k) (k 2) := by
  rw [softDilation_apply,softShiftShell_apply]
  rfl

theorem softShiftShell_radius {a : ℝ} (ha : 0 < a) (p : Shell 2) (l : Space3) :
    radius (softShiftShell a p l) = a^6 * ‖l‖ := by
  rw [softShiftShell_apply]
  change ‖a^6 • l‖ = _
  rw [norm_smul,Real.norm_of_nonneg (pow_pos ha 6).le]

variable {ι : Type*} {d : Filter ι} {a : ι → ℝ} {p : ι → Shell 2} {l : ι → Space3}
    {p₀ : Shell 2} {l₀ : Space3}

theorem softShiftShell_total (ha : Tendsto a d (𝓝[>] 0))
    (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀)) :
    Tendsto (fun n => total (Fin.snoc (p n) (a n ^ 5 • l n))) d (𝓝 (total p₀)) := by
  have ha₀ : Tendsto a d (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have ht : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  have hn : Continuous nullVec := by unfold nullVec; fun_prop
  have hq : Tendsto (fun n => a n ^ 5 • l n) d (𝓝 0) := by simpa using (ha₀.pow 5).smul hl
  simp only [total_shell_snoc]
  simpa only [Function.comp_def,show nullVec 0 = 0 by simp [nullVec],add_zero] using
    (ht.continuousAt.tendsto.comp hp).add
    (hn.continuousAt.tendsto.comp hq)

/-- The observed mark is eventually the unique soft leg. The actual
window reaches its plateau, including every jitter in its support. -/
theorem softShiftShell_window (c : Constants) {B : ℝ} (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (ha : Tendsto a d (𝓝[>] 0)) (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀))
    (hP : total p₀ ∈ futureCone) (hL : l₀ ≠ 0) :
    ∀ᶠ n in d, let k := softShiftShell (a n) (p n) (l n)
      hardShiftMask c B (arguments k) = 1 ∧ markedShell k ∧
      Canonical.HardShift.ratio k ∈ Ioo (0:ℝ) 1 ∧
      ∀ i b, |b| < 1/2 → future (shifted c k i b) := by
  let K (n : ι) : Shell 3 := Fin.snoc (p n) (a n ^ 5 • l n)
  have ht := softShiftShell_total ha hp hl
  have hE : 0 < (total p₀).1 := (norm_nonneg _).trans_lt hP
  have hM := invariantMass_pos_of_future _ hP
  have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have hm' : Tendsto (fun n => Canonical.HardShift.mass (K n)) d (𝓝 (invariantMass (total p₀))) :=
    hm.continuousAt.tendsto.comp ht
  have he : Tendsto (fun n => energy (K n)) d (𝓝 (total p₀).1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hwin := hardShiftMask_soft c hB ha he hm' hl.norm hE hM (norm_pos_iff.mpr hL)
  obtain ⟨u,hu⟩ := pair_has_restAngle p₀ hP
  have hnz (i) : p₀ i ≠ 0 := by
    rw [hu]
    exact (massShell_boostedRestPair _ hP u).1 i
  have hleg (i) : ∀ᶠ n in d, p n i ≠ 0 := ((tendsto_pi_nhds.mp hp) i).eventually_ne (hnz i)
  filter_upwards [ha.eventually self_mem_nhdsWithin, hwin, hm'.eventually_const_lt hM,
    hl.eventually_ne hL, hleg 0, hleg 1] with n han hw hmn hln h₀ h₁
  have han' : 0 < a n := han
  let k := softShiftShell (a n) (p n) (l n)
  have htotal : total k = a n • total (K n) := total_smul _ han'.le _
  have hmK : Canonical.HardShift.mass k = a n * Canonical.HardShift.mass (K n) := by
    rw [Canonical.HardShift.mass,htotal,invariantMass_smul _ han'.le]
    rfl
  have heK : energy k = a n * energy (K n) := by rw [energy,htotal]; rfl
  have hmask : hardShiftMask c B (arguments k) = 1 := by
    rw [arguments,heK,hmK,softShiftShell_radius han']
    exact hw
  have hk : massShell k := by
    refine ⟨?_, show 0 < Canonical.HardShift.mass k by rw [hmK]; exact mul_pos han' hmn⟩
    intro i
    rw [show k = _ from softShiftShell_apply (a n) (p n) (l n)]
    fin_cases i
    · exact smul_ne_zero han'.ne' h₀
    · exact smul_ne_zero han'.ne' h₁
    · exact smul_ne_zero (pow_pos han' 6).ne' hln
  exact ⟨hmask,hardShiftMask_geometry c hB hsmall k hk (hmask.trans_ne one_ne_zero)⟩

theorem softShiftShell_log (c : Constants) (ha : Tendsto a d (𝓝[>] 0))
    (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀)) (hP : total p₀ ∈ futureCone) :
    Tendsto (fun n => (1 + |Real.log (a n)|) / logFactor c (softShiftShell (a n) (p n) (l n)))
      d (𝓝 1) := by
  have ht := continuous_fst.continuousAt.tendsto.comp (softShiftShell_total ha hp hl)
  refine (hardShift_logFactor_soft c ha ht ((norm_nonneg _).trans_lt hP)).congr' ?_
  filter_upwards [ha.eventually self_mem_nhdsWithin] with n hn
  rw [logFactor,scale,energy,softShiftShell,total_smul _ (show 0 < a n from hn).le]
  rfl

/-- Multiplication by the diverging jitter scale still kills the
recoil error. This comparison allows unbounded, independent dates. -/
theorem softShiftShell_angle (ha : Tendsto a d (𝓝[>] 0))
    (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀)) (hP : total p₀ ∈ futureCone)
    (i : Fin 2) :
    Tendsto (fun n => (1 + |Real.log (a n)|) *
      (emissionAngle (softShiftShell (a n) (p n) (l n)) i -
        (1 - ⟪unitDirection (p n i),unitDirection (l n)⟫_ℝ))) d (𝓝 0) := by
  have ha₀ : Tendsto a d (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have h₅ : Tendsto (fun n => a n^5) d (𝓝 0) := by simpa using ha₀.pow 5
  have hq : Tendsto (fun n => a n^5 • l n) d (𝓝 0) := by simpa using h₅.smul hl
  have hlog : Tendsto (fun n => Real.log (a n) * a n^5) d (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_ofNat] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (5:ℝ))).comp ha
  have hrate : Tendsto (fun n => (1+|Real.log (a n)|) * a n^5) d (𝓝 0) := by
    have hsum : Tendsto (fun n => a n^5 + |Real.log (a n) * a n^5|) d (𝓝 0) := by
      simpa using h₅.add hlog.abs
    refine hsum.congr' ?_
    filter_upwards [ha.eventually self_mem_nhdsWithin] with n hn
    rw [abs_mul,abs_of_pos (pow_pos (show 0 < a n from hn) 5),add_mul,one_mul]
  obtain ⟨C,_,hC⟩ := hardShift_emissionAngle_recoil p₀ hP i
  have ht := (softShiftShell_total ha hp hl).eventually (isOpen_futureCone.mem_nhds hP)
  have hc : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  have hp' := (hc.continuousAt.tendsto.comp hp).eventually (isOpen_futureCone.mem_nhds hP)
  have hlim : Tendsto (fun n => (1+|Real.log (a n)|) * a n^5 * (C * ‖l n‖)) d (𝓝 0) := by
    simpa using hrate.mul (hl.norm.const_mul C)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [ha.eventually self_mem_nhdsWithin,(hp.prodMk_nhds hq).eventually hC,ht,hp']
    with n hn hrec hfuture hpair
  have h : 0 < a n := hn
  let K : Shell 3 := Fin.snoc (p n) (a n^5 • l n)
  have hlast : K 2 = a n^5 • l n := Fin.snoc_last _ _
  have hcomp : total K - nullVec (K 2) ∈ futureCone := by
    rw [hlast,total_shell_snoc,add_sub_cancel_right]
    exact hpair
  rw [softShiftShell,hardShift_emissionAngle_smul h K hfuture hcomp,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 + |Real.log (a n)|)]
  change |emissionAngle K i - (1 - ⟪unitDirection (p n i), unitDirection (a n^5 • l n)⟫_ℝ)| ≤
    C * ‖a n^5 • l n‖ at hrec
  rw [unitDirection_pos_smul _ (pow_pos h 5),norm_smul,Real.norm_of_nonneg (pow_pos h 5).le] at hrec
  exact (mul_le_mul_of_nonneg_left hrec (by positivity)).trans_eq (by ring)

end QG.Scalar.Scattering
