import QG.Scalar.Scattering.SoftLimits.Packets.SoftContraction
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSamplePrice
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormation

/-! Jitter integration after convergence of the full incoming spin contraction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

variable {c : Constants} {ι : Type*} {d : Filter ι} {a : ι → ℝ}
  {p : ι → Shell 2} {l : ι → Space3} {p₀ : Shell 2} {l₀ : Space3}
  {U : Set (Shell 2)} {F : Set (Sector 2)} {u : ι → Sector 2}

private theorem softShiftShell_scaled (ha : Tendsto a d (𝓝[>] 0))
    (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀)) :
    Tendsto (fun n => (a n)⁻¹ • softShiftShell (a n) (p n) (l n)) d
      (𝓝 (Fin.snoc p₀ 0)) := by
  have ha₀ := ha.mono_right nhdsWithin_le_nhds
  have hq : Tendsto (fun n => a n ^ 5 • l n) d (𝓝 0) := by simpa using (ha₀.pow 5).smul hl
  have hk : Tendsto (fun n => (Fin.snoc (p n) (a n ^ 5 • l n) : Shell 3)) d
      (𝓝 (Fin.snoc p₀ 0)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hq
    | cast i => simpa only [Fin.snoc_castSucc] using (tendsto_pi_nhds.mp hp i)
  exact hk.congr' ((ha.eventually self_mem_nhdsWithin).mono fun n hn =>
    (inv_smul_smul₀ (show 0 < a n from hn).ne' _).symm)

set_option maxHeartbeats 1200000 in
private theorem softShiftSample_uniform (ha : Tendsto a d (𝓝[>] 0))
    (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀)) (hP : total p₀ ∈ futureCone)
    (hL : l₀ ≠ 0) (hF : SmoothPackets c F U) (hu : ∀ᶠ n in d, u n ∈ F)
    (i : Fin 2) (j : Spins 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in d, let k := softShiftShell (a n) (p n) (l n)
      ∀ z : Sample, activeSample k z →
        ‖(∑ s : Spins 2, ((∏ m : Fin 2, spinEntry c k i m z.1 z.2 (s m) (j m) : ℝ) : ℂ) *
          u n ((a n)⁻¹ • incoming c k i z.1 z.2) s) - u n (p n) j‖ ≤ ε := by
  let k n := softShiftShell (a n) (p n) (l n)
  let V := {x : ι × Sample | activeSample (k x.1) x.2}
  let D := (d ×ˢ (⊤ : Filter Sample)) ⊓ 𝓟 V
  have hf : Tendsto Prod.fst D d := tendsto_fst.mono_left inf_le_left
  have hV : ∀ᶠ x in D, x ∈ V := mem_inf_of_right (mem_principal_self V)
  have hm := planck_pos c
  have hw := softShiftShell_window c (half_pos hm) le_rfl ha hp hl hP hL
  have hz : ∀ᶠ x in D, markedShell (k x.1) ∧ activeSample (k x.1) x.2 ∧
      future (shifted c (k x.1) i x.2.1) := by
    filter_upwards [hV,hf.eventually hw] with x h₁ h₂
    exact ⟨h₂.2.1,h₁,h₂.2.2.2 i _ (show activeSample (k x.1) x.2 from h₁).1⟩
  have h := hardShift_soft_contraction (a := a ∘ Prod.fst) (k := k ∘ Prod.fst)
    (z := Prod.snd) (u := u ∘ Prod.fst) i j
    (hf.eventually (ha.eventually self_mem_nhdsWithin))
    ((softShiftShell_scaled ha hp hl).comp hf) (hp.comp hf) hP hz hF (hf.eventually hu)
  have hsmall := h.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < ε by simpa))
  obtain ⟨_,h₁,_,h₂,h₃⟩ := eventually_prod_iff.mp (eventually_inf_principal.mp hsmall)
  exact h₁.mono fun n hn z hz => (h₃ hn (eventually_top.mp h₂ z) hz).le

set_option maxHeartbeats 1100000 in
/-- Uniform in the signed date and the smooth packet, including the
transport of the incoming argument and both spin slots. -/
theorem hardShift_soft_sample (ha : Tendsto a d (𝓝[>] 0))
    (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀)) (hP : total p₀ ∈ futureCone)
    (hL : l₀ ≠ 0) (hF : SmoothPackets c F U) (hu : ∀ᶠ n in d, u n ∈ F)
    (t : ι → ℝ) (i : Fin 2) (j : Spins 2) :
    Tendsto (fun n => let k := softShiftShell (a n) (p n) (l n)
      (∫ z, hardShiftFreePhase c (t n) k i z *
        sample c k i j (fun y => u n ((a n)⁻¹ • y)) z ∂sampleMeasure) -
      (1 - formation c (a n) (some (t n)) (p n i) (l n)) * u n (p n) j) d (𝓝 0) := by
  let k n := softShiftShell (a n) (p n) (l n)
  let v n : Sector 2 := fun y => u n ((a n)⁻¹ • y)
  let Z n := ∫ z, hardShiftFreePhase c (t n) (k n) i z *
    sample c (k n) i j (v n) z ∂sampleMeasure
  let C n := cis (t n * radius (k n) / c.hbar * emissionAngle (k n) i) *
    shiftChar ((t n * radius (k n) / c.hbar) / logFactor c (k n))
  have hm := planck_pos c
  have hZ : Tendsto (fun n => Z n - C n * u n (p n) j) d (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [softShiftShell_window c (half_pos hm) le_rfl ha hp hl hP hL,
      softShiftSample_uniform ha hp hl hP hL hF hu i j (half_pos hε),hu] with n hw he hun
    have hmeas (s) : Measurable (fun y => v n y s) :=
      ((hF.1 _ hun).2.2 s 0).continuous.measurable.comp (measurable_const_smul _)
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hardShift_sample_price c (t n) (k n) i j (v n) hmeas (u n (p n) j)
      (half_pos hε).le hw.2.2.1.1.ne' hw.2.1.2.2.1 (hw.2.2.2 i) he) (half_lt_self hε)
  have hC := (hardShiftFreePhase_formation c ha hp hl hP t i).zero_mul_isBoundedUnder_le
    (softPacket_value_bounded hF hu p j)
  have h := hZ.add hC
  rw [zero_add] at h
  refine h.congr fun n => ?_
  dsimp only [Z,C,k,v]
  rw [sub_mul,sub_add_sub_cancel]

end QG.Scalar.Scattering
