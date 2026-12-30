import QG.Scalar.Scattering.SoftLimits.Packets.SoftDivided
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTracePrice

/-! The actual timed hard shift on the two observation scales and its
comparison section, with the mark in the indicated slot. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

/-- Pull the output back by the anisotropic dilation, then divide by
the order of one raising shift. -/
def softShiftImage (c : Constants) (B D a t : ℝ) (u : Sector 2) : Sector 3 :=
  fun k j => (a : ℂ)^7 * hardShiftFreeMarked c B D t (rescalePacket a u)
    (softShiftShell a (firstTwo k) (k 2)) j

open private softDilation from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

theorem softShiftImage_dilation (c : Constants) {a : ℝ} (ha : 0 < a)
    (B D t : ℝ) (u : Sector 2) :
    softShiftImage c B D a t u = fun k j =>
      (a : ℂ)^7 * hardShiftFreeMarked c B D t (rescalePacket a u) (softDilation ha k) j := by
  funext k j
  rw [softShiftShell_dilation]
  rfl

/-- The complementary multiplier to the formation factor. -/
def softShiftProfile (c : Constants) (a t : ℝ) (u : Sector 2) : Sector 3 :=
  fun k j => ((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ) *
    (softTrace c a none (firstTwo k) (k 2) (j 2) -
      softTrace c a (some t) (firstTwo k) (k 2) (j 2)) * u (firstTwo k) (firstTwo j)

theorem softShift_measurable (c : Constants) (B D a t : ℝ) {u : Sector 2}
    (hu : ∀ j, Measurable (fun k => u k j)) (j : Spins 3) :
    Measurable (fun k => softShiftImage c B D a t u k j) ∧
    Measurable (fun k => softShiftProfile c a t u k j) := by
  have hm : Measurable (fun k : Shell 3 => firstTwo k) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_pi_apply (0 : Fin 3)
    · exact measurable_pi_apply (1 : Fin 3)
  have hl := (measurable_pi_apply (2 : Fin 3) : Measurable (fun k : Shell 3 => k 2))
  have htr (s) := (measurable_softTrace c a s (j 2)).comp (hm.prodMk hl)
  have hr (i) : Measurable (fun y => rescalePacket a u y i) :=
    measurable_const.mul ((hu i).comp (measurable_const_smul _))
  have hd : Measurable (fun k : Shell 3 => softShiftShell a (firstTwo k) (k 2)) := by
    simp only [softShiftShell_apply]
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact (measurable_pi_apply (0 : Fin 3)).const_smul a
    · exact (measurable_pi_apply (1 : Fin 3)).const_smul a
    · exact hl.const_smul (a ^ 6)
  have hv : Measurable (fun k : Shell 3 => ((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.div (measurable_const.mul hl.norm))
  exact ⟨measurable_const.mul ((measurable_hardShiftFreeMarked c B D t hr j).comp hd),
    (hv.mul ((htr none).sub (htr (some t)))).mul ((hu (firstTwo j)).comp hm)⟩

def softShiftSample (c : Constants) (a t : ℝ) (u : Sector 2)
    (k : Shell 3) (i : Fin 2) (j : Spins 2) :=
  ∫ z, hardShiftFreePhase c t k i z *
    sample c k i j (fun y => u (a⁻¹ • y)) z ∂sampleMeasure

variable {ι : Type*} {d : Filter ι} {a : ι → ℝ} {k : ι → Shell 3} {k₀ : Shell 3}

theorem softShift_coords (hk : Tendsto k d (𝓝 k₀)) :
    Tendsto (fun n => firstTwo (k n)) d (𝓝 (firstTwo k₀)) ∧
      Tendsto (fun n => k n 2) d (𝓝 (k₀ 2)) := by
  refine ⟨tendsto_pi_nhds.mpr fun i => ?_, tendsto_pi_nhds.mp hk 2⟩
  fin_cases i
  · exact tendsto_pi_nhds.mp hk 0
  · exact tendsto_pi_nhds.mp hk 1

/-- Every fixed positive output cap eventually contains the observation.
Both emitters then use the full integral at the same signed date. -/
theorem softShiftImage_eq (c : Constants) {B D : ℝ} (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    (hD : 0 < D) (ha : Tendsto a d (𝓝[>] 0)) (hk : Tendsto k d (𝓝 k₀))
    (hP : total (firstTwo k₀) ∈ futureCone) (hL : k₀ 2 ≠ 0) :
    ∀ᶠ n in d, let K := softShiftShell (a n) (firstTwo (k n)) (k n 2)
      markedShell K ∧ ∀ (t : ℝ) (u : Sector 2) (j : Spins 3),
        softShiftImage c B D (a n) t u (k n) j =
          ((-c.vertex / (2 * ‖k n 2‖) : ℝ) : ℂ) *
            ∑ i : Fin 2, ((soft K i (j 2) / a n : ℝ) : ℂ) *
              softShiftSample c (a n) t u K i (firstTwo j) := by
  obtain ⟨hp,hl⟩ := softShift_coords hk
  have ht := continuous_fst.continuousAt.tendsto.comp (softShiftShell_total ha hp hl)
  have he := (ha.mono_right nhdsWithin_le_nhds).mul ht
  rw [zero_mul] at he
  filter_upwards [ha.eventually self_mem_nhdsWithin,he.eventually (gt_mem_nhds hD),
    softShiftShell_window c hB hsmall ha hp hl hP hL] with n hn hcap hw
  have hn' : 0 < a n := hn
  let K := softShiftShell (a n) (firstTwo (k n)) (k n 2)
  have hbound : energy K ≤ D := by
    unfold K energy softShiftShell
    rw [total_smul _ hn'.le]
    exact hcap.le
  refine ⟨hw.2.1,fun t u j => ?_⟩
  have hj : (fun i : Fin 2 => j i.castSucc) = firstTwo j := by
    funext i
    fin_cases i <;> rfl
  rw [softShiftImage,hardShift_soft_divided c hn',ite_eq_left
    ⟨hw.2.1.1,hw.1.trans_ne one_ne_zero,hbound⟩,hw.1,mul_one,hj]
  rfl

end QG.Scalar.Scattering
