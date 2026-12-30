import QG.Scalar.Scattering.Shifts.SoftShiftImage
import QG.Scalar.Scattering.SoftLimits.Marks.SoftNominalTensor
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSample

/-! Convergence of the literal divided marked shift at every nonaligned
observation, including signed dates of arbitrary size. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

variable {c : Constants} {ι : Type*} {d : Filter ι} {a : ι → ℝ}
    {U : Set (Shell 2)} {F : Set (Sector 2)} {u : ι → Sector 2}

/-- The complementary jitter factor is uniformly contractive. -/
theorem softShift_phase_le (c : Constants) (a t : ℝ) (p l : Space3) :
    ‖1 - formation c a (some t) p l‖ ≤ 1 := by
  simp only [formation, sub_sub_cancel, norm_mul]
  rw [show ∀ w, ‖cis w‖ = 1 from fun w => Complex.norm_exp_I_mul_ofReal w,one_mul]
  exact norm_shiftChar_le _

private theorem softShift_emitter (ha : Tendsto a d (𝓝[>] 0))
    (hF : SmoothPackets c F U) (hu : ∀ᶠ n in d, u n ∈ F)
    (t : ι → ℝ) (p : Shell 2) (l : Space3)
    (hP : total p ∈ futureCone) (hL : l ≠ 0) (i : Fin 2) (j : Spins 2)
    (hgap : ‖p i‖ - ⟪p i, unitDirection l⟫_ℝ ≠ 0) (b e : Axis) :
    let K n := softShiftShell (a n) p l
    Tendsto (fun n => ((soft (K n) i (tt b e) / a n : ℝ) : ℂ) *
        softShiftSample c (a n) (t n) (u n) (K n) i j -
      (Tsoft (nullVec (p i)) (unitDirection l) b e : ℂ) *
        (1 - formation c (a n) (some (t n)) (p i) l) * u n p j) d (𝓝 0) := by
  intro K
  let T n : ℂ := ↑(soft (K n) i (tt b e) / a n)
  let T₀ : ℂ := ↑(Tsoft (nullVec (p i)) (unitDirection l) b e)
  let Z n := softShiftSample c (a n) (t n) (u n) (K n) i j
  let phase n := 1 - formation c (a n) (some (t n)) (p i) l
  have hT : Tendsto (fun n => T n - T₀) d (𝓝 0) := by
    have h := hardShift_soft_tensor ha tendsto_const_nhds tendsto_const_nhds hP hL i hgap b e
    simpa only [T,T₀,K,softShiftShell,Function.comp_def,Complex.ofReal_sub,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hval : Tendsto T d (𝓝 T₀) := by
    simpa only [sub_add_cancel,zero_add] using hT.add_const T₀
  have hZ : Tendsto (fun n => Z n - phase n * u n p j) d (𝓝 0) :=
    hardShift_soft_sample ha tendsto_const_nhds tendsto_const_nhds hP hL hF hu t i j
  have hφ : IsBoundedUnder (· ≤ ·) d (norm ∘ phase) := by
    refine ⟨1,?_⟩
    change ∀ᶠ n in d, ‖phase n‖ ≤ 1
    exact Eventually.of_forall fun n => softShift_phase_le _ _ _ _ _
  have herror := (hT.zero_mul_isBoundedUnder_le hφ).zero_mul_isBoundedUnder_le
    (softPacket_value_bounded hF hu (fun _ => p) j)
  have h := (hval.mul hZ).add herror
  rw [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  change T n * (Z n - phase n * u n p j) + (T n - T₀) * phase n * u n p j =
    T n * Z n - T₀ * phase n * u n p j
  ring

set_option maxHeartbeats 900000 in
theorem hardShift_soft_pointwise {B D : ℝ} (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (hD : 0 < D) (ha : Tendsto a d (𝓝[>] 0)) (hF : SmoothPackets c F U)
    (hu : ∀ᶠ n in d, u n ∈ F) (t : ι → ℝ) (k : Shell 3)
    (hP : total (firstTwo k) ∈ futureCone) (hL : k 2 ≠ 0)
    (hgap : ∀ i, ‖firstTwo k i‖ - ⟪firstTwo k i, unitDirection (k 2)⟫_ℝ ≠ 0)
    (j : Spins 3) :
    Tendsto (fun n => softShiftImage c B D (a n) (t n) (u n) k j -
      softShiftProfile c (a n) (t n) (u n) k j) d (𝓝 0) := by
  have hI := softShiftImage_eq c hB hsmall hD ha tendsto_const_nhds hP hL
  rcases hj : j 2 with ⟨b,e⟩ | ⟨⟩
  · have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
      softShift_emitter ha hF hu t _ _ hP hL i (firstTwo j) (hgap i) b e)
    rw [Finset.sum_const_zero] at hsum
    have h := hsum.const_mul ((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hI] with n hn
    rw [hn.2,softShiftProfile,hj]
    simp only [softTrace,formation,tt,Finset.sum_sub_distrib,mul_one,← Finset.sum_mul,
      mul_sub, ← mul_assoc]
  · refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [hI] with n hn
    rw [hn.2,softShiftProfile,hj]
    simp [softTrace,soft]

end QG.Scalar.Scattering
