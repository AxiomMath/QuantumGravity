import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogSoftBound
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCoeff
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWick
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Logarithmic derivatives of the scalar original-mark Wick integrals. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private originalMarkWickSlot from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkWick
open private contDiff_originalMarkWickLogSlot from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCoeff
open private markedWickTerm from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWick

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

private theorem contDiff_fixedTotalOriginalMarkCoeff_logCollision (A : CollisionData) (c : Constants)
    (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) (order : ℕ)
    (z : SpectatorShells 0 1 n)
    (hz : total (spectatorActiveShell 0 n z.1) ∈ futureCone) :
    ContDiff ℝ order (fun x =>
      fixedTotalMarkedCoeff (originalMarkWickSlot A c a i j) n i j k l r
        (Real.exp (logMassOfLogCollision c x),0) z) := by
  let p := spectatorActiveShell 0 n z.1
  let q := spectatorActiveShell 1 n z.2
  let U := conj (fixedTotalSpinCoeff (1,0) z.2 r (appendSpins 1 n j k))
  let V := fixedTotalSpinCoeff (1,0) z.1 l (appendSpins 0 n i k)
  let F (y : ℝ) := Real.exp y • originalMarkWickSlot A c a i j (Real.exp y • p, Real.exp y • q)
  have hF := contDiff_originalMarkWickLogSlot A c p q a i j hz order
  have hm : ContDiff ℝ order (logMassOfLogCollision c) := by
    unfold logMassOfLogCollision
    fun_prop
  have hUF : ContDiff ℝ order (fun x => U * F (logMassOfLogCollision c x) * V) :=
    (contDiff_const.mul (hF.comp hm)).mul contDiff_const
  convert hUF using 1
  ext x
  rw [fixedTotalOriginalMarkWickCoeff_rest_log_eq]
  simp only [F, U, V, Complex.real_smul]
  ring

/-- One term of the exact Wick expansion, with the conversion from
relative dilation to the physical logarithmic collision parameter. -/
def fixedTotalOriginalMarkWickLogJet (A : CollisionData) (c : Constants) (a : Fin 3)
    (n order : ℕ) (u v : RestSum) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) (x : ℝ)
    (z : SpectatorShells 0 1 n) : ℂ :=
  ((1/2 : ℝ)^order) •
    markedWickTerm (originalMarkWickLogSlot A c order)
      a n u v i j k l r (Real.exp (logMassOfLogCollision c x),0) z

theorem hasDerivAt_integral_fixedTotalOriginalMarkWickLogJet
    (A : CollisionData) (c : Constants) (hA : A.ratio = ratio) (a : Fin 3) (n order : ℕ)
    (u v : RestSum) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) (x : ℝ) :
    HasDerivAt (fun y => ∫ z, fixedTotalOriginalMarkWickLogJet A c a n order u v i j k l r y z ∂μ[n])
      (∫ z, fixedTotalOriginalMarkWickLogJet A c a n (order+1) u v i j k l r x z ∂μ[n]) x := by
  let m (y : ℝ) := Real.exp (logMassOfLogCollision c y)
  let P (y : ℝ) : Four := (m y,0)
  have hm (y : ℝ) : 0 < m y := Real.exp_pos _
  have hP (y : ℝ) : P y ∈ futureCone := by simpa [P, futureCone] using hm y
  have hmass (y : ℝ) : invariantMass (P y) = m y := invariantMass_rest _ (hm y).le
  let L := m x / 2
  let U := 2 * m x
  have hL : 0 < L := div_pos (hm x) (by norm_num)
  have hU : 0 < U := mul_pos (by norm_num) (hm x)
  let V := m ⁻¹' Ioo L U
  have hV : IsOpen V := by
    apply isOpen_Ioo.preimage
    unfold m logMassOfLogCollision
    fun_prop
  have hx : x ∈ V := by
    change L < m x ∧ m x < U
    dsimp only [L,U]
    constructor <;> linarith [hm x]
  let F (j₀ : ℕ) := fixedTotalOriginalMarkWickLogJet A c a n j₀ u v i j k l r
  let E (z : SpectatorShells 0 1 n) :=
    ‖fixedTotalOccupationWave (v (1+n)) z.2 r‖ *
      fixedTotalMarkedSoftEnvelope a (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2) *
      ‖fixedTotalOccupationWave (u (0+n)) z.1 l‖
  have hE : Integrable E (μ[n]) :=
    integrable_fixedTotalMarkedEnvelope_waveProduct a n l r (u (0+n)) (v (1+n))
  have hMeas (j₀ : ℕ) (y : ℝ) : Measurable (F j₀ y) := by
    have hu := (measurable_fixedTotalOccupationWave (u (0+n)) l).comp
      (measurable_fst : Measurable (Prod.fst : SpectatorShells 0 1 n → _))
    have hv := (measurable_fixedTotalOccupationWave (v (1+n)) r).comp
      (measurable_snd : Measurable (Prod.snd : SpectatorShells 0 1 n → _))
    have hM := measurable_fixedTotalMarkedCoeff
      (measurable_originalMarkWickLogSlot A c j₀ a i j) n i j k l r (hP y)
    exact (measurable_const (a := (1/2 : ℝ)^j₀)).smul (((Complex.continuous_conj.measurable.comp hv).mul hM).mul hu)
  have hBd (j₀ : ℕ) : ∃ B ≥ (0 : ℝ),
      ∀ᵐ z ∂μ[n], ∀ y ∈ V, ‖F j₀ y z‖ ≤ B * E z := by
    obtain ⟨C,hC,hpoint⟩ := originalMarkWickLogSlot_softBound A c j₀ hA a i j L hL
    let K := originalMarkWickLogSlot A c j₀ a i j
    refine ⟨(1/2 : ℝ)^j₀ * (U*C), by positivity, ?_⟩
    filter_upwards [ae_fixedTotalMarkedCoeff_bound (K := K) a n i j k l r hC
      (L := L) (U := U) (fun p q hp he hm hq R hR hL _ => hpoint p q hp he hm hq R hR hL)] with z hz
    intro y hy
    have hy' : L < m y ∧ m y < U := hy
    have hMy := hz _ (hP y) ((hmass y).symm ▸ hy'.1.le) ((hmass y).symm ▸ hy'.2.le)
    simp only [F, fixedTotalOriginalMarkWickLogJet, markedWickTerm, norm_smul, norm_mul,
      Complex.norm_conj, Real.norm_of_nonneg (show 0 ≤ (1/2 : ℝ)^j₀ by positivity)]
    change (1/2 : ℝ)^j₀ * (‖fixedTotalOccupationWave (v (1+n)) z.2 r‖ *
      ‖fixedTotalMarkedCoeff K n i j k l r (P y) z‖ *
      ‖fixedTotalOccupationWave (u (0+n)) z.1 l‖) ≤ _
    calc
      _ ≤ (1/2 : ℝ)^j₀ * (‖fixedTotalOccupationWave (v (1+n)) z.2 r‖ *
        (U * C * fixedTotalMarkedSoftEnvelope a
          (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)) *
        ‖fixedTotalOccupationWave (u (0+n)) z.1 l‖) := by gcongr
      _ = _ := by unfold E; ring
  obtain ⟨B₀, _, hBd₀⟩ := hBd order
  obtain ⟨B₁, _, hBd₁⟩ := hBd (order+1)
  have hInt : Integrable (F order x) (μ[n]) :=
    (hE.const_mul B₀).mono' (hMeas _ _).aestronglyMeasurable (hBd₀.mono fun z hz => hz x hx)
  have hd : ∀ᵐ z ∂μ[n], ∀ y ∈ V,
      HasDerivAt (fun t => F order t z) (F (order+1) y z) y := by
    filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 1 n (1,0)] with z hz
    let K := originalMarkWickSlot A c a i j
    let G (t : ℝ) := fixedTotalMarkedCoeff K n i j k l r (P t) z
    have he (j₀ : ℕ) (t : ℝ) : F j₀ t z =
        conj (fixedTotalOccupationSumWave v (1+n) z.2 r) *
          iteratedDeriv j₀ G t * fixedTotalOccupationSumWave u (0+n) z.1 l := by
      unfold G K P m
      rw [iteratedDeriv_fixedTotalOriginalMarkWickCoeff_logCollision A c a n i j k l r j₀ t z hz]
      simp only [F, fixedTotalOriginalMarkWickLogJet, markedWickTerm, Complex.real_smul]
      ring
    intro y _
    simp_rw [he]
    have hG : ContDiff ℝ (order+1 : ℕ) G :=
      contDiff_fixedTotalOriginalMarkCoeff_logCollision A c a n i j k l r (order+1) z hz
    rw [Nat.cast_succ] at hG
    have hDeriv := (hG.differentiable_iteratedDeriv' order y).hasDerivAt
    simpa only [iteratedDeriv_succ] using
      (hDeriv.const_mul (conj (fixedTotalOccupationSumWave v (1+n) z.2 r))).mul_const
        (fixedTotalOccupationSumWave u (0+n) z.1 l)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hV.mem_nhds hx)
    (Filter.Eventually.of_forall fun y => (hMeas order y).aestronglyMeasurable)
    hInt (hMeas (order+1) x).aestronglyMeasurable hBd₁ (hE.const_mul B₁) hd).2

end QG.Scalar.Scattering
