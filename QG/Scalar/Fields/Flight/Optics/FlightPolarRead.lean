import QG.Scalar.Fields.Flight.Optics.FlightPolarCorrection
import QG.Scalar.Fields.Flight.Optics.FlightRadiusMean
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyMomentum
import Mathlib.Data.Nat.Choose.Sum

/-! Six derivatives of the literal high polar read on the closed radial cut. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Block2 ModeIndex angular polarA)
open QG.Canonical.Null (Diamond polarB polarM φr φu)
open QG.Scalar.Laboratory
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Fields

open private highEnergy_a highEnergy_q highEnergy_A highEnergy_A_scale
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
open private highEnergy_mean_const_mul from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyMomentum

set_option autoImplicit false
set_option maxHeartbeats 2200000

private def PolarReadJet (S : Set ℝ) (C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ r ∈ S, ContDiffAt ℝ 6 f r ∧ ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m f r| ≤ C

private theorem PolarReadJet.mono_bound {S : Set ℝ} {A B : ℝ} {f : ℝ → ℝ}
    (hf : PolarReadJet S A f) (h : A ≤ B) : PolarReadJet S B f :=
  fun r hr => ⟨(hf r hr).1, fun m hm => ((hf r hr).2 m hm).trans h⟩

private theorem PolarReadJet.add {S : Set ℝ} {A B : ℝ} {f g : ℝ → ℝ}
    (hf : PolarReadJet S A f) (hg : PolarReadJet S B g) :
    PolarReadJet S (A + B) (fun r => f r + g r) := by
  intro r hr
  obtain ⟨hf,hfB⟩ := hf r hr
  obtain ⟨hg,hgB⟩ := hg r hr
  refine ⟨hf.add hg,fun m hm => ?_⟩
  rw [iteratedDeriv_fun_add (hf.of_le (by exact_mod_cast hm)) (hg.of_le (by exact_mod_cast hm))]
  exact (abs_add_le _ _).trans (add_le_add (hfB m hm) (hgB m hm))

private theorem PolarReadJet.sub {S : Set ℝ} {A B : ℝ} {f g : ℝ → ℝ}
    (hf : PolarReadJet S A f) (hg : PolarReadJet S B g) :
    PolarReadJet S (A + B) (fun r => f r - g r) := by
  intro r hr
  obtain ⟨hf,hfB⟩ := hf r hr
  obtain ⟨hg,hgB⟩ := hg r hr
  refine ⟨hf.sub hg,fun m hm => ?_⟩
  rw [iteratedDeriv_fun_sub (hf.of_le (by exact_mod_cast hm)) (hg.of_le (by exact_mod_cast hm))]
  have h := abs_add_le (iteratedDeriv m f r) (-(iteratedDeriv m g r))
  rw [← sub_eq_add_neg,abs_neg] at h
  exact h.trans (add_le_add (hfB m hm) (hgB m hm))

private theorem PolarReadJet.scale {S : Set ℝ} {A : ℝ} {f : ℝ → ℝ}
    (hf : PolarReadJet S A f) (a : ℝ) : PolarReadJet S (|a| * A) (fun r => a * f r) := by
  intro r hr
  obtain ⟨hf,hfB⟩ := hf r hr
  refine ⟨contDiffAt_const.mul hf,fun m hm => ?_⟩
  rw [iteratedDeriv_const_mul_field,abs_mul]
  exact mul_le_mul_of_nonneg_left (hfB m hm) (abs_nonneg _)

private theorem PolarReadJet.mul {S : Set ℝ} {A B : ℝ} {f g : ℝ → ℝ}
    (hf : PolarReadJet S A f) (hg : PolarReadJet S B g) :
    PolarReadJet S (64 * (A * B)) (fun r => f r * g r) := by
  intro r hr
  obtain ⟨hf,hfB⟩ := hf r hr
  obtain ⟨hg,hgB⟩ := hg r hr
  have hA := (abs_nonneg _).trans (hfB 0 (by decide))
  have hB := (abs_nonneg _).trans (hgB 0 (by decide))
  refine ⟨hf.mul hg,fun m hm => ?_⟩
  rw [iteratedDeriv_fun_mul (hf.of_le (by exact_mod_cast hm)) (hg.of_le (by exact_mod_cast hm))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hTerm := mul_le_mul (hfB i (hi'.trans hm)) (hgB (m-i) ((Nat.sub_le _ _).trans hm))
        (abs_nonneg _) hA
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
      exact mul_le_mul_of_nonneg_left hTerm (Nat.cast_nonneg _)
    _ = (2 : ℝ)^m * (A * B) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [show (2 : ℝ)^6 = 64 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
      (mul_nonneg hA hB)

private theorem PolarReadJet.mean {R : ℝ} (hR : 0 < R) (p : ℕ) {A : ℝ} {f : ℝ → ℝ}
    (hf : PolarReadJet (Icc 0 R) A f) :
    PolarReadJet (Icc 0 R) A (seedTraceRadiusMean p f) :=
  flight_radius_mean hR p (fun r hr => (hf r hr).1) (fun r hr => (hf r hr).2)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem flightPolar_coefficient_jets (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    let g (r : ℝ) : Fin 5 → ℝ := ![r,r^2,r*φr D r,r*φu D r,D.k (0,r)]
    ∃ K ≥ (0 : ℝ), ∀ i : Fin 5, PolarReadJet (Icc 0 D.rim) K (fun r => g r i) := by
  intro D g
  have hg (r : ℝ) (hr : r ∈ Icc 0 D.rim) (i : Fin 5) : ContDiffAt ℝ 6 (fun r => g r i) r := by
    obtain ⟨hR,hU,hK,_⟩ := P.evenEnergy_coefficients hχ hz r hr
    have hI : ContDiffAt ℝ 6 (id : ℝ → ℝ) r := contDiffAt_id
    fin_cases i
    · exact hI
    · exact hI.pow 2
    · exact hI.mul (hR.of_le (by simp))
    · exact hI.mul (hU.of_le (by simp))
    · exact hK.of_le (by simp)
  have hBound (w : Fin 5 × Fin 7) : ∃ C : ℝ, ∀ r ∈ Icc 0 D.rim,
      ‖iteratedDeriv (w.2 : ℕ) (fun r => g r w.1) r‖ ≤ C := by
    apply isCompact_Icc.exists_bound_of_continuousOn
    intro r hr
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (w.2 : ℕ)) ℝ).symm.continuous.continuousAt.comp
      ((hg r hr w.1).continuousAt_iteratedFDeriv
        (by exact_mod_cast Nat.le_of_lt_succ w.2.isLt))).continuousWithinAt
  choose C hC using hBound
  obtain ⟨K,hK⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 0 K,le_max_left _ _,fun i r hr => ⟨hg r hr i,fun m hm => ?_⟩⟩
  let w : Fin 5 × Fin 7 := (i,⟨m,Nat.lt_succ_of_le hm⟩)
  rw [← Real.norm_eq_abs]
  exact (hC w r hr).trans ((hK (Set.mem_range_self w)).trans (le_max_right _ _))

private theorem flightPolar_momentum_jets (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∃ A ≥ (0 : ℝ), ∀ (j : ModeIndex), 2 ≤ j.degree →
      ∀ (Y : ℝ → Duo) (L : ℝ), 0 ≤ L →
        (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        (∀ r ∈ Icc 0 D.rim, ∀ i : Fin 2, ∀ m : ℕ, m ≤ 7 →
          |iteratedDeriv m (fun s => Y s i) r| ≤ L) →
        let N (r : ℝ) := (angular j)⁻¹ • seedPolarMomentum D (angular j) Y r
        ∀ i : Fin 2, PolarReadJet (Icc 0 D.rim) (A * L) (fun r => N r i) := by
  intro D
  obtain ⟨K,hK,hG⟩ := flightPolar_coefficient_jets P hχ hz
  obtain ⟨S,hS,hAmplitude⟩ := seedEvenEnergy_compact_bound
    (A := Icc (0 : ℝ) (1/6)) (f := highEnergy_A c) isCompact_Icc
    (by unfold highEnergy_A; exact (Real.continuous_sqrt.comp
      ((continuous_const.sub (continuous_id.const_mul 2)).div_const _)).continuousOn)
  let S₁ := 2*S + 64*K
  let S₂ := 128*K + 64*K*S₁
  let A := 64*K*(S₁+S₂)
  have hS₁ : 0 ≤ S₁ := by dsimp [S₁]; positivity
  have hS₂ : 0 ≤ S₂ := by dsimp [S₂]; positivity
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro j hj Y L hL hY hYd N
  let a := angular j
  let q := a⁻¹
  let F₁ := seedPolarFirstForce D a Y
  let F₂ := seedPolarSecondForce D a Y
  let E₁ (r : ℝ) := q * F₁ r
  let E₂ (r : ℝ) := q * F₂ r
  let J₁ := seedTraceRadiusMean 1 E₁
  let J₂ := seedTraceRadiusMean 0 E₂
  have ha := highEnergy_a j hj
  have ha₀ : a ≠ 0 := by linarith
  have hq := highEnergy_q j hj
  have hqA : q * a = 1 := inv_mul_cancel₀ ha₀
  have hqL : ‖q‖ ≤ 1 := by rw [Real.norm_of_nonneg hq.1]; linarith only [hq.2]
  have hFirst (r : ℝ) : E₁ r = 2*highEnergy_A c q * deriv Y r 0 + (r*φr D r) * deriv Y r 1 := by
    change q*(2*polarA c a * deriv Y r 0 + a*r*φr D r*deriv Y r 1) = _
    rw [highEnergy_A_scale (c := c) ha,show q*(2*(a*highEnergy_A c q)*deriv Y r 0 +
      a*r*φr D r*deriv Y r 1) = (q*a)*(2*highEnergy_A c q*deriv Y r 0 +
      r*φr D r*deriv Y r 1) by ring,hqA,one_mul]
  have hCore (r : ℝ) : q * seedPolarFirstCore D a Y r = J₁ r :=
    highEnergy_mean_const_mul 1 q r F₁
  have hSecond (r : ℝ) : E₂ r = 2*(r*φu D r) * (q*deriv Y r 1) - D.k (0,r)*J₁ r := by
    change q*(2*r*φu D r*deriv Y r 1 - D.k (0,r)*seedPolarFirstCore D a Y r) = _
    rw [← hCore]
    ring
  have hD (i : Fin 2) : PolarReadJet (Icc 0 D.rim) L (fun r => deriv Y r i) := by
    intro r hr
    have hSmooth : ContDiffAt ℝ 6 (fun t => deriv Y t i) r :=
      contDiffAt_pi.mp
        (((hY r hr 7).fderiv_right (m := 6) (by norm_num)).clm_apply
          (contDiffAt_const (c := (1 : ℝ)))) i
    refine ⟨hSmooth,fun m hm => ?_⟩
    have hNear : (fun t => deriv Y t i) =ᶠ[𝓝 r] deriv (fun t => Y t i) :=
      ((hY r hr 1).eventually (by norm_num)).mono fun t ht =>
        ((hasDerivAt_pi.mp ht.differentiableAt_one.hasDerivAt) i).deriv.symm
    rw [hNear.iteratedDeriv_eq m,← iteratedDeriv_succ']
    exact hYd r hr i (m+1) (by omega)
  have hE₁ : PolarReadJet (Icc 0 D.rim) (S₁*L) E₁ := by
    rw [funext hFirst]
    have hLeft := (hD 0).scale (2*highEnergy_A c q)
    have hRight := (hG 2).mul (hD 1)
    refine (hLeft.add hRight).mono_bound ?_
    have hAq : |highEnergy_A c q| ≤ S := by simpa only [Real.norm_eq_abs] using hAmplitude q hq
    rw [abs_mul,show |(2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ (2*S)*L + 64*(K*L) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAq (by norm_num)) hL) le_rfl
      _ = _ := by dsimp [S₁]; ring
  have hJ₁ : PolarReadJet (Icc 0 D.rim) (S₁*L) J₁ := hE₁.mean P.rim_pos 1
  have hE₂ : PolarReadJet (Icc 0 D.rim) (S₂*L) E₂ := by
    rw [funext hSecond]
    have hScaled : PolarReadJet (Icc 0 D.rim) L (fun r => q*deriv Y r 1) :=
      ((hD 1).scale q).mono_bound (by
        simpa only [Real.norm_eq_abs,one_mul] using mul_le_mul_of_nonneg_right hqL hL)
    have hLeft := ((hG 3).scale 2).mul hScaled
    have hRight := (hG 4).mul hJ₁
    refine (hLeft.sub hRight).mono_bound ?_
    rw [show |(2:ℝ)| = 2 by norm_num]
    dsimp [S₂]
    ring_nf
    exact le_rfl
  have hJ₂ : PolarReadJet (Icc 0 D.rim) (S₂*L) J₂ := hE₂.mean P.rim_pos 0
  have hCoords : N = fun r => ![r^2*J₁ r,r*J₂ r] := by
    funext r
    ext i
    fin_cases i
    · change q*(r^2*seedPolarFirstCore D a Y r) = r^2*J₁ r
      rw [← hCore]
      ring
    · change q*(r*seedTraceRadiusMean 0 F₂ r) = r*J₂ r
      dsimp only [J₂,E₂]
      rw [← highEnergy_mean_const_mul]
      ring
  rw [hCoords]
  intro i
  fin_cases i
  · refine ((hG 1).mul hJ₁).mono_bound ?_
    dsimp [A]
    rw [show 64*(K*(S₁*L)) = 64*K*S₁*L by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS₂) (by positivity)) hL
  · refine ((hG 0).mul hJ₂).mono_bound ?_
    dsimp [A]
    rw [show 64*(K*(S₂*L)) = 64*K*S₂*L by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS₁) (by positivity)) hL

/-- The physical high-mode polar read has six uniformly bounded closed-radius derivatives. -/
theorem flight_polar_read {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∃ C ≥ (0:ℝ), ∀ j, 2 ≤ j.degree →
      ∀ (Y : ℝ → Duo) (L : ℝ), 0 ≤ L →
        (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        (∀ r ∈ Icc 0 D.rim, ∀ i : Fin 2, ∀ m : ℕ, m ≤ 7 →
          |iteratedDeriv m (fun s => Y s i) r| ≤ L) →
        ∃ F : ℝ → ℝ, EqOn F (fun r => (Y r - (polarB D (angular j) r).mulVec
          (((polarM D (angular j) r)⁻¹).mulVec (seedPolarMomentum D (angular j) Y r)))
            (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar) (Ioc 0 D.rim) ∧
          ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 6 F r ∧
            ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m F r| ≤ C*L := by
  intro D hD
  obtain ⟨A,hA,hMomentum⟩ := flightPolar_momentum_jets P hχ hz
  obtain ⟨J,hJ,hCorrection⟩ := flight_polar_correction P hχ hz hD
  let σ := (Real.sqrt c.hbar)⁻¹
  let C := |σ| * (1 + 128*(J*A))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro j hj Y L hL hY hYd
  obtain ⟨G,hG,hEq⟩ := hCorrection j hj
  let a := angular j
  let N (r : ℝ) := a⁻¹ • seedPolarMomentum D a Y r
  let i : Fin 2 := if j.type = .polar then 0 else 1
  let F (r : ℝ) := (Y r - (G r).mulVec (N r)) i / Real.sqrt c.hbar
  refine ⟨F,?_,?_⟩
  · intro r hr
    change F r = (Y r - (polarB D a r).mulVec (((polarM D a r)⁻¹).mulVec
      (seedPolarMomentum D a Y r))) i / Real.sqrt c.hbar
    unfold F
    have hEq' : polarB D a r * (polarM D a r)⁻¹ = a⁻¹ • G r := hEq hr
    rw [Matrix.mulVec_mulVec,hEq',Matrix.smul_mulVec,← Matrix.mulVec_smul]
  · have hY' : PolarReadJet (Icc 0 D.rim) L (fun r => Y r i) :=
      fun r hr => ⟨contDiffAt_pi.mp (hY r hr 6) i,fun m hm => hYd r hr i m (by omega)⟩
    have hG' (k : Fin 2) : PolarReadJet (Icc 0 D.rim) J (fun r => G r i k) :=
      fun r hr => hG r hr i k
    have hN (k : Fin 2) : PolarReadJet (Icc 0 D.rim) (A*L) (fun r => N r k) :=
      hMomentum j hj Y L hL hY hYd k
    have hCorr := ((hG' 0).mul (hN 0)).add ((hG' 1).mul (hN 1))
    have hRead := (hY'.sub hCorr).scale σ
    have hCoeff : |σ| * (L+(64*(J*(A*L))+64*(J*(A*L)))) = C*L := by
      dsimp [C]
      ring
    rw [hCoeff] at hRead
    simpa only [PolarReadJet,F,σ,div_eq_inv_mul,Pi.sub_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two] using hRead

end QG.Scalar.Fields
