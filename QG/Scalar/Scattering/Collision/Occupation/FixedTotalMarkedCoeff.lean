import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSoftEnvelope
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff

/-! Transported marked coefficients on the common shared-spectator measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private spectatorActiveEnergy_le from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff

local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

/-- A soft envelope uniform in the transporting mass above any positive lower bound. -/
def FixedTotalMarkedSoftBound (K : Shell 2 × Shell 3 → ℂ) (a : Fin 3) : Prop :=
  ∀ L > 0, ∃ B ≥ (0 : ℝ), ∀ (p : Shell 2) (q : Shell 3),
    total p ∈ futureCone → total p = total q → invariantMass (total p) ≤ 1 →
    (∀ j, q j ≠ 0) →
    ∀ P ∈ futureCone, L ≤ invariantMass P →
    ‖K (shellAt p (invariantMass P) P, shellAt q (invariantMass P) P)‖ ≤
      B * fixedTotalMarkedSoftEnvelope a (p,q)

theorem fixedTotalAddedMarkSlot_softBound (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    FixedTotalMarkedSoftBound (fun pq => addedMarkSlot A c pq.1 pq.2 a i j) a := by
  intro L hL
  obtain ⟨B,hB,h⟩ := exists_addedMarkSlot_shellAt_softEnvelope c L hL
  exact ⟨B,hB,fun p q hp he hm _ P hP hLP => h A hA p q a i j hp he hm P hP hLP⟩

def fixedTotalMarkedCoeff (K : Shell 2 × Shell 3 → ℂ) (n : ℕ)
    (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n)))
    (P : Four) (z : SpectatorShells 0 1 n) : ℂ :=
  (invariantMass P : ℂ) *
    conj (fixedTotalSpinCoeff P z.2 r (appendSpins 1 n j k)) *
    K (shellAt (spectatorActiveShell 0 n z.1) (invariantMass P) P,
      shellAt (spectatorActiveShell 1 n z.2) (invariantMass P) P) *
    fixedTotalSpinCoeff P z.1 l (appendSpins 0 n i k)

theorem measurable_fixedTotalMarkedCoeff {K : Shell 2 × Shell 3 → ℂ}
    (hK : Measurable K) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) {P : Four} (hP : P ∈ futureCone) :
    Measurable (fixedTotalMarkedCoeff K n i j k l r P) := by
  have h₁ := (measurable_fixedTotalSpinCoeff hP l (appendSpins 0 n i k)).comp
    (measurable_fst : Measurable (Prod.fst : SpectatorShells 0 1 n → _))
  have h₂ := (measurable_fixedTotalSpinCoeff hP r (appendSpins 1 n j k)).comp
    (measurable_snd : Measurable (Prod.snd : SpectatorShells 0 1 n → _))
  have hp := ((measurable_shellAt_fixed (invariantMass P) P).comp
    (measurable_spectatorActiveShell 0 n)).comp
    (measurable_fst : Measurable (Prod.fst : SpectatorShells 0 1 n → _))
  have hq := ((measurable_shellAt_fixed (invariantMass P) P).comp
    (measurable_spectatorActiveShell 1 n)).comp
    (measurable_snd : Measurable (Prod.snd : SpectatorShells 0 1 n → _))
  exact ((measurable_const.mul (Complex.continuous_conj.measurable.comp h₂)).mul
    (hK.comp (hp.prodMk hq))).mul h₁

theorem ae_continuousAt_fixedTotalAddedMarkCoeff (A : CollisionData) (c : Constants)
    (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) :
    ∀ᵐ z ∂μ[n], ∀ P ∈ futureCone, ContinuousAt (fun Q =>
      fixedTotalMarkedCoeff (fun pq => addedMarkSlot A c pq.1 pq.2 a i j) n i j k l r Q z) P := by
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 1 n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total 0 1 n (1,0),
    (fixedTotalSpectatorMeasure_fst_quasi 0 1 n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (0+n) (1,0)),
    (fixedTotalSpectatorMeasure_snd_quasi 0 1 n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (1+n) (1,0))] with z hz hcon hz₁ hz₂
  intro P hP
  have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  exact (((Complex.continuous_ofReal.continuousAt.comp hm.continuousAt).mul
    (Complex.continuous_conj.continuousAt.comp (continuousAt_fixedTotalSpinCoeff hP hz₂ r _))).mul
    (continuousAt_addedMarkSlot_shellAt A c hz hcon a i j hP)).mul
    (continuousAt_fixedTotalSpinCoeff hP hz₁ l _)

theorem ae_fixedTotalMarkedCoeff_bound {K : Shell 2 × Shell 3 → ℂ}
    (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) {B L U : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ (p : Shell 2) (q : Shell 3), total p ∈ futureCone → total p = total q →
      invariantMass (total p) ≤ 1 → (∀ j, q j ≠ 0) →
      ∀ P ∈ futureCone, L ≤ invariantMass P → invariantMass P ≤ U →
      ‖K (shellAt p (invariantMass P) P, shellAt q (invariantMass P) P)‖ ≤
        B * fixedTotalMarkedSoftEnvelope a (p,q)) :
    ∀ᵐ z ∂μ[n], ∀ P ∈ futureCone, L ≤ invariantMass P → invariantMass P ≤ U →
      ‖fixedTotalMarkedCoeff K n i j k l r P z‖ ≤ U * B * fixedTotalMarkedSoftEnvelope a
        (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2) := by
  have hlegs (b n : ℕ) (v : Shell (2+(b+n))) (hv : ∀ j, v j ≠ 0) :
      ∀ j, spectatorActiveShell b n v j ≠ 0 := by
    induction n with
    | zero => exact hv
    | succ n ih => exact ih (Fin.init v) (fun j => hv j.castSucc)
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 1 n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total 0 1 n (1,0),
    ae_fixedTotalSpectatorMeasure_total 0 1 n (1,0),
    (fixedTotalSpectatorMeasure_fst_quasi 0 1 n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (0+n) (1,0)),
    (fixedTotalSpectatorMeasure_snd_quasi 0 1 n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (1+n) (1,0))] with z hz hcon htotal hz₁ hz₂
  intro P hP hL hU
  have hm : invariantMass (total (spectatorActiveShell 0 n z.1)) ≤ 1 :=
    (invariantMass_le_lab_energy hz).trans
      ((spectatorActiveEnergy_le 0 n z.1).trans_eq (congrArg Prod.fst htotal.1))
  have h := hpoint _ _ hz hcon hm (hlegs 1 n z.2 hz₂) P hP hL hU
  have hP₀ := invariantMass_pos_of_future P hP
  simp only [fixedTotalMarkedCoeff, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg hP₀.le]
  calc
    _ ≤ U * 1 * (B * fixedTotalMarkedSoftEnvelope a
          (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)) * 1 := by
      have hE := nonneg_fixedTotalMarkedSoftEnvelope a
        (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)
      have hU₀ := hP₀.le.trans hU
      have hr := mul_le_mul hU (norm_fixedTotalSpinCoeff_le_one hP hz₂ r (appendSpins 1 n j k))
        (norm_nonneg _) hU₀
      have hpr := mul_le_mul hr h (norm_nonneg _) (mul_nonneg hU₀ zero_le_one)
      exact mul_le_mul hpr (norm_fixedTotalSpinCoeff_le_one hP hz₁ l (appendSpins 0 n i k))
        (norm_nonneg _) (mul_nonneg (mul_nonneg hU₀ zero_le_one) (mul_nonneg hB hE))
    _ = _ := by ring

end QG.Scalar.Scattering
