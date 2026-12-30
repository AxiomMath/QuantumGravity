import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkRegular
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCoeff
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorTransport

/-! Transport the original mark's regular set at the fixed limiting total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private spectatorActiveShell_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry
open private continuousAt_shellAt_invariantMass from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic

local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

theorem ae_originalMarkRegular_shellAt (a : Fin 3) (n : ℕ) {Q : Four} (hQ : Q ∈ futureCone) :
    ∀ᵐ z ∂μ[n], originalMarkRegular a
      (shellAt (spectatorActiveShell 0 n z.1) (invariantMass Q) Q,
        shellAt (spectatorActiveShell 1 n z.2) (invariantMass Q) Q) := by
  let e := (fixedTotalShellEquiv (0+n) Q hQ).prodCongr (fixedTotalShellEquiv (1+n) Q hQ)
  have hmass : ENNReal.ofReal (invariantMass Q ^ (2*(0+1+n))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (invariantMass_pos_of_future Q hQ) _)).ne'
  have h := ae_fixedTotalSpectatorMeasure_originalMarkRegular a n Q
  rw [fixedTotalSpectatorMeasure_shellEquiv 0 1 n Q hQ, Measure.ae_ennreal_smul_measure_iff hmass] at h
  have h' := ae_of_ae_map e.measurable.aemeasurable h
  filter_upwards [h'] with z hz
  change originalMarkRegular a (spectatorActiveShell 0 n (fixedTotalShellEquiv (0+n) Q hQ z.1),
    spectatorActiveShell 1 n (fixedTotalShellEquiv (1+n) Q hQ z.2)) at hz
  simpa only [fixedTotalShellEquiv_apply, spectatorActiveShell_shellAt] using hz

theorem ae_continuousAt_fixedTotalOriginalMarkCoeff (A : CollisionData) (c : Constants)
    (a : Fin 3) (d e : Axis) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) {Q : Four} (hQ : Q ∈ futureCone) :
    ∀ᵐ z ∂μ[n], ContinuousAt (fun R =>
      fixedTotalMarkedCoeff (fun pq => (originalMark A c pq.1 pq.2 a d e : ℂ))
        n i j k l r R z) Q := by
  filter_upwards [ae_originalMarkRegular_shellAt a n hQ,
    (fixedTotalSpectatorMeasure_fst_quasi 0 1 n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (0+n) (1,0)),
    (fixedTotalSpectatorMeasure_snd_quasi 0 1 n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (1+n) (1,0))] with z hz hz₁ hz₂
  let p (R : Four) := shellAt (spectatorActiveShell 0 n z.1) (invariantMass R) R
  let q (R : Four) := shellAt (spectatorActiveShell 1 n z.2) (invariantMass R) R
  obtain ⟨hT,hR,hp,hk,hq,hin,hout⟩ := hz
  have horig := continuousAt_originalMark_of_softGaps A c p q
    (continuousAt_shellAt_invariantMass _ hQ) (continuousAt_shellAt_invariantMass _ hQ)
    a d e hT hR hp hk hq (by
      dsimp only
      intro v hv
      rcases hv with rfl | rfl
      · exact hin
      · exact hout)
  have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  exact (((Complex.continuous_ofReal.continuousAt.comp hm.continuousAt).mul
    (Complex.continuous_conj.continuousAt.comp (continuousAt_fixedTotalSpinCoeff hQ hz₂ r _))).mul
    (Complex.continuous_ofReal.continuousAt.comp horig)).mul
    (continuousAt_fixedTotalSpinCoeff hQ hz₁ l _)

theorem fixedTotalOriginalMark_softBound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (a : Fin 3) (d e : Axis) :
    FixedTotalMarkedSoftBound (fun pq => (originalMark A c pq.1 pq.2 a d e : ℂ)) a := by
  intro L hL
  obtain ⟨B,hB,h⟩ := exists_originalMark_shellAt_softEnvelope A c hA L hL
  refine ⟨B,hB,fun p q hp he hm hq P hP hLP => ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h p q a d e hp he hm (hq _) P hP hLP

end QG.Scalar.Scattering
