import QG.Scalar.Scattering.Radial.CollisionSupportTransfer
import QG.Scalar.Scattering.DatedPackets.DatedLegFloor
import QG.Scalar.Scattering.Clustering.FastConversionCut
import QG.Scalar.Scattering.Clustering.FastConversionSpecies
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
import QG.Scalar.Scattering.Radial.SoftRadialSource
import QG.Scalar.Scattering.PhaseSpace.SpectatorWeights

/-! The high-leg and low-leg projections force a small invariant mass in each active pair entry. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel hiding transform
open Canonical LogMass

open private spectator_of_wave_support from QG.Scalar.Scattering.Radial.CollisionSupportTransfer
open private floor_wave from QG.Scalar.Scattering.DatedPackets.DatedLegFloor
open private conversion_spectator_energy_support from QG.Scalar.Scattering.Clustering.FastConversionCut
open private fastConversion_transform_congr from QG.Scalar.Scattering.Clustering.FastConversionSpecies
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

variable {c : Constants} {x : Realized c}

private theorem softMarkCut_pair_sq {q : Shell 2} {L E : ℝ}
    (hL : 0 ≤ L) (hE : (total q).1 ≤ E) (hl : ∃ i, ‖q i‖ ≤ L) :
    invariantMass (total q)^2 ≤ 4 * (L * E) := by
  have hmass : invariantMass (total q)^2 ≤ 4 * (‖q 0‖ * ‖q 1‖) := by
    rw [total, Fin.sum_univ_two]
    exact null_pair_mass_sq_le_energy _ _
  obtain ⟨i, hi⟩ := hl
  refine hmass.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  fin_cases i
  · exact mul_le_mul hi ((shell_leg_norm_le_total q 1).trans hE) (norm_nonneg _) hL
  · rw [mul_comm ‖q 0‖]
    exact mul_le_mul hi ((shell_leg_norm_le_total q 0).trans hE) (norm_nonneg _) hL

private theorem softMarkCut_active_leg {n : ℕ} {k : Shell n} {q : Shell 2} {R : ℝ}
    (hk : ∀ j, R < ‖k j‖) (h : ∃ j, ‖Fin.append (c.hbar⁻¹ • q) k j‖ ≤ R) :
    ∃ i, ‖q i‖ ≤ c.hbar * R := by
  obtain ⟨j, hj⟩ := h
  refine Fin.addCases (motive := fun j => ‖Fin.append (c.hbar⁻¹ • q) k j‖ ≤ R →
    ∃ i, ‖q i‖ ≤ c.hbar * R) (fun i hi => ⟨i, ?_⟩) (fun i hi => ?_) j hj
  · rw [Fin.append_left, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le),
      ← div_eq_inv_mul] at hi
    rw [mul_comm c.hbar R]
    exact (div_le_iff₀ c.quantum).mp hi
  · rw [Fin.append_right] at hi
    exact ((not_le_of_gt (hk i)) hi).elim

private theorem softMarkCut_transform_zero (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) :
    transform ϑ (some w) (0 : Sector 2) = 0 := by
  funext q i
  change transform ϑ (some w) (0 : Sector 2) q i = 0
  by_contra h
  obtain ⟨p, j, hp, _, _⟩ := softRadialSource ϑ hw h
  exact hp rfl

private theorem softMarkCut_transform_bound (ϑ : Cutoff) {w B D : ℝ}
    (hw : 0 < w ∧ w ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hm : (Real.exp 1)^2 * B ≤ D^2) {V : Sector 2} (hOrd : Ordered (cartesian c V))
    (hV : ∀ᵐ q ∂volume, V q ≠ 0 → invariantMass (total q)^2 ≤ B) :
    (∀ᵐ q ∂volume, V q ≠ 0 → invariantMass (total q) ≤ D) ∧
      ∀ᵐ q ∂volume, transform ϑ (some w) V q ≠ 0 → invariantMass (total q) ≤ D := by
  let A := {q : Shell 2 | invariantMass (total q)^2 ≤ B}
  let V' := A.indicator V
  have hEq : V =ᵐ[volume] V' := hV.mono fun q hq => by
    by_cases hqA : q ∈ A
    · exact (indicator_of_mem hqA _).symm
    · rw [show V' q = 0 from indicator_of_notMem hqA _]
      exact not_ne_iff.mp (mt hq hqA)
  have hTEq := fastConversion_transform_congr ϑ (w := some w) hw hOrd hEq
  have hInflation : B ≤ (Real.exp 1)^2 * B :=
    le_mul_of_one_le_left hB (one_le_pow₀ (Real.one_le_exp zero_le_one))
  constructor
  · exact hV.mono fun _ hq hne => le_of_sq_le_sq ((hq hne).trans (hInflation.trans hm)) hD
  · filter_upwards [hTEq] with q hq hne
    have hne' : transform ϑ (some w) V' q ≠ 0 := hq ▸ hne
    obtain ⟨i, hi⟩ : ∃ i, transform ϑ (some w) V' q i ≠ 0 := by
      by_contra! h
      exact hne' (funext h)
    obtain ⟨z, j, hz, _, hReach⟩ := softRadialSource ϑ hw.1 hi
    have hzA : z ∈ A := by
      by_contra hz'
      exact hz (by simp only [V', indicator_of_notMem hz', Pi.zero_apply])
    have hlog := (le_abs_self (Real.log (invariantMass (total q) / invariantMass (total z)))).trans
      (hReach.2.2.2.2.trans hw.2)
    have hRatio : invariantMass (total q) / invariantMass (total z) ≤ Real.exp 1 := by
      rw [← Real.exp_log (div_pos hReach.1.2 hReach.2.1.2)]
      exact Real.exp_le_exp.mpr hlog
    have hMass := (div_le_iff₀ hReach.2.1.2).mp hRatio
    apply le_of_sq_le_sq _ hD
    calc
      _ ≤ (Real.exp 1 * invariantMass (total z))^2 :=
        pow_le_pow_left₀ hReach.1.2.le hMass _
      _ = (Real.exp 1)^2 * invariantMass (total z)^2 := by rw [mul_pow]
      _ ≤ (Real.exp 1)^2 * B := mul_le_mul_of_nonneg_left hzA (sq_nonneg _)
      _ ≤ D^2 := hm

private theorem softMarkCut_entry (p : Packets x) (K : KernelRS 2 2) (D : ℝ) (U V : Sector 2)
    (h : ∀ᵐ z ∂p.measure 2 2, D < invariantMass (total z.1) → U z.1 = 0 ∨ V z.2 = 0) :
    RadialForms.entry p K U V =
      RadialForms.entry p (fun q l i j => if invariantMass (total q) ≤ D then K q l i j else 0)
        U V := by
  apply integral_congr_ae
  filter_upwards [h] with z hz
  by_cases hq : invariantMass (total z.1) ≤ D
  · simp only [contraction, ite_eq_left hq]
  · rcases hz (lt_of_not_ge hq) with hU | hV
    · simp [contraction, hU]
    · simp [contraction, hV]

/-- With high legs on the input and a low leg on the output, each nonzero
active pair either has the low leg or is within the fixed log-mass width
of such a pair. This gives a common cutoff for both radial orders. -/
theorem softMark_mass_cut (p : Packets x) (ϑ : LogMass.Cutoff) {w : ℝ}
    (hw : 0 < w ∧ w ≤ 1) (n : ℕ) (K : KernelRS 2 2) {S : Boson.Sectors x.H}
    (hF : x.F = S.fock c.hbar) {R E D : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hm : (Real.exp 1)^2 * (4 * (c.hbar * R * E)) ≤ D^2) {u v : x.H.E}
    (hv : boundedEnergy x E v) (huR : datedLegFloor S R u = u)
    (hvR : datedLegFloor S R v = 0) :
    RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n u v =
      RadialForms.lifted x (RadialForms.active p ϑ (some w)
        (fun q l i j => if invariantMass (total q) ≤ D then K q l i j else 0)) n u v := by
  have hWave : x.F.wave = S.wave := by rw [hF]; rfl
  let P (m : ℕ) := {k : Shell m | ∀ i, R < ‖k i‖}
  let Q (m : ℕ) := {k : Shell m | ∃ i, ‖k i‖ ≤ R}
  have hP : CollisionWaveSupported x P u := by
    rw [CollisionWaveSupported, hWave]
    exact datedLegFloor_iff.mp huR
  have hQ : CollisionWaveSupported x Q v := by
    rw [CollisionWaveSupported, hWave]
    intro m
    filter_upwards [floor_wave S R m v, Fields.wave_zero S m] with k hk hz hne
    have hNot : ¬ ∀ i, R < ‖k i‖ := by
      intro h
      rw [hvR, hz, ite_eq_left h, Pi.zero_apply] at hk
      exact hne hk.symm
    obtain ⟨i, hi⟩ := not_forall.mp hNot
    exact ⟨i, le_of_not_gt hi⟩
  have hLaw := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hLeft, hRight⟩ := ae_shell_projections hLaw (local_marginals hLaw)
  unfold RadialForms.lifted
  apply congrArg (fun z : ℂ => (RadialForms.coefficient 2 2 n : ℂ) * z)
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  filter_upwards [spectator_of_wave_support hP 2 n a, spectator_of_wave_support hQ 2 n a,
    conversion_spectator_energy_support v hv a, spectator_cartesian_ordered 2 n u a,
    spectator_cartesian_ordered 2 n v a] with k hUS hVS hEnergy hOrdU hOrdV
  let U := spectator (r := 2) x u k a
  let V := spectator (r := 2) x v k a
  let T := transform ϑ (some w) (n := 2)
  have hPair :
      (∀ᵐ z ∂p.measure 2 2, D < invariantMass (total z.1) → U z.1 = 0 ∨ T V z.2 = 0) ∧
      (∀ᵐ z ∂p.measure 2 2, D < invariantMass (total z.1) → T U z.1 = 0 ∨ V z.2 = 0) := by
    by_cases hk : ∀ i, R < ‖k i‖
    · have hMass : ∀ᵐ q ∂volume, V q ≠ 0 → invariantMass (total q)^2 ≤ 4 * (c.hbar * R * E) := by
        filter_upwards [hVS, hEnergy] with q hq hEq hn
        have hSmall := softMarkCut_active_leg hk (hq hn)
        exact softMarkCut_pair_sq (mul_nonneg c.quantum.le hR)
          (le_of_not_gt (fun hgt => hn (hEq hgt))) hSmall
      obtain ⟨hRaw, hRad⟩ := softMarkCut_transform_bound ϑ hw (by positivity [c.quantum])
        hD hm hOrdV hMass
      constructor
      · filter_upwards [hLaw.1, hRight.ae hRad] with z hz hV hD'
        have he := congrArg (fun P : Four => invariantMass P) hz.2.2
        exact Or.inr (not_ne_iff.mp (fun hne => (not_le_of_gt (he ▸ hD')) (hV hne)))
      · filter_upwards [hLaw.1, hRight.ae hRaw] with z hz hV hD'
        have he := congrArg (fun P : Four => invariantMass P) hz.2.2
        exact Or.inr (not_ne_iff.mp (fun hne => (not_le_of_gt (he ▸ hD')) (hV hne)))
    · have hZero : U =ᵐ[volume] 0 := hUS.mono fun q hq => by
        change U q = 0
        by_contra hne
        apply hk
        intro i
        have hq' : ∀ j, R < ‖Fin.append (c.hbar⁻¹ • q) k j‖ := hq hne
        simpa only [Fin.append_right] using hq' (Fin.natAdd 2 i)
      have hTZero : T U =ᵐ[volume] 0 := by
        simpa only [softMarkCut_transform_zero ϑ hw.1] using
          fastConversion_transform_congr ϑ (w := some w) hw hOrdU hZero
      constructor
      · exact (hLeft.ae hZero).mono fun _ hz _ => Or.inl hz
      · exact (hLeft.ae hTZero).mono fun _ hz _ => Or.inl hz
  change RadialForms.active p ϑ (some w) K U V = _
  unfold RadialForms.active
  rw [softMarkCut_entry p K D U (T V) hPair.1, softMarkCut_entry p K D (T U) V hPair.2]

end QG.Scalar.Scattering
