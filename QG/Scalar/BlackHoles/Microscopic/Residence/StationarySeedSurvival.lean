import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySeedResidence
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEarlyCutoff
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLiteralSeedBudget

/-! The earlier first-hit effect is read in the same invariant
logical entrance as the original first-zero loss. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace StationaryFirstZeroSelection
open private prefixCoefficient installTuple_mix from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private coefficient_of_matchingMixers from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroSelection
open private Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private strictUpperOp strictUpperOp_apply jointInitial from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer
open private quadratic_complex_smul from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySeedResidence

variable {s : IdleLaw.Setting} {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {d : Mesh s} {initial n : ℕ} (root : UpperLevel (d := d) initial)
  {L : Canonical.BH.IdleLaw.Frames s n (dimension d root.val)} {D : PartnerFrame.Data s L.μ}
  {P : PartnerPorts.Data x H F d D} {W : PartnerSplit.Data P} {S : QG.Canonical.BH.OldSource.Sections x L}
  (admission : PartnerEntry.Admission W S)
  (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d) (z : MixerTuple (LevelDimension (d := d) (initial := initial)))
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  {G' : StationaryContactData d}
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0))

/-- The ordinary survival effect pays the literal coherent seed
at every visit, frame and sign with the exact factor (1/4). -/
theorem literalSeed_strictUpper_norm_sq_of_matchingMixers
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    (hmix : ∀ m : UpperLevel (d := d) initial, G'.mix m.val = (z m).val)
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g) (v : (Dits n).E) (N : ℕ) :
    let u := WithLp.ofLp (L.enter ((admission.rotate g a).symm v))
    ‖strictUpper G' A K E hmargin decay
        (PartnerEntry.seed admission (data G' A K E hmargin decay) g a v) N‖ ^ 2 =
      (1/4 : ℝ) * (dotProduct (star u) (survivalEffect A root (F := F) G E N z *ᵥ u)).re := by
  let u := WithLp.ofLp (L.enter ((admission.rotate g a).symm v))
  let b := seedCoefficients root admission g a v
  let w := jointInitial (x := x) root b
  change _ = (1/4 : ℝ) * (dotProduct (star u) (survivalEffect A root (F := F) G E N z *ᵥ u)).re
  rw [seed_eq_placedInitial root admission G' A K E hmargin decay g a v]
  change ‖strictUpper G' A K E hmargin decay ((1/2 : ℂ) • w) N‖ ^ 2 = _
  rw [← strictUpperOp_apply, map_smul, norm_smul, mul_pow, strictUpperOp_apply]
  norm_num only [norm_div, norm_one, Complex.norm_two]
  rw [jointInitial_strictUpper_norm_sq G' A K E hmargin decay root hsep hroot]
  congr 1
  have hcoeff (v : Fin (dimension d root.val) → ℂ) (p : (upperTree A root).Node N) :
      prefixCoefficient A root (F := F) G' E v N p =
        prefixCoefficient A root (F := F) (installTuple G z) E v N p := by
    rw [coefficient_of_matchingMixers A root G E G' z hmix,
      coefficient_of_matchingMixers A root G E (installTuple G z) z (installTuple_mix G z)]
  simp_rw [hcoeff, ← survivalEffect_quadratic A root G E N z]
  have hcoef (j : D.Index) : b j = D.partner L.χ g a j • u := by
    funext i
    change u i * D.partner L.χ g a j = D.partner L.χ g a j * u i
    exact mul_comm _ _
  simp_rw [hcoef, quadratic_complex_smul]
  rw [← Finset.sum_mul, seed_partner_norm_sq L D a hg, one_mul]

/-- The strict Born mass on the installation directly formed from
the original tuple has the same quarter factor. -/
theorem literalSeed_strictUpper_norm_sq
    (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates (installTuple G z) A F) m ^ n‖) atTop (𝓝 0))
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g) (v : (Dits n).E) (N : ℕ) :
    let u := WithLp.ofLp (L.enter ((admission.rotate g a).symm v))
    ‖strictUpper (installTuple G z) A K E hmargin decay
        (PartnerEntry.seed admission (data (installTuple G z) A K E hmargin decay) g a v) N‖ ^ 2 =
      (1/4 : ℝ) * (dotProduct (star u) (survivalEffect A root (F := F) G E N z *ᵥ u)).re :=
  literalSeed_strictUpper_norm_sq_of_matchingMixers root admission G A K E z hmargin decay
    hsep hroot (installTuple_mix G z) a hg v N

omit z in
/-- A passing first-hit test on an invariant occupied half-net
bounds the original coherent survivor uniformly in the angular
frame, both signs and every input of norm at most one. -/
theorem literalSeed_strictUpper_le_of_occupiedMenu
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {V : Hilbert} (enter : Iso V (Dits n)) {Q : Finset V.E} (hQ : Q.Nonempty)
    (hnet : ∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2)
    (N : ℕ) (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)
    (z : MixerTuple (fun j : J => dimension d j.val)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t : ℝ} (ht : 0 ≤ t)
    (hpass : letI : Nonempty Q := hQ.to_subtype
      survivalMenuError A root (F := F) G E N J hJ (fun i : Q => L.enter (enter i)) z ≤ t)
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hInvariant : ∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter)
    (v : V.E) (hv : ‖v‖ ≤ 1) :
    ‖strictUpper G' A K E hmargin decay
      (PartnerEntry.seed admission (data G' A K E hmargin decay) g a (enter v)) (N + 1)‖ ^ 2 ≤ t := by
  let w := restrictMenuTuple J hJ z
  rw [literalSeed_strictUpper_norm_sq_of_matchingMixers root admission G A K E w hmargin decay
    hsep hroot (fun m => hmix ⟨m.val, hJ m⟩) a hg]
  obtain ⟨u, hu⟩ := hInvariant v
  have hun : ‖u‖ ≤ 1 := by
    rw [← enter.norm_map u, hu, (admission.rotate g a).symm.norm_map, enter.norm_map]
    exact hv
  rw [← hu]
  let _ : Nonempty Q := hQ.to_subtype
  have hquad := occupiedQuadratic_le_of_halfNet (L.enter.comp enter)
    (survivalEffect A root (F := F) G E (N + 1) w)
    (survivalEffect_pos A root (F := F) G E (N + 1) w)
    hnet ht (fun i hi => survivalEffect_le_of_menuError A root G E N J hJ
      (fun i : Q => L.enter (enter i)) z hpass ⟨i, hi⟩) u
  have h := hquad.trans (mul_le_of_le_one_right (by positivity : 0 ≤ 4*t)
    (pow_le_one₀ (norm_nonneg _) hun))
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by ring)

end QG.Scalar.Microscopic.StationaryExterior
