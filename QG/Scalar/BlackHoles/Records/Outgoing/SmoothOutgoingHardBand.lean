import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardCenter

/-! Support and the phase of the centered eight-scalar packet on the
hard band of the canonical unshifted row. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped BigOperators Classical

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Scalar.Binding QG.Boson QG.Recognition
open QG.Canonical.BindingRanges (scale)
open PressureFillingEnergyFilter (bodyEnergy bodyEnergy_shell)
open QG.Canonical.BodyPlacement (RotationSinglet)
open HousingHaar (shell frequency_shell)
open BindingInternalRotation (spatial)
open private HousingHaar.scalar_rest_fixed from QG.Scalar.BlackHoles.Records.Outgoing.HousingHaarPacket
open private bodyFrequency_smul from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private outgoingHardTotal outgoingHardPhase_borel from QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyHardPhase

variable {c : Constants} {x : Realized c}

private theorem frequency_dilated {s : ℝ} (hs : 0 < s) (k : Space3) :
    frequency c k = s * frequency c (s⁻¹ • k) := by
  rw [bodyFrequency_smul (inv_nonneg.mpr hs.le), ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

/-- Cancellations between the literal opposite legs survive the common
centering dilation. The bounds are in body frequency units. -/
theorem dilated_support {t δ s : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hs : 0 < s) (hs₂ : s ≤ 2) (hscale : |s - 1| ≤ 16 * δ / t)
    {k : Shell 8} (hk : profile c t δ (s⁻¹ • k) ≠ 0) :
    (∀ j, |frequency c (k j) - t / 8| < 4 * δ) ∧
      |Body.energy c k - t| < 32 * δ ∧ ‖c.length • ∑ j, k j‖ < 8 * δ := by
  obtain ⟨hleg, π, hpair⟩ := profile_support hδ hk
  have hround : |s - 1| * t ≤ 16 * δ := (le_div_iff₀ ht).mp hscale
  have hrad (j : Fin 8) : |frequency c (k j) - t / 8| < 4 * δ := by
    have hh : |frequency c ((s⁻¹ • k) j) - t / 8| < δ := hleg j
    change |frequency c (s⁻¹ • k j) - t / 8| < δ at hh
    rw [frequency_dilated hs (k j)]
    rw [show s * frequency c (s⁻¹ • k j) - t / 8 =
      s * (frequency c (s⁻¹ • k j) - t / 8) + (s - 1) * (t / 8) by ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (div_pos ht (by norm_num))]
    have h₁ := mul_lt_mul_of_pos_left hh hs
    have h₂ := mul_le_mul_of_nonneg_right hs₂ hδ.le
    nlinarith only [h₁, h₂, hround]
  have henergy : |Body.energy c k - t| < 32 * δ := by
    have hlow : ∑ j : Fin 8, (t / 8 - 4 * δ) < ∑ j : Fin 8, frequency c (k j) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => by
        linarith only [(abs_lt.mp (hrad j)).1])
    have hhigh : ∑ j : Fin 8, frequency c (k j) < ∑ j : Fin 8, (t / 8 + 4 * δ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => by
        linarith only [(abs_lt.mp (hrad j)).2])
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hlow hhigh
    unfold Body.energy
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsum : ‖c.length • ∑ j, k j‖ < 8 * δ := by
    have hsingle (a : Fin 4) :
        ‖c.length • (k (π (Fin.castAdd 4 a)) + k (π (Fin.natAdd 4 a)))‖ < 2 * δ := by
      have hh := hpair a
      change ‖c.length • (s⁻¹ • k (π (Fin.castAdd 4 a)) +
        s⁻¹ • k (π (Fin.natAdd 4 a)))‖ < δ at hh
      rw [← smul_add, smul_comm c.length s⁻¹, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)] at hh
      have hh' := mul_lt_mul_of_pos_left hh hs
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hh'
      exact hh'.trans_le (mul_le_mul_of_nonneg_right hs₂ hδ.le)
    rw [← Equiv.sum_comp π k, Fin.sum_univ_add (a := 4) (b := 4) (fun i => k (π i)),
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine (norm_sum_le _ _).trans_lt ?_
    calc
      _ < ∑ _ : Fin 4, (2 * δ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hsingle j)
      _ = 8 * δ := by simp; ring
  exact ⟨hrad, henergy, hsum⟩

/-- The canonical hard-band law on the original Fock realization. -/
def law (x : Realized c) (m : ℕ) (v : x.H.E) : Measure ℝ :=
  ((outgoingHardTotal c m).spectral (RowTableSpectrum.sectors x)).law v

/-- The hard-energy phase leaves its full spectral law unchanged. -/
theorem law_phase (m : ℕ) (β : ℝ) (v : x.H.E) :
    law x m (outgoingHardPhase x m β v) = law x m v := by
  let S := (outgoingHardTotal c m).spectral (RowTableSpectrum.sectors x)
  let U := outgoingHardPhase x m β
  change S.law (U v) = S.law v
  let := S.finite (U v)
  let := S.finite v
  apply finiteMeasureExt
  intro D hD
  have hcomm : S.P D (U v) = U (S.P D v) := by
    rw [← boundedInd S hD]
    change S.bounded (ind D) (S.bounded (outgoingHardPhaseSymbol β) v) =
      S.bounded (outgoingHardPhaseSymbol β) (S.bounded (ind D) v)
    rw [boundedMul S (indBB hD) (outgoingHardPhase_borel β),
      boundedMul S (outgoingHardPhase_borel β) (indBB hD), mul_comm]
  rw [S.mass _ _ hD, S.mass _ _ hD, hcomm, U.norm_map]

private theorem band_total_eq (m : ℕ) {n : ℕ} {k : Shell n}
    (h : ∀ i, frequency c (k i) ∈ Body.hardBand (scale m)) :
    (outgoingHardTotal c m).value n k = Body.energy c k := by
  change (∑ i, if frequency c (k i) ∈ Body.hardBand (scale m) then frequency c (k i) else 0) =
    ∑ i, frequency c (k i)
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (h i)

/-- If every leg lies in the hard band, the hard total has precisely the
energy marginal of the actual four-charge law. -/
theorem law_eq_charge (m : ℕ) (v : x.H.E)
    (h : ∀ n, ∀ᵐ k : Shell n ∂volume, x.F.wave n v k ≠ 0 →
      ∀ i, frequency c (k i) ∈ Body.hardBand (scale m)) :
    law x m v = (x.F.charge.law v).map (bodyEnergy c) := by
  have hE : Measurable (bodyEnergy c) := measurable_const.mul measurable_fst
  let S := (outgoingHardTotal c m).spectral (RowTableSpectrum.sectors x)
  let D := (marginal x.F.charge hE).spectral
  change S.law v = D.law v
  let := S.finite v
  let := D.finite v
  apply finiteMeasureExt
  intro V hV
  have hP : S.P V v = D.P V v := by
    apply (RowTableSpectrum.sectors x).ext
    intro n
    filter_upwards [(outgoingHardTotal c m).spectral_event (RowTableSpectrum.sectors x) V hV n v,
      x.F.particles ((bodyEnergy c) ⁻¹' V) (hE hV) n v, h n] with k hk hj hband
    change x.F.wave n (S.P V v) k = x.F.wave n (D.P V v) k
    change x.F.wave n (S.P V v) k =
      (if (outgoingHardTotal c m).value n k ∈ V then x.F.wave n v k else 0) at hk
    change x.F.wave n (D.P V v) k = _ at hj
    rw [hk, hj]
    by_cases hz : x.F.wave n v k = 0
    · simp only [hz, ite_self]
    · have he : (outgoingHardTotal c m).value n k =
          bodyEnergy c (freeTotal c.hbar k) := by
        rw [bodyEnergy_shell]
        exact band_total_eq m (hband hz)
      rw [he]
      rfl
  rw [S.mass _ _ hV, D.mass _ _ hV, hP]

/-- The row's usual allowed hard centre leaves a uniform radial margin
after centering the bump. -/
theorem row_scale_margins {m : ℕ} {t δ : ℝ} (hδ : 0 < δ)
    (hw : δ ≤ scale m / 200) (ht : t ∈ Icc (scale m / 2) (2 * scale m)) :
    16 * δ ≤ t ∧ scale m / 25 ≤ t / 8 - 4 * δ ∧ t / 8 + 4 * δ ≤ scale m / 3 := by
  have ha : 0 < scale m := by linarith
  exact ⟨by linarith only [hw, ht.1, ha], by linarith only [hw, ht.1, ha],
    by linarith only [hw, ht.2, ha]⟩

/-- The actual band law of the phased carrier has mean `t`. The only
scale margins required are that the whole centered radial support stays
within the hard window of the canonical row. -/
theorem exists_phased (x : Realized c) (m : ℕ) (β : ℝ) {t δ : ℝ}
    (hδ : 0 < δ) (ht : 16 * δ ≤ t)
    (hlo : scale m / 25 ≤ t / 8 - 4 * δ) (hhi : t / 8 + 4 * δ ≤ scale m / 3) :
    ∃ (v : x.H.E) (s α : ℝ), 0 < s ∧ s ≤ 2 ∧ 0 < α ∧ |s - 1| ≤ 16 * δ / t ∧
      ‖v‖ = 1 ∧ (∫ d, d ∂law x m v) = t ∧
      (∀ n, n ≠ 8 → x.F.wave n v =ᵐ[volume] 0) ∧
      x.F.wave 8 v =ᵐ[volume] vacancyScalarSector (fun k =>
        outgoingHardPhaseSymbol β (Body.energy c k) *
          ((α : ℂ) * (profile c t δ (s⁻¹ • k) : ℂ))) ∧ RotationSinglet x v := by
  have ht' : 0 < t := by linarith
  obtain ⟨v, s, α, hs, hs₂, hα, hscale, hv, hmean, _, hz, hw⟩ := exists_centred x hδ ht
  have hband : ∀ n, ∀ᵐ k : Shell n ∂volume, x.F.wave n v k ≠ 0 →
      ∀ i, frequency c (k i) ∈ Body.hardBand (scale m) := by
    intro n
    by_cases hn : n = 8
    · subst n
      filter_upwards [hw] with k hk hne i
      have hp : profile c t δ (s⁻¹ • k) ≠ 0 := by
        intro hz
        apply hne
        rw [hk]
        funext σ
        simp [vacancyScalarSector, hz]
      have hr := abs_lt.mp ((dilated_support hδ ht' hs hs₂ hscale hp).1 i)
      exact ⟨by linarith only [hlo, hr.1], by linarith only [hhi, hr.2]⟩
    · filter_upwards [hz n hn] with k hk hne
      exact (hne hk).elim
  let u := outgoingHardPhase x m β v
  have hwphase n := (outgoingHardTotal c m).spectral_bounded (RowTableSpectrum.sectors x)
    (outgoingHardPhase_borel β) n v
  have huMean : (∫ d, d ∂law x m u) = t := by
    have hE : Measurable (bodyEnergy c) := measurable_const.mul measurable_fst
    dsimp only [u]
    have hId : AEStronglyMeasurable (fun d : ℝ => d) ((x.F.charge.law v).map (bodyEnergy c)) :=
      continuous_id.aestronglyMeasurable
    rw [law_phase, law_eq_charge m v hband, integral_map hE.aemeasurable hId]
    exact hmean
  have huZero (n : ℕ) (hn : n ≠ 8) : x.F.wave n u =ᵐ[volume] 0 := by
    filter_upwards [hwphase n, hz n hn] with k hk hzero
    change x.F.wave n u k = _ • x.F.wave n v k at hk
    rw [hk, hzero, Pi.zero_apply, smul_zero]
  let f (k : Shell 8) := outgoingHardPhaseSymbol β (Body.energy c k) *
    ((α : ℂ) * (profile c t δ (s⁻¹ • k) : ℂ))
  have huWave : x.F.wave 8 u =ᵐ[volume] vacancyScalarSector f := by
    filter_upwards [hwphase 8, hw, hband 8] with k hk hcoef hbk
    change x.F.wave 8 u k = _ • x.F.wave 8 v k at hk
    rw [hk]
    by_cases hz : x.F.wave 8 v k = 0
    · rw [hz, smul_zero]
      have hp : (α : ℂ) * (profile c t δ (s⁻¹ • k) : ℂ) = 0 := by
        have hh := congrFun (hz.symm.trans hcoef) (vacancyScalarSpin 8)
        simpa [vacancyScalarSector] using hh.symm
      funext σ
      simp [vacancyScalarSector, f, hp]
    · rw [band_total_eq m (hbk hz), hcoef]
      funext σ
      by_cases hσ : σ = vacancyScalarSpin 8 <;> simp [vacancyScalarSector, f, hσ]
  have huRot : RotationSinglet x u := by
    apply HousingHaar.scalar_rest_fixed huWave huZero
    intro A k
    have he : Body.energy c (shell A k) = Body.energy c k := by
      simp only [Body.energy, frequency_shell]
    have hscaleRot : s⁻¹ • shell A k = shell A (s⁻¹ • k) := by
      funext j
      change s⁻¹ • spatial A (k j) = spatial A (s⁻¹ • k j)
      rw [map_smul]
    dsimp only [f]
    rw [he, hscaleRot, profile_rotate]
  exact ⟨u, s, α, hs, hs₂, hα, hscale, (outgoingHardPhase x m β).norm_map v |>.trans hv,
    huMean, huZero, huWave, huRot⟩

end QG.Scalar.Records.SmoothOutgoingHard
