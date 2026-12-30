import QG.Boson.Free
import QG.Scalar.Fields.Occupation.FockSector

/-! The Fock charge law and integration on a single occupation. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

variable {H : Hilbert} (S : Sectors H) {n : ℕ} {hbar : ℝ} {v : H.E} {u : Sector n}

private theorem freeTotal_measurable : Measurable (freeTotal hbar : Shell n → Four) :=
  (ShellObservable.charge hbar).measurable n

private theorem sectorMass_congr {u u' : Sector n} (h : u =ᵐ[volume] u') :
    sectorMass u = sectorMass u' :=
  withDensity_congr_ae (h.mono fun _ hk => by simp only [hk])

/-- A vector supported on one occupation has the pushforward of its squared
shell wave under the free total charge. -/
theorem single_sector_charge_law (h : S.wave n v =ᵐ[volume] u)
    (hzero : ∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0) :
    (S.fock hbar).charge.law v = (sectorMass u).map (freeTotal hbar) := by
  rw [← sectorMass_congr h]
  let B := (S.fock hbar).charge
  let A := ShellObservable.charge hbar
  let := B.finite v
  let := sectorMass_finite (S.valid n v)
  let := (sectorMass (S.wave n v)).isFiniteMeasure_map (freeTotal hbar)
  apply finiteMeasureExt
  intro s hs
  let w := B.P s v
  have hw (m : ℕ) (hm : m ≠ n) : S.wave m w =ᵐ[volume] 0 := by
    filter_upwards [A.spectral_event S s hs m v, hzero m hm] with k hproj hk
    change S.wave m ((A.spectral S).P s v) k = (0 : Sector m) k
    simpa only [hk, Pi.zero_apply, ite_self] using hproj
  have hn : S.wave n w =ᵐ[volume] A.mask s (S.wave n v) := by
    refine (A.spectral_event S s hs n v).mono fun k hk => ?_
    exact hk
  have hnorm : ‖w‖ ^ 2 = (sectorMass (S.wave n v)).real (freeTotal hbar ⁻¹' s) := by
    calc
      ‖w‖ ^ 2 = (⟪w, w⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      _ = (sectorInner (S.wave n w) (S.wave n w)).re := congrArg Complex.re (sector_only_pairing S hw w)
      _ = (sectorInner (A.mask s (S.wave n v)) (A.mask s (S.wave n v))).re :=
        congrArg Complex.re (sectorInner_congr hn hn)
      _ = _ := by
        rw [ShellObservable.mask, sectorMass_mask (S.valid n v) (A.measurable n hs), Complex.ofReal_re]
        rfl
  rw [B.mass v s hs, measureReal_def, Measure.map_apply freeTotal_measurable hs]
  exact hnorm

private theorem sectorDensity_aeMeasurable (h : S.wave n v =ᵐ[volume] u) :
    AEMeasurable (fun k => ENNReal.ofReal (∑ l, ‖u k l‖ ^ 2)) volume :=
  ((sectorMass_integrable (S.valid n v)).aemeasurable.ennreal_ofReal).congr
    (h.mono fun _ hk => by simp only [hk])

/-- A measurable charge test is integrable precisely when its value on the
shell, weighted by the spin-summed density, is integrable. -/
theorem single_sector_charge_integrable_iff (h : S.wave n v =ᵐ[volume] u)
    (hzero : ∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0) {a : Four → ℂ} (ha : Measurable a) :
    Integrable a ((S.fock hbar).charge.law v) ↔
      Integrable (fun k => a (freeTotal hbar k) * (↑(∑ l, ‖u k l‖ ^ 2) : ℂ)) volume := by
  rw [single_sector_charge_law S h hzero,
    integrable_map_measure ha.aestronglyMeasurable freeTotal_measurable.aemeasurable,
    sectorMass, integrable_withDensity_iff_integrable_smul₀' (sectorDensity_aeMeasurable S h)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Complex.real_smul, mul_comm]

/-- The charge integral is the weighted shell integral. Measurability suffices
for this equality of total Bochner integrals. -/
theorem single_sector_charge_integral (h : S.wave n v =ᵐ[volume] u)
    (hzero : ∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0) {a : Four → ℂ} (ha : Measurable a) :
    (∫ p, a p ∂(S.fock hbar).charge.law v) =
      ∫ k, a (freeTotal hbar k) * (↑(∑ l, ‖u k l‖ ^ 2) : ℂ) := by
  rw [single_sector_charge_law S h hzero,
    integral_map freeTotal_measurable.aemeasurable ha.aestronglyMeasurable,
    sectorMass, integral_withDensity_eq_integral_toReal_smul₀ (sectorDensity_aeMeasurable S h)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Complex.real_smul, mul_comm]

end QG.Scalar.Fields
