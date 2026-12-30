import QG.Scalar.Fields.Probes.Moments.ResponseHighBand

/-! A laboratory slope bound pays for the one-sided high-energy subtraction. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- On the comoving band `E ≥ L`, a laboratory power of order `q ≤ p`
costs `2^q L^(-p)` from the comoving power of order `p`. -/
theorem response_highBand_scaling {H : Hilbert} (c : Constants) (S : Sectors H)
    {L p q : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q) (hqp : q ≤ p) {v z : H.E}
    (hE : ∀ᵐ e ∂(S.fock c.hbar).energy.law v, L ≤ e)
    (hz : Graph ((S.fock c.hbar).energy.power p) v z) :
    (S.fock c.hbar).energy.graphBound q (S.scaling L v) (2 ^ q * L ^ (-p) * ‖z‖) := by
  let F := S.fock c.hbar
  let U := S.scaling L
  let A := F.charge
  let m (a : Four) := L⁻¹ * a.1
  have hm : Measurable m := by unfold m; fun_prop
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hMap : ∀ u : H.E, F.energy.law (U u) = (marginal A hm).spectral.law u := by
    intro u
    change (A.law (U u)).map Prod.fst = (A.law u).map m
    have ht := scaled_charge_law c S hL' (U u)
    change (A.law (U u)).map (fun a => L • a) = A.law (U.symm (U u)) at ht
    rw [U.symm_apply_apply] at ht
    rw [← ht, Measure.map_map hm (by fun_prop)]
    congr 1
    funext a
    change a.1 = L⁻¹ * (L * a.1)
    rw [← mul_assoc, inv_mul_cancel₀ hL'.ne', one_mul]
  have hc := (charge_power F p v z).mp hz
  have hE' : ∀ᵐ a ∂A.law v, L ≤ a.1 := by
    change ∀ᵐ e ∂(A.law v).map Prod.fst, L ≤ e at hE
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_le measurable_const measurable_id)).mp hE
  obtain ⟨y, hy, hyn⟩ := graphOfDomination ((powerMeas q).comp hm)
    ((powerMeas p).comp measurable_fst) hc (by positivity : 0 ≤ 2 ^ q * L ^ (-p))
    (hE'.mono fun a ha => by
      have hE₀ : 0 ≤ a.1 := hL'.le.trans ha
      have hF₀ : 0 ≤ 1 + m a := by dsimp [m]; positivity
      have hF₁ : 1 + m a ≤ 2 * (L⁻¹ * (1 + a.1)) := by
        have hi : 1 ≤ L⁻¹ * a.1 := by
          rw [inv_mul_eq_div, le_div_iff₀ hL', one_mul]
          exact ha
        dsimp [m]
        nlinarith [inv_nonneg.mpr hL'.le]
      have hR : 1 ≤ L⁻¹ * (1 + a.1) := by
        rw [inv_mul_eq_div, le_div_iff₀ hL', one_mul]
        linarith
      simp only [Function.comp_apply, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hF₀ _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + a.1) _)]
      calc
        (1 + m a) ^ q ≤ (2 * (L⁻¹ * (1 + a.1))) ^ q :=
          Real.rpow_le_rpow hF₀ hF₁ hq
        _ = 2 ^ q * (L⁻¹ * (1 + a.1)) ^ q :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 ^ q * (L⁻¹ * (1 + a.1)) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hqp) (by positivity)
        _ = _ := by
          rw [Real.mul_rpow (inv_nonneg.mpr hL'.le) (by positivity),
            Real.inv_rpow hL'.le, Real.rpow_neg hL'.le, mul_assoc])
  refine ⟨U y, (transferGraph hMap (powerMeas q) v y).mp
    ((marginalGraph A hm (powerMeas q) v y).mpr hy), ?_⟩
  rwa [U.norm_map]

/-- The exact one-sided residual in the large-strength, high-energy branch.
The supplied slope estimate is in laboratory coordinates. The conclusion
is an order-zero form estimate, with the full input order on the ket. -/
theorem response_highBand_residual (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : ℝ → x.H.E → x.H.E) {L b p q C : ℝ}
    (hL : 1 ≤ L) (hb : 1 / L ≤ |b|) (hp : (23 / 15 : ℝ) ≤ p)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hC : 0 ≤ C)
    (hSlope : ∀ v y : x.H.E, v ∈ (x.F.energy.power (23 / 15)).domain →
      Graph (x.F.energy.power q) (x.F.scaling L v) y →
      ‖D L v‖ ≤ C * L ^ (23 / 15 : ℝ) * ‖y‖)
    {v z : x.H.E} (hE : ∀ᵐ r ∂x.F.energy.law v, L ≤ r)
    (hz : Graph (x.F.energy.power p) v z) (a : x.H.E) :
    let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
    ‖⟪a, Canonical.residual w e s D L b v⟫_ℂ‖ ≤
      ‖a‖ * ((2 * L ^ (2 - p) + C * 2 ^ q * L ^ (1 + 23 / 15 - p) +
        ‖k‖ * L ^ (-p)) * ‖z‖) := by
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let O (t : ℝ) := quantumResponse w s L t v
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hAbs : 0 < |b| := (div_pos zero_lt_one hL').trans_le hb
  have hb₀ : b ≠ 0 := abs_pos.mp hAbs
  have hInv : |b|⁻¹ ≤ L := by
    simpa only [one_div, inv_inv] using inv_anti₀ (div_pos zero_lt_one hL') hb
  have hInv₂ : (b ^ 2)⁻¹ ≤ L ^ 2 := by
    rw [← sq_abs b, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hAbs.le) hInv 2
  have hPos := (freeOrbit x.F c.quantum).positive
  have hvNorm := response_highBand_norm x.F.energy hL' (hq.trans hqp) hE hz
  have hvDomain := powerDomainAnti hPos hp hz.choose
  have hScale : x.F.energy.graphBound q (x.F.scaling L v) (2 ^ q * L ^ (-p) * ‖z‖) := by
    rw [hF] at hE hz ⊢
    exact response_highBand_scaling c S hL hq hqp hE hz
  obtain ⟨y, hy, hyn⟩ := hScale
  have hD := (hSlope v y hvDomain hy).trans
    (mul_le_mul_of_nonneg_left hyn (by positivity))
  have hVal : ‖O b - O 0‖ ≤ 2 * ‖v‖ := by
    simpa only [O, responseWord_norm, two_mul] using norm_sub_le (O b) (O 0)
  change ‖⟪a, (b ^ 2)⁻¹ • (O b - O 0 - b • D L v) - k • v⟫_ℂ‖ ≤ _
  have hRearrange : (b ^ 2)⁻¹ • (O b - O 0 - b • D L v) =
      (b ^ 2)⁻¹ • (O b - O 0) - b⁻¹ • D L v := by
    rw [smul_sub, smul_smul, show (b ^ 2)⁻¹ * b = b⁻¹ by field_simp [hb₀]]
  rw [hRearrange]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a))
  calc
    _ ≤ (‖(b ^ 2)⁻¹ • (O b - O 0)‖ + ‖b⁻¹ • D L v‖) + ‖k • v‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ L ^ 2 * (2 * (L ^ (-p) * ‖z‖)) +
        L * (C * L ^ (23 / 15 : ℝ) * (2 ^ q * L ^ (-p) * ‖z‖)) +
        ‖k‖ * (L ^ (-p) * ‖z‖) := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (b ^ 2)⁻¹), abs_inv]
      exact add_le_add
        (add_le_add (mul_le_mul hInv₂ (hVal.trans (by gcongr)) (norm_nonneg _) (by positivity))
          (mul_le_mul hInv hD (norm_nonneg _) hL'.le))
        (mul_le_mul_of_nonneg_left hvNorm (norm_nonneg _))
    _ = _ := by
      rw [sub_eq_add_neg (2 : ℝ), Real.rpow_add hL', Real.rpow_two,
        sub_eq_add_neg (1 + 23 / 15 : ℝ), Real.rpow_add hL', Real.rpow_add hL', Real.rpow_one]
      ring

end QG.Scalar.Fields
