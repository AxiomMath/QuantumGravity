import QG.ScalarModel.Radiation
import QG.Boson.Supply
import QG.Boson.Motion
import QG.Recognition.Vacuum

/-! The joint charge law of an ordinary displaced vacuum. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

variable {H : Hilbert}

/-- The candidate law in the bounded-count regime, on the joint four-charge resolution. -/
def poissonLaw (c : Constants) (S : Sectors H) (r : Amp) (s : ℝ) : Measure Four :=
  (S.fock c.hbar).charge.law (S.displacement (s • r) S.vac)

/-- The charge law of the displaced unit vacuum has mass one. -/
theorem poissonLaw_probability (c : Constants) (S : Sectors H) (r : Amp) (s : ℝ) :
    IsProbabilityMeasure (poissonLaw c S r s) := by
  let : IsFiniteMeasure (poissonLaw c S r s) :=
    (S.fock c.hbar).charge.finite (S.displacement (s • r) S.vac)
  have h : (poissonLaw c S r s).real Set.univ = 1 := by
    rw [poissonLaw, lawMass, (S.displacement (s • r)).norm_map, S.vac_norm, one_pow]
  exact ⟨by rw [← ofReal_measureReal, h, ENNReal.ofReal_one]⟩

private theorem character_charge (c : Constants) (u p : Four) :
    character c.hbar (c.hbar • (u.1, -u.2)) p = cis (dot4 u p) := by
  have h : ((c.hbar • (u.1, -u.2) : Four).1 * p.1 -
      ⟪(c.hbar • (u.1, -u.2) : Four).2, p.2⟫_ℝ) / c.hbar = dot4 u p := by
    simp only [dot4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
      inner_neg_left]
    field_simp [c.quantum.ne']
    ring
  rw [character, h, cis]

private theorem translate_charge (c : Constants) (u : Four) (f : Amp) (k : Space3) (i : Component) :
    translateAmp (c.hbar • (u.1, -u.2)) f k i = cis (dot4 u (quantum c k)) * f k i := by
  have h : -minkowski (c.hbar • (u.1, -u.2)) (nullVec k) = dot4 u (quantum c k) := by
    simp only [minkowski, dot4, quantum, nullVec, Prod.smul_fst, Prod.smul_snd,
      real_inner_smul_left, real_inner_smul_right, inner_neg_left, smul_eq_mul]
    ring
  rw [translateAmp, cis, ← h, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem pair_translate_sub (c : Constants) (u : Four) {f : Amp} (hf : Amplitude f) :
    pairAmp f (translateAmp (c.hbar • (u.1, -u.2)) f) - pairAmp f f =
      ∫ k, (cis (dot4 u (quantum c k)) - 1) * ScalarModel.sq f k := by
  unfold pairAmp
  rw [← integral_sub (amplitude_integrable hf (translate_valid _ hf)) (amplitude_integrable hf hf)]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp_rw [translate_charge c u f k]
  rw [ScalarModel.sq, ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  ring

private theorem displaced_charge_characteristic (c : Constants) (S : Sectors H)
    {f : Amp} (hf : Amplitude f) (u : Four) :
    characteristic ((S.fock c.hbar).charge.law (S.displacement f S.vac)) u =
      Complex.exp (∫ k, (cis (dot4 u (quantum c k)) - 1) * ScalarModel.sq f k) := by
  let a : Four := c.hbar • (u.1, -u.2)
  let v := S.displacement f S.vac
  let T := freeOrbit (S.fock c.hbar) c.quantum
  have hd : characteristic ((S.fock c.hbar).charge.law v) u = ⟪v, T.V a v⟫_ℂ := by
    unfold characteristic
    simp_rw [← character_charge c u]
    rw [← boundedDiag _ (charBB c.hbar a), ← T.spectral]
  rw [hd, ← pair_translate_sub c u hf]
  change ⟪S.displacement f (S.expVec 0), T.V a (S.displacement f (S.expVec 0))⟫_ℂ = _
  rw [S.displacement_vac hf, map_smul, inner_smul_left, inner_smul_right,
    S.on_translation c.quantum a hf, S.coherent_pair hf (translate_valid a hf), ← Complex.exp_conj]
  simp only [map_div₀, map_neg, map_ofNat, pair_conj]
  rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

private theorem sq_real_smul (s : ℝ) (r : Amp) (k : Space3) :
    ScalarModel.sq (s • r) k = s ^ 2 * ScalarModel.sq r k := by
  unfold ScalarModel.sq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖s • r k i‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The characteristic function is the compound Poisson expression in `Poisson`. -/
theorem poissonLaw_characteristic (c : Constants) (S : Sectors H) {r : Amp}
    (hr : Amplitude r) (s : ℝ) (u : Four) :
    characteristic (poissonLaw c S r s) u = Complex.exp ((s ^ 2 : ℝ) *
      ∫ k, (cis (dot4 u (quantum c k)) - 1) * ScalarModel.sq r k) := by
  have hs : Amplitude (s • r) := amplitude_smul (s : ℂ) hr
  rw [poissonLaw, displaced_charge_characteristic c S hs]
  congr 1
  simp only [sq_real_smul, Complex.ofReal_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun k => by ring)

private theorem vacuum_projection {h : ℝ} (F : Fock H h) (hh : 0 < h) (v : H.E) :
    F.energy.P {0} v = ⟪F.o, v⟫_ℂ • F.o := by
  obtain ⟨d, hd⟩ := energy_unique F hh _ (groundProject F.energy v)
  have hp := (fromSpectral F.energy).flip (measurableSet_singleton (0 : ℝ)) F.o v
  change ⟪F.energy.P {0} F.o, v⟫_ℂ = ⟪F.o, F.energy.P {0} v⟫_ℂ at hp
  rw [projectGround F.energy _ (vacuum_energy F), hd, inner_smul_right, vacuum_unit F, mul_one] at hp
  rw [hd, hp]

private theorem paired_scaled (s : ℝ) {r : Amp} (hr : Amplitude r) :
    pairAmp (s • r) (s • r) = (s ^ 2 * normAmp r ^ 2 : ℝ) := by
  change pairAmp ((s : ℂ) • r) ((s : ℂ) • r) = _
  rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, pair_norm_sq hr]
  push_cast
  ring

/-- Zero total energy is exactly the vacuum component of the displaced state. -/
theorem poissonLaw_zero_energy (c : Constants) (S : Sectors H) {r : Amp}
    (hr : Amplitude r) (s : ℝ) :
    (poissonLaw c S r s).real {p | p.1 = 0} = Real.exp (-s ^ 2 * normAmp r ^ 2) := by
  let F := S.fock c.hbar
  let v := S.displacement (s • r) S.vac
  have hs : Amplitude (s • r) := amplitude_smul (s : ℂ) hr
  have hm : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  change (F.charge.law v).real (Prod.fst ⁻¹' {0}) = _
  rw [F.charge.mass _ _ (measurable_fst hm), ← F.totalEnergy _ hm, vacuum_projection F c.quantum]
  change ‖⟪S.expVec 0, S.displacement (s • r) (S.expVec 0)⟫_ℂ • S.vac‖ ^ 2 = _
  rw [norm_smul, S.vac_norm, mul_one, S.displacement_expect hs, paired_scaled s hr]
  rw [show -((s ^ 2 * normAmp r ^ 2 : ℝ) : ℂ) / 2 =
    ((-(s ^ 2 * normAmp r ^ 2) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end QG.Scalar.Fields
