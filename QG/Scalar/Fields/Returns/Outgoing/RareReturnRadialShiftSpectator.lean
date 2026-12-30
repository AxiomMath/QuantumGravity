import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSchur
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
import QG.Scalar.Scattering.Clustering.LiftEvent

/-! The sharp Cartesian shift estimate on the physical active/spectator
product, with homogeneous weight in the total lab output energy. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical.HardShift

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private lintegral_cartesian_spectator_norm from QG.Scalar.Scattering.Radial.RadialSpectator
open private fullSectorLIntegral_le from QG.Scalar.Scattering.LowerClock.LowerClockSpectatorBound
open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm

variable {c : Constants} {x : Realized c}

private theorem rareReturn_freeTotal_energy_nonneg {r : ℕ} (k : Shell r) :
    0 ≤ (freeTotal c.hbar k).1 := by
  rw [freeTotal_eq_total, total, Prod.fst_sum]
  exact Finset.sum_nonneg fun i _ => norm_nonneg ((c.hbar • k) i)

private theorem rareReturn_freeTotal_energy_append {r n : ℕ} (p : Shell r) (k : Shell n) :
    (freeTotal c.hbar (Fin.append p k)).1 =
      (freeTotal c.hbar p).1 + (freeTotal c.hbar k).1 := by
  have h : c.hbar • Fin.append p k = Fin.append (c.hbar • p) (c.hbar • k) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  rw [freeTotal_eq_total c (Fin.append p k), h, total_append, Prod.fst_add,
    ← freeTotal_eq_total, ← freeTotal_eq_total]

private theorem rareReturn_hardShift_spectator_input {n : ℕ} (u : x.H.E) (a : Spins n)
    (U : Shell n → Sector 2)
    (hE : ∀ᵐ k : Shell n ∂volume, spectator (r := 2) x u k a =ᵐ[volume] U k) :
    (∫⁻ k : Shell n, ∫⁻ p : Shell 2, ∑ j : Spins 2,
      ENNReal.ofReal (‖cartesian c (U k) p j‖^2)) ≤ ENNReal.ofReal (‖u‖^2) := by
  calc
    _ = ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x u k a) p j‖^2) := by
      apply lintegral_congr_ae
      filter_upwards [hE] with k hk
      apply lintegral_congr_ae
      filter_upwards [hardShift_cartesian_congr c hk] with p hp
      rw [hp, ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
    _ ≤ ∑ b : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x u k b) p j‖^2) :=
      Finset.single_le_sum (f := fun b : Spins n => ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x u k b) p j‖^2))
        (fun _ _ => bot_le) (Finset.mem_univ a)
    _ = _ := lintegral_cartesian_spectator_norm 2 n u
    _ ≤ _ := fullSectorLIntegral_le (2+n) u

/-- The sharp price persists on every spectator section, with the
homogeneous energy power taken in the full outgoing occupation. -/
theorem rareReturn_hardShift_spectator_homogeneous (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {x : Realized c} {B D q : ℝ}, 0 < B → B ≤ c.mass / 2 →
      0 < D → D ≤ c.mass → 0 ≤ q →
      ∀ (n : ℕ) (u : x.H.E) (a : Spins n) (U : Shell n → Sector 2),
      (∀ i, Measurable (fun z : Shell n × Shell 2 => U z.1 z.2 i)) →
      (∀ k p, SpinScreened p (U k p)) →
      (∀ᵐ k : Shell n ∂volume, spectator (r := 2) x u k a =ᵐ[volume] U k) →
      ∀ (i : Spins 3) (t : ℝ),
      let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
      let f (z : Shell n × Shell 3) :=
        let E := (freeTotal c.hbar (Fin.append z.2 z.1)).1
        if E ≤ D then ((E^q : ℝ) : ℂ) * cartesian c (hardShiftFreeMarked c B D t (U z.1)) z.2 i else 0
      MemLp f 2 μ ∧ (∫ z, ‖f z‖^2 ∂μ) ≤
        (D^(2*q) * (C * ((D/2)^2 * (1 + |Real.log (D/c.mass)|)^2))) * ‖u‖^2 := by
  obtain ⟨C,hC,hBound⟩ := rareReturn_hardShift_cartesian_sharp c
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro x B D q hB hsmall hD hDc hq n u a U hU hS hE i t μ f
  let E (z : Shell n × Shell 3) := (freeTotal c.hbar (Fin.append z.2 z.1)).1
  let g (z : Shell n × Shell 3) := cartesian c (hardShiftFreeMarked c B D t (U z.1)) z.2 i
  let K := (D/2)^2 * (1 + |Real.log (D/c.mass)|)^2
  let P := C * ENNReal.ofReal K
  let F (k : Shell n) := ∫⁻ p : Shell 2, ∑ j : Spins 2, ENNReal.ofReal (‖cartesian c (U k) p j‖^2)
  have hEm : Measurable E := by
    have hA : Measurable (fun z : Shell n × Shell 3 => Fin.append z.2 z.1) :=
      (append_swap_volume_preserving 3 n).measurable
    have hF : Continuous (freeTotal (n := 3+n) c.hbar) := by unfold freeTotal; fun_prop
    exact hF.measurable.fst.comp hA
  have hgm : Measurable g :=
    measurable_cartesian_joint (U := fun k => hardShiftFreeMarked c B D t (U k)) i
      (measurable_hardShiftFreeMarked_joint c B D t hU i)
  have hfm : Measurable f := by
    change Measurable (fun z => if E z ≤ D then ((E z ^ q : ℝ) : ℂ) * g z else 0)
    exact Measurable.ite (measurableSet_le hEm measurable_const)
      ((Complex.continuous_ofReal.measurable.comp ((Real.continuous_rpow_const hq).measurable.comp hEm)).mul hgm) measurable_const
  have hFj (j : Spins 2) : Measurable (fun z : Shell n × Shell 2 =>
      ENNReal.ofReal (‖cartesian c (U z.1) z.2 j‖^2)) :=
    ((measurable_cartesian_joint (U := U) j (hU j)).norm.pow_const 2).ennreal_ofReal
  have hF : Measurable F := (Finset.measurable_sum _ fun j _ => hFj j).lintegral_prod_right'
  have hg : (∫⁻ z, ENNReal.ofReal (‖g z‖^2) ∂μ) ≤ P * ENNReal.ofReal (‖u‖^2) := by
    rw [lintegral_prod _ (hgm.norm.pow_const 2).ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ k, P * F k := lintegral_mono fun k =>
        hBound hB hsmall hD hDc (fun j => (hU j).comp (measurable_const.prodMk measurable_id))
          (hS k) i t
      _ = P * ∫⁻ k, F k := lintegral_const_mul P hF
      _ ≤ _ := mul_le_mul_right (rareReturn_hardShift_spectator_input u a U hE) P
  have hDq : 0 ≤ D^(2*q) := Real.rpow_nonneg hD.le _
  have hprice : 0 ≤ D^(2*q) * (C.toReal * K) := by positivity
  have hb : (∫⁻ z, ENNReal.ofReal (‖f z‖^2) ∂μ) ≤
      ENNReal.ofReal (D^(2*q)) * (P * ENNReal.ofReal (‖u‖^2)) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (D^(2*q)) * ENNReal.ofReal (‖g z‖^2) ∂μ := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal (‖if E z ≤ D then ((E z ^ q : ℝ) : ℂ) * g z else 0‖^2) ≤
          ENNReal.ofReal (D^(2*q)) * ENNReal.ofReal (‖g z‖^2)
        by_cases he : E z ≤ D
        · have hE₀ : 0 ≤ E z := rareReturn_freeTotal_energy_nonneg _
          rw [ite_eq_left he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hE₀ _),
            mul_pow, ← Real.rpow_mul_natCast hE₀, Nat.cast_ofNat, mul_comm q 2,
            ← ENNReal.ofReal_mul hDq]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hE₀ he (by positivity)) (sq_nonneg _))
        · simp [he]
      _ = ENNReal.ofReal (D^(2*q)) * (∫⁻ z, ENNReal.ofReal (‖g z‖^2) ∂μ) :=
        lintegral_const_mul _ (hgm.norm.pow_const 2).ennreal_ofReal
      _ ≤ _ := mul_le_mul_right hg _
  have hf : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mpr
    refine ⟨(hfm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hb.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top))
  refine ⟨hf, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hprice (sq_nonneg _))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by decide))
    (ae_of_all _ fun _ => sq_nonneg _), ENNReal.ofReal_mul hprice,
    ENNReal.ofReal_mul hDq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]
  exact hb.trans_eq (mul_assoc _ _ _).symm

end QG.Scalar.Fields
