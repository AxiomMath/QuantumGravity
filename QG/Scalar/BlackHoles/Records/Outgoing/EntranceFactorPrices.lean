import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork
import QG.Canonical.BlackHoles.PortHistory
import QG.Spectral.Atoms

/-! Exact prices of the armed stock and the unplaced rotor plateau. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition

variable {d : Mesh} {R : ℝ}

/-- The common rotor price on the flat radial and angular plateaux. -/
def rotorPlateauPrice (D : Rotor d R) : ℝ :=
  let s := ⌈R * D.p⌉₊
  Real.sqrt (D.p ^ 6 + D.p ^ 2) + ((s : ℝ) * (s + 1)) / (2 * D.p ^ 3 * D.D ^ 2)

theorem rotor_plateau_wait (D : Rotor d R) (j : ℕ) {Y : Mat3 → ℂ} (hY : angular D.μ j Y)
    (hj : j ≤ ⌈R * D.p⌉₊) (f : Space3 → ℂ) (v : D.body.E)
    (hv : D.wave v =ᵐ[volume.prod D.μ] fun a => f a.1 * Y a.2)
    (hf : ∀ k, D.p < ‖k‖ → f k = 0) (t : ℝ) :
    D.price.bounded (forward 1 t) v = forward 1 t (rotorPlateauPrice D) • v := by
  have hs : (j : ℝ) * (j + 1) ≤ (⌈R * D.p⌉₊ : ℝ) * ((⌈R * D.p⌉₊ : ℝ) + 1) := by
    have hjs : (j : ℝ) ≤ (⌈R * D.p⌉₊ : ℝ) := by exact_mod_cast hj
    exact mul_le_mul hjs (add_le_add_left hjs 1) (by positivity) (by positivity)
  have he := D.energy j Y hY f v hv t
  have hw :
      D.wave (D.price.bounded (forward 1 t) v) =ᵐ[volume.prod D.μ]
        fun a => forward 1 t (rotorPlateauPrice D) * D.wave v a := by
    filter_upwards [he, hv] with a ha hb
    rw [ha, hb]
    by_cases hk : ‖a.1‖ ≤ D.p
    · have hk' : ‖a.1‖ ^ 2 ≤ D.p ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
      simp only [rotorPlateauPrice, max_eq_right hk', max_eq_right hs, mul_assoc]
    · rw [hf a.1 (lt_of_not_ge hk)]
      simp
  apply ext_inner_right ℂ
  intro z
  rw [(D.coordinates _ z).2, inner_smul_left, (D.coordinates v z).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw] with a ha
  rw [ha, map_mul, mul_assoc]

private theorem forward_phase_hasDerivAt (e : ℝ) :
    HasDerivAt (fun t : ℝ => forward 1 t e) (-Complex.I * (e : ℂ)) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const e).ofReal_comp.const_mul
    (-Complex.I)).cexp
  simpa only [forward, div_one, id_eq, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul] using h

/-- The rotor plateau has the exact graph of its common scalar price, on
each separated angular column whose radial wave is supported on the plateau. -/
theorem rotor_plateau_graph (D : Rotor d R) (j : ℕ) {Y : Mat3 → ℂ} (hY : angular D.μ j Y)
    (hj : j ≤ ⌈R * D.p⌉₊) (f : Space3 → ℂ) (v : D.body.E)
    (hv : D.wave v =ᵐ[volume.prod D.μ] fun a => f a.1 * Y a.2)
    (hf : ∀ k, D.p < ‖k‖ → f k = 0) :
    Graph D.price.operator v ((rotorPlateauPrice D : ℂ) • v) := by
  apply (spectral_forward_hasDerivAt_zero_iff _ _ _).mp
  simp_rw [rotor_plateau_wait D j hY hj f v hv hf]
  simpa only [smul_smul] using (forward_phase_hasDerivAt (rotorPlateauPrice D)).smul_const v

/-- The actual prepared radial wave lies inside the flattened region of the
unplaced rotor price. -/
theorem rotor_prepared_support (D : Rotor d R) :
    ∀ᵐ a ∂(volume.prod D.μ), D.p < ‖a.1‖ → D.wave D.initial a = 0 := by
  obtain ⟨f, _, _, hf, hw⟩ := D.prepared.2
  filter_upwards [hw] with a ha hpt
  have hzero : f a.1 = 0 := by
    by_contra h
    have hh := mem_ball_zero_iff.mp (hf (subset_tsupport f h))
    linarith [D.support.1]
  simp [ha, hzero]

section Stock

open QG.Canonical.BH.Driven
variable {c : Constants} {x : Realized c} {E : Base x d R}
  {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀} {T : Ports E t}

/-- The bank's actual armed stock consists of its zero-price spectator
vacuum and the prescribed armed loan sector. -/
theorem armedStock_graph (Z : PortBank T) :
    Graph E.charges.operator E.vacuum (stockPrice t true 0 • E.vacuum) := by
  have hb : ∀ᵐ e ∂Z.spectatorCharge.law Z.blank, e = 0 :=
    (QG.Spectral.eigenLaw Z.spectatorCharge 0 Z.blank).mp
      ((QG.Spectral.eigenProjection Z.spectatorCharge 0 Z.blank).mpr Z.blankPrice)
  have hwait (q : ℝ) : Z.spectatorCharge.bounded (forward 1 q) Z.blank = Z.blank := by
    refine (boundedCongr _ (forwardBB _ _) bbOne ?_).trans (boundedOne _ _)
    filter_upwards [hb] with e he
    simp [he, forward]
  apply (spectral_forward_hasDerivAt_zero_iff _ _ _).mp
  simp_rw [← Z.stock, Z.energy, hwait]
  simpa only [← Complex.coe_smul, smul_smul] using
    (forward_phase_hasDerivAt (stockPrice t true 0)).smul_const (Z.sector false true 0 Z.blank)

end Stock

end QG.Scalar.Records
