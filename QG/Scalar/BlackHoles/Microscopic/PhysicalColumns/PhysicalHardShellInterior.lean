import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCollar
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellTranslation

/-! The exact hard-shell supplier for the high-body interior graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalHardShellInterior

open PhysicalHardShellMean PhysicalHardShellCollar PhysicalHardShellTranslation

private theorem common_displacement_small (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℝ in atTop, ∀ s : IdleLaw.Setting, threshold s ≤ m →
      (r s.1)^(1/4 : ℝ) ≤ η*m/2 := by
  have hp : 0 < (13/18 : ℝ) := by norm_num
  filter_upwards [(tendsto_rpow_atTop hp).eventually_ge_atTop (2/η),
    eventually_gt_atTop (0 : ℝ)] with m hlarge hm s ht
  have hr : 0 < r s.1 := by unfold r; positivity
  have hA := Real.rpow_le_rpow (Real.rpow_nonneg hr.le (9/10 : ℝ)) ht
    (by norm_num : (0:ℝ) ≤ 5/18)
  rw [← Real.rpow_mul hr.le, show (9/10:ℝ)*(5/18) = 1/4 by norm_num] at hA
  calc
    _ ≤ m^(5/18 : ℝ) := hA
    _ = m^(1-(13/18) : ℝ) := by norm_num
    _ = m / m^(13/18 : ℝ) := by rw [Real.rpow_sub hm, Real.rpow_one]
    _ ≤ m/(2/η) := div_le_div_of_nonneg_left hm.le (by positivity) hlarge
    _ = η*m/2 := by field_simp

/-- The singleton version of the interior graph accounts for the
whole scalar sector and all finite number-graph orders. -/
theorem hard_interior_of_collar {c : Constants} (x : Realized c) (b : Radius)
    {m η τ C q R : ℝ} (hm : 0 < m) (hη : 0 < η) {l : ℕ} {g : Shell 8 → ℝ}
    (G : Centered c m τ C g) {v : x.H.E} (hv : BodyPlacement.Hard x b m τ C v)
    (hw : ∀ᵐ k ∂volume, ∀ σ, x.F.wave 8 v k σ =
      if ∀ j, σ j = sc then ReferenceShell.coefficient c b g k else 0)
    (hshift : R ≤ η*m/2)
    (htail : ENNReal.ofReal ((9:ℝ)^(2*l)) * ReferenceShell.collarTail c b m (η/2) g ≤ ENNReal.ofReal (q^2)) :
    BodyPlacement.InteriorGraph x (fun _ : Fin 1 => v) ((b.b+η)*m) R q l := by
  intro X hX a ha
  simp only [Fin.sum_univ_one] at ha ⊢
  let z (n : ℕ) (σ : Spins n) : Shell n → ℂ := by
    by_cases hn : n = 8
    · subst n
      exact if ∀ j, σ j = sc then fun y => a 0 * ReferenceShell.position c b g (y-shift X) else 0
    · exact 0
  have z8 (σ : Spins 8) : z 8 σ =
      if ∀ j, σ j = sc then fun y => a 0 * ReferenceShell.position c b g (y-shift X) else 0 := by
    simp [z]
  have z0 (n : ℕ) (hn : n ≠ 8) (σ : Spins n) : z n σ = 0 := by simp [z, hn]
  refine ⟨z, ?_, ?_⟩
  · intro n σ
    by_cases hn : n = 8
    · subst n
      rw [z8]
      exact restored_positionWave x b hm G hw X (a 0) σ
    · rw [z0 n hn]
      exact restored_positionWave_zero x X (a 0) n σ (hv.2.2.1 n hn)
  · rw [tsum_eq_single 8]
    swap
    · intro n hn
      simp [z0 n hn]
    let scalar : Spins 8 := fun _ => sc
    have hs (σ : Spins 8) : (∀ j, σ j = sc) ↔ σ = scalar := by
      constructor
      · exact funext
      · rintro rfl j
        rfl
    have hsum (y : Shell 8) :
        (∑ σ : Spins 8, ENNReal.ofReal ((1+(8:ℝ))^(2*l)*‖z 8 σ y‖^2)) =
          ENNReal.ofReal ((9:ℝ)^(2*l)*‖a 0 * ReferenceShell.position c b g (y-shift X)‖^2) := by
      rw [Finset.sum_eq_single scalar]
      · rw [z8, ite_eq_left (fun _ => rfl)]
        norm_num
      · intro σ _ hσ
        rw [z8, ite_eq_right (fun h => hσ ((hs σ).mp h))]
        simp
      · simp
    simp only [Nat.cast_ofNat]
    simp_rw [hsum]
    refine le_trans (lintegral_mono (g := fun y => ENNReal.ofReal ((9:ℝ)^(2*l)) *
      ENNReal.ofReal (‖ReferenceShell.position c b g (y-shift X)‖^2)) fun y => ?_) ?_
    · dsimp only
      rw [← ENNReal.ofReal_mul (by positivity), norm_mul, mul_pow]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (sq_nonneg _) ha) (by positivity)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_ htail
      gcongr
      exact shifted_exterior_le c b hm hη (hX.trans hshift)

/-- One common hard factor at each mass supplies the actual translated
graph estimate at every fixed positive collar and graph order. -/
theorem exists_hard_interior_family {c : Constants} (x : Realized c) (b : Radius) {τ C : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1) (hC : 0 < C) :
    ∃ v : ℝ → x.H.E,
      (∀ m > 0, BodyPlacement.Hard x b m τ C (v m)) ∧
      ∀ η N : ℝ, 0 < η → 0 < N → ∀ l : ℕ, ∀ᶠ m : ℝ in atTop,
        ∀ s : IdleLaw.Setting, threshold s ≤ m →
          BodyPlacement.InteriorGraph x (fun _ : Fin 1 => v m) ((b.b+η)*m)
            ((r s.1)^(1/4 : ℝ)) (m^(-N)) l := by
  obtain ⟨g,hg,hlocalized⟩ := localized_centered_original c b hτ hτ' hC
  have hV (m : ℝ) (hm : 0 < m) := PhysicalHardShell.exists_of_centered_coefficient x b (hg m hm)
  choose w hw hactual using hV
  let v (m : ℝ) := if hm : 0 < m then w m hm else 0
  refine ⟨v, fun m hm => by simpa only [v, dite_eq_left hm] using hw m hm, ?_⟩
  intro η N hη hN l
  filter_upwards [common_displacement_small η hη, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop ((9:ℝ)^(2*l)), hlocalized.2 (η/2) (2*N+1) (half_pos hη) (by positivity)]
    with m hsmall hm hmL ht s hs
  rw [show v m = w m hm by simp only [v, dite_eq_left hm]]
  apply hard_interior_of_collar x b hm hη (hg m hm) (hw m hm) (hactual m hm) (hsmall s hs)
  refine le_trans (show _ ≤ ENNReal.ofReal ((9:ℝ)^(2*l)) *
    ENNReal.ofReal (m ^ (-(2*N+1))) by gcongr) ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ m * m ^ (-(2*N+1)) :=
      mul_le_mul_of_nonneg_right hmL (Real.rpow_nonneg hm.le _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one m]
      rw [← Real.rpow_add hm, ← Real.rpow_mul_natCast hm.le]
      congr 1
      push_cast
      ring

end QG.Scalar.Microscopic.PhysicalHardShellInterior
