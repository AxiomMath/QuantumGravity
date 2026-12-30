import QG.Boson.GraphCore
import QG.Cutoffs.Flight
import QG.Spectral.Continuous
import QG.Spectral.Powers

/-! Flights on the joint energy and number scale of the symmetric sectors. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Boson.Sectors
open ScalarModel Recognition

variable {H : Hilbert} (S : Sectors H)
variable {h s p : ℝ} {v w y : H.E}

theorem jointFlight_continuous (h : ℝ) (v : H.E) :
    Continuous fun q : Cutoffs.Date × ℝ =>
      (S.fock h).energy.bounded (Cutoffs.flightFactor q.1 h q.2) v := by
  refine QG.Spectral.continuousBoundedOrbit (S.fock h).energy v ?_ zero_le_one ?_
  · unfold Function.uncurry Cutoffs.flightFactor
    fun_prop
  · exact fun q e => Cutoffs.flightBound q.1 h q.2 e

private theorem joint_power_wave (h s p : ℝ) (v w : H.E) :
    Graph ((S.jointEnergy h s).power p) v w ↔ ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = QG.Spectral.powerSymbol p ((shellEnergy h s).value n k) • S.wave n v k :=
  (shellEnergy h s).spectral_graph S (QG.Spectral.powerMeas p) v w

private theorem energy_bounded_wave {f : ℝ → ℂ} (hf : IsBoundedBorel f) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((S.fock h).energy.bounded f v) k =
      f (freeTotal h k).1 • S.wave n v k := by
  have hm : IsBoundedBorel (f ∘ Prod.fst : Four → ℂ) :=
    ⟨hf.1.comp measurable_fst, hf.2.imp fun _ hc q => hc q.1⟩
  change ∀ᵐ k ∂volume, S.wave n
    ((marginal (S.fock h).charge measurable_fst).spectral.bounded f v) k = _
  rw [marginalBounded _ measurable_fst hf]
  exact S.charge_bounded hm n v

theorem jointFlight_preserves (q : Cutoffs.Date) (t : ℝ)
    (hv : Graph ((S.jointEnergy h s).power p) v w) :
    Graph ((S.jointEnergy h s).power p)
      ((S.fock h).energy.bounded (Cutoffs.flightFactor q h t) v)
      ((S.fock h).energy.bounded (Cutoffs.flightFactor q h t) w) := by
  apply (S.joint_power_wave h s p _ _).mpr
  intro n
  have hB := Cutoffs.flightBorel q h t
  filter_upwards [(S.joint_power_wave h s p v w).mp hv n,
    S.energy_bounded_wave hB n v, S.energy_bounded_wave hB n w] with k hw hv' hw'
  rw [hw', hv', hw, smul_smul, smul_smul, mul_comm]

private abbrev OrderedEnergies := {q : ℝ × ℝ // 0 ≤ q.1 ∧ q.1 ≤ q.2}

private def orderedShell (hh : 0 ≤ h) (hs : 0 ≤ s) : ShellObservable OrderedEnergies where
  value n k := ⟨((freeTotal h k).1, (shellEnergy h s).value n k), by
    constructor
    · rw [freeTotal_time]
      exact Finset.sum_nonneg fun j _ => mul_nonneg hh (norm_nonneg _)
    · rw [shellEnergy_value]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs)⟩
  measurable n := by
    exact (((measurable_fst.comp ((ShellObservable.charge h).measurable n)).prodMk
      ((shellEnergy h s).measurable n)).subtype_mk)
  perm n σ k := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun q : Four => q.1) ((ShellObservable.charge h).perm n σ k)
    · exact (shellEnergy h s).perm n σ k

/-- The unshifted energy maps one additional integer joint graph order
to the preceding order with bound one. -/
theorem energy_jointPower (hh : 0 < h) (hs : 0 ≤ s) (m : ℕ)
    (hy : Graph ((S.jointEnergy h s).power ((m + 1 : ℕ) : ℝ)) v y) :
    ∃ w z, Graph (S.fock h).energy.operator v w ∧
      Graph ((S.jointEnergy h s).power (m : ℝ)) w z ∧ ‖z‖ ≤ ‖y‖ := by
  let A := orderedShell hh.le hs
  let f (q : OrderedEnergies) : ℂ := q.1.1
  let g (q : OrderedEnergies) : ℂ := QG.Spectral.powerSymbol (m : ℝ) q.1.2
  let j (q : OrderedEnergies) : ℂ := QG.Spectral.powerSymbol ((m + 1 : ℕ) : ℝ) q.1.2
  have hf : Measurable f := (measurable_fst.comp measurable_subtype_coe).complex_ofReal
  have hg : Measurable g := (QG.Spectral.powerMeas _).comp (measurable_snd.comp measurable_subtype_coe)
  have hj : Measurable j := (QG.Spectral.powerMeas _).comp (measurable_snd.comp measurable_subtype_coe)
  have hY : Graph ((A.spectral S).mult j) v y :=
    (A.spectral_graph S hj v y).mpr ((S.joint_power_wave h s _ v y).mp hy)
  have hdom (q : OrderedEnergies) : ‖f q‖ ≤ ‖j q‖ ∧ ‖(g * f) q‖ ≤ ‖j q‖ := by
    have h₀ := q.2.1
    have h₁ : 1 ≤ 1 + q.1.2 := le_add_of_nonneg_right (h₀.trans q.2.2)
    have h₂ : q.1.1 ≤ 1 + q.1.2 := q.2.2.trans (le_add_of_nonneg_left zero_le_one)
    have hpos : 0 ≤ 1 + q.1.2 := zero_le_one.trans h₁
    simp only [f, g, j, Pi.mul_apply, QG.Spectral.powerSymbol, Real.rpow_natCast,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_nonneg h₀,
      abs_of_nonneg hpos, pow_succ]
    refine ⟨h₂.trans ?_, mul_le_mul_of_nonneg_left h₂ (pow_nonneg hpos _)⟩
    exact le_mul_of_one_le_left hpos (one_le_pow₀ h₁)
  obtain ⟨w, hw, _⟩ := QG.Spectral.graphOfDomination hf hj hY zero_le_one
    (ae_of_all _ fun q => by simpa only [one_mul] using (hdom q).1)
  obtain ⟨z, hz, hn⟩ := QG.Spectral.graphOfDomination (hg.mul hf) hj hY zero_le_one
    (ae_of_all _ fun q => by simpa only [one_mul] using (hdom q).2)
  have hZ := (QG.Spectral.graphProduct hf hg hw).mpr hz
  refine ⟨w, z, ?_, (S.joint_power_wave h s _ w z).mpr ((A.spectral_graph S hg w z).mp hZ), ?_⟩
  · exact (S.energy_graph (hbar := h) (f := fun e : ℝ => (e : ℂ)) (by fun_prop) v w).mpr
      ((A.spectral_graph S hf v w).mp hw)
  · simpa only [one_mul] using hn

end QG.Boson.Sectors
