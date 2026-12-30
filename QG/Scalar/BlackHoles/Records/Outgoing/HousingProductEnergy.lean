import QG.Scalar.BlackHoles.Records.Outgoing.TensorWaveCoherent
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! The physical housing split is additive on the full ordinary energy graph. -/

noncomputable section

open MeasureTheory Filter
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel QG.Recognition QG.Boson QG.Scalar.Scattering QG.Canonical.BH.Driven

open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

private theorem housing_total_time_split {a b n : ℕ} (he : a + b = n)
    (π : Equiv.Perm (Fin n)) (hbar : ℝ) (k : Shell n) :
    (freeTotal hbar (shellParts he π k).1).1 + (freeTotal hbar (shellParts he π k).2).1 =
      (freeTotal hbar k).1 := by
  subst n
  simp only [freeTotal_time, shellParts, Function.comp_apply, Fin.cast_eq_self]
  rw [← Fin.sum_univ_add (a := a) (b := b) (fun i => hbar * ‖k (π i)‖)]
  exact Equiv.sum_comp π (fun i => hbar * ‖k i‖)

private theorem housing_tensorWave_energy {c : Constants} {x : Realized c}
    {a a' b b' : x.H.E}
    (ha : Graph x.F.energy.operator a a') (hb : Graph x.F.energy.operator b b') (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume,
      tensorWave a' b n k + tensorWave a b' n k =
        ((freeTotal c.hbar k).1 : ℂ) • tensorWave a b n k := by
  have haW := (fock_energy_graph_wave x.F freqMeas a a').mp ha
  have hbW := (fock_energy_graph_wave x.F freqMeas b b').mp hb
  have hp (m : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
      ∀ᵐ k : Shell n ∂volume,
        let e := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
        let z := shellParts e π k
        x.F.wave m.val a' z.1 = ((freeTotal c.hbar z.1).1 : ℂ) • x.F.wave m.val a z.1 ∧
          x.F.wave (n-m.val) b' z.2 =
            ((freeTotal c.hbar z.2).1 : ℂ) • x.F.wave (n-m.val) b z.2 := by
    let e := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
    let P := (shellParts_preserving e π).quasiMeasurePreserving
    exact (P.ae (Measure.quasiMeasurePreserving_fst.ae (haW m.val))).and
      (P.ae (Measure.quasiMeasurePreserving_snd.ae (hbW (n-m.val))))
  filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (hp m)] with k hk
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorWave]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  let e := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
  rw [← mul_add, mul_left_comm, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply congrArg (fun z : ℂ => ((Real.sqrt (n.choose m.val) : ℂ) / n.factorial) * z)
  refine Finset.sum_congr rfl fun π _ => ?_
  let head := fun i : Fin m.val => Fin.cast e (Fin.castAdd (n-m.val) i)
  let tail := fun i : Fin (n-m.val) => Fin.cast e (Fin.natAdd m.val i)
  let z := shellParts e π k
  change x.F.wave m.val a' z.1 (j ∘ π ∘ head) * x.F.wave (n-m.val) b z.2 (j ∘ π ∘ tail) +
    x.F.wave m.val a z.1 (j ∘ π ∘ head) * x.F.wave (n-m.val) b' z.2 (j ∘ π ∘ tail) = _
  have hw₁ := congrFun (hk m π).1 (j ∘ π ∘ head)
  have hw₂ := congrFun (hk m π).2 (j ∘ π ∘ tail)
  rw [hw₁, hw₂]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← housing_total_time_split e π c.hbar k, Complex.ofReal_add]
  change _ = (_) * (x.F.wave m.val a z.1 (j ∘ π ∘ head) * x.F.wave (n-m.val) b z.2 (j ∘ π ∘ tail))
  ring

/-- Additivity on the actual frequency split, without a restriction on either occupation number. -/
theorem housingFrequencySplit_energy_graph {c : Constants} (x : Realized c) (R : ℝ)
    {a a' : (housingHighFock x R).E} {b b' : (housingLowFock x R).E}
    (ha : Graph x.F.energy.operator (a : x.H.E) (a' : x.H.E))
    (hb : Graph x.F.energy.operator (b : x.H.E) (b' : x.H.E)) :
    Graph x.F.energy.operator ((housingFrequencySplit x R).pair a b)
      ((housingFrequencySplit x R).pair a' b + (housingFrequencySplit x R).pair a b') := by
  let J := housingFrequencySplit x R
  apply (fock_energy_graph_wave x.F freqMeas _ _).mpr
  intro n
  filter_upwards [(housingSectors x).wave_add n (J.pair a' b) (J.pair a b'),
    housingFrequencySplit_wave x R a' b n, housingFrequencySplit_wave x R a b' n,
    housingFrequencySplit_wave x R a b n, housing_tensorWave_energy ha hb n]
    with k hadd h₁ h₂ h₃ hE
  change x.F.wave n (J.pair a' b + J.pair a b') k =
    x.F.wave n (J.pair a' b) k + x.F.wave n (J.pair a b') k at hadd
  change x.F.wave n (J.pair a' b + J.pair a b') k = _
  rw [hadd, h₁, h₂, h₃]
  exact hE

end QG.Scalar.Records
