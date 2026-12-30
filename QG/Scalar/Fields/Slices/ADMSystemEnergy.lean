import QG.Scalar.Fields.Slices.ADMWaveSupport

/-! Energy and flux of a finite family with common ADM principal part. -/

noncomputable section

open Set
open scoped ContDiff InnerProductSpace Matrix

namespace QG.Scalar.Fields
open ScalarModel

def admWaveSystemEnergy {ι : Type*} [Fintype ι] (h : Mat3)
    (U : ι → ADMFirstOrderState) : ℝ :=
  ∑ i, admWaveEnergyPair h (U i) (U i)

def admWaveSystemFlux {ι : Type*} [Fintype ι] (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (U : ι → ADMFirstOrderState) (k : Axis) : ℝ :=
  ∑ i, admWaveFlux h N V (U i) k

theorem admWaveSystemEnergy_nonneg {ι : Type*} [Fintype ι] {h : Mat3} (hh : h.PosDef)
    (U : ι → ADMFirstOrderState) : 0 ≤ admWaveSystemEnergy h U :=
  Finset.sum_nonneg fun i _ => admWaveEnergy_nonneg hh (U i)

theorem admWaveSystemEnergy_eq_zero {ι : Type*} [Fintype ι] {h : Mat3} (hh : h.PosDef)
    {U : ι → ADMFirstOrderState} : admWaveSystemEnergy h U = 0 ↔ U = 0 := by
  rw [admWaveSystemEnergy, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => admWaveEnergy_nonneg hh (U i))]
  constructor
  · intro hzero
    funext i
    exact (admWaveEnergy_eq_zero hh).mp (hzero i (Finset.mem_univ i))
  · intro hz i _
    exact (admWaveEnergy_eq_zero hh).mpr (congrFun hz i)

/-- A uniform quadratic bound on block-pair terms controls their full sum.
The absolute value supplies either time orientation of the local balance. -/
theorem admWaveSystemEnergy_abs_coupling_le {ι : Type*} [Fintype ι] (h : Mat3)
    (U : ι → ADMFirstOrderState) (Q : ι → ι → ℝ) (B : ℝ)
    (hQ : ∀ i j, |Q i j| ≤ B / 2 *
      (admWaveEnergyPair h (U i) (U i) + admWaveEnergyPair h (U j) (U j))) :
    |∑ i, ∑ j, Q i j| ≤ (B * Fintype.card ι) * admWaveSystemEnergy h U := by
  let e (i : ι) := admWaveEnergyPair h (U i) (U i)
  calc
    _ ≤ ∑ i, |∑ j, Q i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |Q i j| := Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, B / 2 * (e i + e j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hQ i j
    _ = _ := by
      change (∑ i, ∑ j, B / 2 * (e i + e j)) = (B * Fintype.card ι) * ∑ i, e i
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring

theorem admWaveSystemFlux_ellipsoid {ι : Type*} [Fintype ι] {h : Mat3}
    (hh : h.PosDef) {N : ℝ} (hN : 0 ≤ N) (V : Axis → ℝ)
    (U : ι → ADMFirstOrderState) (T : Space3 →L[ℝ] Space3) (w z : Space3)
    (henclose : ∀ v : Space3, (fun k => v k) ∈ admVelocities h N V → ‖T (v-w)‖ ≤ 1) :
    ⟪z, T w⟫_ℝ * admWaveSystemEnergy h U -
        (∑ k, ⟪z, T (axis k)⟫_ℝ * admWaveSystemFlux h N V U k) ≤
      ‖z‖ * admWaveSystemEnergy h U := by
  unfold admWaveSystemEnergy admWaveSystemFlux
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k i => ⟪z, T (axis k)⟫_ℝ * admWaveFlux h N V (U i) k), ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => admWaveFlux_ellipsoid hh hN V (U i) T w z henclose

/-- The same enclosing ellipsoid controls every component with the common
ADM principal part. The bulk bound is on the total energy. -/
theorem adm_wave_system_vanishes_in_ellipsoid {ι : Type*} [Fintype ι] {h : Four → Mat3}
    {N : Function4} {V : Four → Axis → ℝ} {U : Four → ι → ADMFirstOrderState}
    (T : Space3 →L[ℝ] Space3) (w y : Space3) {a b C δ κ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (hκ : 0 < κ) (hT : ∀ z, κ * ‖z‖ ≤ ‖T z‖)
    (hh : ∀ t ∈ Icc a b, ∀ x, (h (t,x)).PosDef)
    (hN : ∀ t ∈ Ico a b, ∀ x, 0 ≤ N (t,x))
    (hinit : ∀ x, ‖waveEllipsoidOffset T w y b (a,x)‖ < δ + (b-a) → U (a,x) = 0)
    (henclose : ∀ t ∈ Ico a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) →
      ∀ v : Space3, (fun k => v k) ∈ admVelocities (h (t,x)) (N (t,x)) (V (t,x)) →
        ‖T (v-w)‖ ≤ 1) :
    let E : Function4 := fun p => admWaveSystemEnergy (h p) (U p)
    let F : Axis → Function4 := fun k p => admWaveSystemFlux (h p) (N p) (V p) (U p) k
    ContDiff ℝ 1 E → (∀ k, ContDiff ℝ 1 (F k)) →
    (∀ t ∈ Ico a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) →
      d4 E 0 (t,x) + ∑ k, partialD (fun z => F k (t,z)) k x ≤ C * E (t,x)) →
    ∀ t ∈ Icc a b, ∀ x, ‖waveEllipsoidOffset T w y b (t,x)‖ < δ + (b-t) → U (t,x) = 0 := by
  intro E F hE hF hbulk t ht x hx
  apply (admWaveSystemEnergy_eq_zero (hh t ht x)).mp
  exact wave_energy_vanishes_in_ellipsoid T w y hab hδ hκ hT hE hF
    (fun s hs z => admWaveSystemEnergy_nonneg (hh s hs z) _)
    (fun z hz => (admWaveSystemEnergy_eq_zero (hh a ⟨le_rfl,hab⟩ z)).mpr (hinit z hz))
    hbulk (fun s hs z hz => admWaveSystemFlux_ellipsoid (hh s (Ico_subset_Icc_self hs) z)
      (hN s hs z) _ _ T w _ (henclose s hs z hz)) t ht x hx

end QG.Scalar.Fields
