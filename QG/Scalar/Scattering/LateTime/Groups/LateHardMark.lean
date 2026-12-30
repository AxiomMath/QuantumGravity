import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.SoftLimits.Packets.HardMarks
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand

/-! Each angularly weighted mark vanishes on sufficiently small dilations
of compact hard shells. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private markFraction_smul from QG.Scalar.Scattering.SoftLimits.Packets.HardMarks

private theorem lateHardMark_fraction_ge (T : Four) (hT : T ∈ futureCone) (k : Space3) :
    ‖k‖ / (2 * T.1) ≤ -minkowski T (nullVec k) / invariantMass T ^ 2 := by
  have ht : ‖T.2‖ < T.1 := hT
  have hE := (norm_nonneg _).trans_lt ht
  have hgap := sub_pos.mpr ht
  have hsum := add_pos_of_pos_of_nonneg hE (norm_nonneg T.2)
  have hm : invariantMass T ^ 2 = (T.1 - ‖T.2‖) * (T.1 + ‖T.2‖) := by
    rw [invariantMass_sq_of_future T ht]
    ring
  calc
    _ ≤ ‖k‖ / (T.1 + ‖T.2‖) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hsum (by linarith)
    _ = ((T.1 - ‖T.2‖) * ‖k‖) / invariantMass T ^ 2 := by
      rw [hm, mul_div_mul_left _ _ hgap.ne']
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simp only [minkowski, nullVec]
      nlinarith only [real_inner_le_norm T.2 k]

/-- One small-dilation threshold makes every mark vanish before weighting. -/
theorem late_hard_mark (A : CollisionData) (c : Constants) {P : Set (Shell 2)} {Q : Set (Shell 3)}
    (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ Q, total p = total q →
      ∀ (o : Bool) (w : ℝ → ℝ) i j, ActiveBands.weightedMark A c o w (a • p) (a • q) i j = 0 := by
  obtain ⟨hP, _, δ, hδ, hpMass, hqLeg, _⟩ := h
  have hcontinuous : Continuous (fun p : Shell 2 => (total p).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨M₀, hM₀⟩ := hP.bddAbove_image hcontinuous.continuousOn
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let B := δ / (2 * M)
  have hB : 0 < B := div_pos hδ (by positivity)
  have hsmall : ∀ᶠ a in 𝓝 (0 : ℝ), a * M / c.mass < 1 / 2 :=
    (show Continuous (fun a : ℝ => a * M / c.mass) by
      fun_prop).continuousAt.eventually_lt continuousAt_const (by norm_num)
  have henv : ∀ᶠ a in 𝓝 (0 : ℝ), envelope c (a * M) < B :=
    ((continuous_envelope c).comp (continuous_id.mul continuous_const)).continuousAt.eventually_lt
      continuousAt_const (by simpa [envelope] using hB)
  filter_upwards [eventually_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds,
    henv.filter_mono nhdsWithin_le_nhds] with a ha hsmall henv
  intro p hp q hq _ o w i j
  have ha_pos : 0 < a := ha
  have hm : 0 < invariantMass (total p) := hδ.trans_le (hpMass p hp).2
  have hT := ordinary_total_future_of_mass_pos p hm
  have hE : 0 < (total p).1 :=
    (norm_nonneg (total p).2).trans_lt (show ‖(total p).2‖ < (total p).1 from hT)
  have hEM : (total p).1 ≤ M := (hM₀ ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  let m := invariantMass (total (a • p))
  have hm_eq : m = a * invariantMass (total p) := by
    simp only [m, total_smul a ha_pos.le, invariantMass_smul a ha_pos.le]
  have hm_pos : 0 < m := hm_eq ▸ mul_pos ha_pos hm
  have hmM : m ≤ a * M :=
    hm_eq ▸ mul_le_mul_of_nonneg_left ((mass_le_lab_energy _ hT).trans hEM) ha_pos.le
  have ht : m / c.mass ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨div_pos hm_pos (planck_pos c),
      (div_le_div_of_nonneg_right hmM (planck_pos c).le).trans_lt hsmall⟩
  have ht4 : (m / c.mass) ^ 4 < B :=
    (pow_le_pow_left₀ ht.1.le (div_le_div_of_nonneg_right hmM (planck_pos c).le) 4).trans_lt
      ((le_max_left _ _).trans_lt henv)
  have hz4 : (c.vertex * m) ^ 4 < B :=
    (pow_le_pow_left₀ (mul_nonneg (vertex_pos c).le hm_pos.le)
      (mul_le_mul_of_nonneg_left hmM (vertex_pos c).le) 4).trans_lt
      ((le_max_right _ _).trans_lt henv)
  let ρ (l : Fin 3) := -minkowski (total (a • p)) (nullVec ((a • q) l)) / m ^ 2
  have hρ (l : Fin 3) : B ≤ ρ l := by
    dsimp only [ρ, m]
    rw [markFraction_smul a ha_pos]
    calc
      B ≤ ‖q l‖ / (2 * M) := div_le_div_of_nonneg_right ((hqLeg q hq).1 l) (by positivity)
      _ ≤ ‖q l‖ / (2 * (total p).1) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hEM (by norm_num))
      _ ≤ _ := lateHardMark_fraction_ge _ hT _
  have hratio (l : Fin 3) : A.ratio (m / c.mass) (ρ l) = 0 := by
    by_contra hn
    have hmem := (A.windows.2.2.2 _ ht).1 (subset_tsupport _ hn)
    exact (not_lt_of_ge hmem.2) (ht4.trans_le (hρ l))
  have hχ (l : Fin 3) : A.χ ((c.vertex * m) ^ 4 / ρ l) = 0 :=
    A.step.2.1 _ ((div_le_iff₀ (hB.trans_le (hρ l))).mpr (by
      rw [one_mul]
      exact hz4.le.trans (hρ l)))
  dsimp only [m, ρ] at hratio hχ
  have horiginal (l : Fin 3) (u v : Axis) : originalMark A c (a • p) (a • q) l u v = 0 :=
    originalMark_zero A c _ _ l u v (by simp only [originalWindow, hratio, mul_zero])
  have hwindow (l : Fin 3) : markedWindow A c (a • p) (a • q) l = 0 := by
    simp only [markedWindow, hχ, mul_zero, zero_mul]
  unfold ActiveBands.weightedMark
  refine Finset.sum_eq_zero fun l _ => ?_
  cases hspin : j l with
  | inr mode => simp [ActiveBands.markEntry, hspin]
  | inl axes =>
    rcases axes with ⟨u, v⟩
    simp [ActiveBands.markEntry, hspin, horiginal, hwindow]

end QG.Scalar.Scattering
