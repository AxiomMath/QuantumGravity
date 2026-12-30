import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The cumulative first-zero weight on an installed finite body level
is the quadratic form of a positive contraction. -/

noncomputable section

open Filter Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical InnerProductSpace ENNReal Topology Matrix ComplexOrder

namespace QG.Scalar.Microscopic.StationaryFirstZeroEffect

open StationaryUpperResidence
open private zeroSlot_inner zeroSlot_idem upperStep_norm_le noZero_succ
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {d : Mesh s}

private abbrev Body := visitHilbert d x.H
private abbrev Past := visitBodySpace x H d (1 ≤ ·)
private abbrev Q := (1 - StationaryFirstArrival.terminalProjection (d := d) x H : Op (Body x))

variable (G : StationaryContactData d) (A : Allocation d)
  (F : Barrier) (B : ExteriorFallbackMargins d)

private def strictStep : Op (Body (d := d) x) :=
  (1 - zeroSlot x H 1).comp (upperStep x H G A F B)

private def zeroStep : Op (Body (d := d) x) :=
  (zeroSlot x H 1).comp (upperStep x H G A F B)

private theorem noZero_step (v : (Body (d := d) x).E) (n : ℕ) :
    noZero x H G A F B v (n + 1) = strictStep x H G A F B (noZero x H G A F B v n) := rfl

private theorem noZero_pow (v : (Body (d := d) x).E) (n : ℕ) :
    noZero x H G A F B v n = (strictStep x H G A F B ^ n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [noZero_step, ih, pow_succ', mul_apply_eq_comp]

private def lossMap (n : ℕ) : Op (Body (d := d) x) :=
  (zeroStep x H G A F B).comp (strictStep x H G A F B ^ n)

private theorem lossMap_apply (n : ℕ) (v : (Body (d := d) x).E) :
    lossMap x H G A F B n v = firstZero x H G A F B v n := by
  change zeroStep x H G A F B ((strictStep x H G A F B ^ n) v) = _
  rw [← noZero_pow]
  rfl

private theorem orthogonal_step (v : (Body (d := d) x).E) :
    ‖strictStep x H G A F B v‖ ^ 2 + ‖zeroStep x H G A F B v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let a := upperStep x H G A F B v
  let p := zeroSlot (d := d) x H 1
  have horth : ⟪p a, a - p a⟫_ℂ = 0 := by
    dsimp only [p]
    rw [zeroSlot_inner, map_sub, zeroSlot_idem, sub_self, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [show p a + (a - p a) = a by abel] at h
  change ‖a - p a‖ ^ 2 + ‖p a‖ ^ 2 ≤ ‖v‖ ^ 2
  rw [add_comm]
  rw [← pow_two, ← pow_two, ← pow_two] at h
  exact h.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (upperStep_norm_le x H G A F B v) 2)

/-- The physical first-zero masses and the final no-zero mass together
do not exceed the incident mass. Terminal projection is the only loss
in the per-visit inequality. -/
theorem firstZero_total_le (v : (Body (d := d) x).E) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖firstZero x H G A F B v n‖ ^ 2) +
      ‖noZero x H G A F B v N‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  induction N with
  | zero => simp [noZero]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, noZero_step]
    have h := orthogonal_step x H G A F B (noZero x H G A F B v N)
    have hs : zeroStep x H G A F B (noZero x H G A F B v N) =
        firstZero x H G A F B v N := rfl
    rw [hs, add_comm _ (‖firstZero x H G A F B v N‖ ^ 2)] at h
    exact (add_le_add_right h _).trans ih

include G A F B in
private theorem Q_norm_le (v : (Body (d := d) x).E) : ‖Q x H v‖ ≤ ‖v‖ := by
  have h := StationaryFirstArrival.arrival_energy x H G A F B v 0
  rw [Fin.sum_univ_one] at h
  change ‖Q x H v‖ ^ 2 + ‖StationaryFirstArrival.terminalProjection x H v‖ ^ 2 = ‖v‖ ^ 2 at h
  nlinarith [norm_nonneg (Q x H v), norm_nonneg v,
    sq_nonneg ‖StationaryFirstArrival.terminalProjection x H v‖]

private abbrev Labels (m : ℕ) := Fin (dimension d m)

private def incident (m : ℕ) (z : Labels (d := d) m → ℂ) : (Body (d := d) x).E :=
  ∑ i, z i • visitBody d x.H m i x.o

private theorem incident_gram (m : ℕ) (u v : Labels (d := d) m → ℂ) :
    ⟪incident x m u, incident x m v⟫_ℂ = dotProduct (star u) v := by
  rw [incident, incident, sum_inner]
  simp only [inner_smul_left, inner_sum, inner_smul_right, dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have ho : x.o = x.F.o := x.Q.vacuum
    rw [(visitBody d x.H m i).inner_map_map, ho, QG.Boson.vacuum_unit, mul_one, mul_comm]
    rfl
  · intro j _ hne
    rw [visitBody_separate d x.H m m i j (fun he => hne (Fin.ext (congrArg Prod.snd he).symm)), mul_zero, mul_zero]
  · simp

/-- Cumulative physical first-zero Gram matrix with the initial terminal
projection included, expressed on the original body basis. -/
def effect (initial N : ℕ) : Matrix (Labels (d := d) initial) (Labels (d := d) initial) ℂ :=
  fun i j => ∑ n ∈ Finset.range N,
    ⟪firstZero x H G A F B (Q x H (visitBody d x.H initial i x.o)) n,
      firstZero x H G A F B (Q x H (visitBody d x.H initial j x.o)) n⟫_ℂ

theorem effect_diagonal (initial N : ℕ) (i : Labels (d := d) initial) :
    (effect x H G A F B initial N i i).re =
      ∑ n ∈ Finset.range N, ‖firstZero x H G A F B (Q x H (visitBody d x.H initial i x.o)) n‖ ^ 2 := by
  change Complex.reCLM (∑ n ∈ Finset.range N,
    ⟪firstZero x H G A F B (Q x H (visitBody d x.H initial i x.o)) n,
      firstZero x H G A F B (Q x H (visitBody d x.H initial i x.o)) n⟫_ℂ) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (firstZero x H G A F B
    (Q x H (visitBody d x.H initial i x.o)) n)

/-- The normalized trace is the physical cumulative zero probability
on the uniform initial basis ensemble. -/
theorem effect_normalized_trace (initial N : ℕ) :
    (effect x H G A F B initial N).trace.re / (dimension d initial : ℝ) =
      (∑ i : Labels (d := d) initial, ∑ n ∈ Finset.range N,
        ‖firstZero x H G A F B (Q x H (visitBody d x.H initial i x.o)) n‖ ^ 2) /
          (dimension d initial : ℝ) := by
  congr 1
  change Complex.reCLM (∑ i : Labels (d := d) initial, effect x H G A F B initial N i i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => effect_diagonal x H G A F B initial N i

private theorem matrix_gram (initial N : ℕ) (u v : Labels (d := d) initial → ℂ) :
    dotProduct (star u) (effect x H G A F B initial N *ᵥ v) =
      ∑ n ∈ Finset.range N,
        ⟪firstZero x H G A F B (Q x H (incident x initial u)) n,
          firstZero x H G A F B (Q x H (incident x initial v)) n⟫_ℂ := by
  let a n i := lossMap x H G A F B n (Q x H (visitBody d x.H initial i x.o))
  simp only [incident, ← lossMap_apply, map_sum, map_smul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, dotProduct, Matrix.mulVec, Pi.star_apply, effect]
  change (∑ i, star (u i) * ∑ j, (∑ n ∈ Finset.range N, ⟪a n i, a n j⟫_ℂ) * v j) =
    ∑ n ∈ Finset.range N, ∑ j, v j * ∑ i, star (u i) * ⟪a n i, a n j⟫_ℂ
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem effect_hermitian (initial N : ℕ) :
    (effect x H G A F B initial N).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [effect, star_sum, RCLike.star_def, inner_conj_symm]

/-- The effect is positive in the finite level's matrix order. -/
theorem effect_pos (initial N : ℕ) : (effect x H G A F B initial N).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (effect_hermitian x H G A F B initial N)
  intro u
  rw [matrix_gram]
  exact Finset.sum_nonneg fun n _ => by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩

/-- The physical effect is bounded by the identity on the entire
initial body level, including arbitrary coherent combinations. -/
theorem effect_le_one (initial N : ℕ) : (1 - effect x H G A F B initial N).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (effect_hermitian x H G A F B initial N))
  intro u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, matrix_gram, ← incident_gram x initial u u]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum, ← RCLike.ofReal_sub]
  have h := firstZero_total_le x H G A F B (Q x H (incident x initial u)) N
  have hn := pow_le_pow_left₀ (norm_nonneg _) (Q_norm_le x H G A F B (incident x initial u)) 2
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h.trans hn)))


section InitialMixer

open private noZero_past q_past q_coordinate from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence

private theorem incident_past (m : ℕ) (z : Labels (d := d) m → ℂ) :
    incident x m z ∈ Past x H :=
  (Past x H).sum_mem fun j _ => (Past x H).smul_mem _
    (StationaryFirstArrival.initial_past x H m j)

private theorem incident_upper_bound (m : ℕ) (z : Labels (d := d) m → ℂ)
    (i : VisitBodyIndex d) (hi : m < i.1) : Q x H (incident x m z) i = 0 := by
  rw [q_coordinate x H (incident_past x H m z)]
  split
  · rfl
  · simp only [incident, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [visitBody_apply, lp.single_apply_ne _ _ _ (fun he => (Nat.ne_of_gt hi) (congrArg Sigma.fst he)),
      smul_zero]

/-- A change of initial mixer conjugates the cumulative first-zero
effect, provided the first nonzero output is right-mixed, the first
zero output retains its effect, and the physical vacuum-input contacts
at strictly lower levels are unchanged. -/
theorem effect_conjugate
    (G' : StationaryContactData d) (initial N : ℕ)
    (U : Matrix (Labels (d := d) initial) (Labels (d := d) initial) ℂ)
    (hstrict : ∀ z : Labels (d := d) initial → ℂ,
      strictStep x H G' A F B (Q x H (incident x initial z)) =
        strictStep x H G A F B (Q x H (incident x initial (U *ᵥ z))))
    (hzero : ∀ u v : Labels (d := d) initial → ℂ,
      ⟪zeroStep x H G' A F B (Q x H (incident x initial u)),
        zeroStep x H G' A F B (Q x H (incident x initial v))⟫_ℂ =
      ⟪zeroStep x H G A F B (Q x H (incident x initial (U *ᵥ u))),
        zeroStep x H G A F B (Q x H (incident x initial (U *ᵥ v)))⟫_ℂ)
    (hlower : ∀ v : (Body (d := d) x).E, v ∈ Past x H →
      (∀ i : VisitBodyIndex d, initial ≤ i.1 → v i = 0) →
      upperStep x H G' A F B v = upperStep x H G A F B v) :
    effect x H G' A F B initial N =
      Uᴴ * effect x H G A F B initial N * U := by
  have hl (z : Labels (d := d) initial → ℂ) (n : ℕ) :
      let v := Q x H (incident x initial z)
      upperStep x H G' A F B (noZero x H G' A F B v (n + 1)) =
        upperStep x H G A F B (noZero x H G' A F B v (n + 1)) := by
    dsimp only
    have hp := q_past x H (incident_past x H initial z)
    exact hlower _ (noZero_past x H G' A F B hp _) (fun i hi =>
      noZero_descent x H G' A F B hp initial (incident_upper_bound x H initial z) _ i (by omega))
  have hprefix (z : Labels (d := d) initial → ℂ) (n : ℕ) :
      noZero x H G' A F B (Q x H (incident x initial z)) (n + 1) =
        noZero x H G A F B (Q x H (incident x initial (U *ᵥ z))) (n + 1) := by
    induction n with
    | zero => exact hstrict z
    | succ n ih =>
      change (1 - zeroSlot x H 1) (upperStep x H G' A F B
          (noZero x H G' A F B (Q x H (incident x initial z)) (n + 1))) =
        (1 - zeroSlot x H 1) (upperStep x H G A F B
          (noZero x H G A F B (Q x H (incident x initial (U *ᵥ z))) (n + 1)))
      rw [hl z n, ih]
  let e (i : Labels (d := d) initial) : Labels (d := d) initial → ℂ :=
    fun j => if j = i then 1 else 0
  have he (i : Labels (d := d) initial) :
      incident x initial (e i) = visitBody d x.H initial i x.o := by
    unfold incident e
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have heU (i : Labels (d := d) initial) : U *ᵥ e i = fun j => U j i := by
    ext j
    simp [Matrix.mulVec, dotProduct, e]
  ext i j
  have hm : (Uᴴ * effect x H G A F B initial N * U) i j =
      dotProduct (star (U *ᵥ e i)) (effect x H G A F B initial N *ᵥ (U *ᵥ e j)) := by
    rw [heU, heU, mul_assoc, Matrix.mul_apply]
    rfl
  rw [hm, matrix_gram]
  change (∑ n ∈ Finset.range N,
    ⟪firstZero x H G' A F B (Q x H (visitBody d x.H initial i x.o)) n,
      firstZero x H G' A F B (Q x H (visitBody d x.H initial j x.o)) n⟫_ℂ) = _
  rw [← he i, ← he j]
  apply Finset.sum_congr rfl
  intro n _
  cases n with
  | zero => exact hzero (e i) (e j)
  | succ n =>
    have htail (z : Labels (d := d) initial → ℂ) :
        firstZero x H G' A F B (Q x H (incident x initial z)) (n + 1) =
          firstZero x H G A F B (Q x H (incident x initial (U *ᵥ z))) (n + 1) := by
      unfold firstZero
      rw [hl z n, hprefix z n]
    rw [htail, htail]

end InitialMixer


section ContactCoefficients

open private free_zeroSlot q_zeroSlot step_past q_coordinate from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence
open private slotProjection slotProjection_inner slotProjection_fixed visitSlotSpace_mono
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private slotColumns_total from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
private abbrev physicalGates (G : StationaryContactData d) := stationaryGatesWithExterior (F := F) G A B
private abbrev physicalSlot (G : StationaryContactData d) := visitPhysicalSlot x H d G.spacing_pos
private abbrev contact (G : StationaryContactData d) :=
  visitContact (physicalGates A F B G) (physicalSlot x H G)
private abbrev advance (G : StationaryContactData d) :=
  visitStep x H d G.spacing_pos (physicalGates A F B G)

private def keepSlot (skipZero : Bool) : Op (Body (d := d) x) :=
  if skipZero then 1 - zeroSlot x H 0 else 1

private theorem port_filter_inner (hs : 0 < spacing s) (skipZero : Bool) (ν : VisitSlotWord)
    (w : (visitPhysicalSlot x H d hs).rem.E) (u : (Body (d := d) x).E) (i : VisitBodyIndex d) :
    ⟪(visitPhysicalSlot x H d hs).V ν w, keepSlot x H skipZero u i⟫_ℂ =
      if skipZero = true ∧ ν = visitVacuumWord then 0
      else ⟪(visitPhysicalSlot x H d hs).V ν w, u i⟫_ℂ := by
  cases skipZero with
  | false => simp [keepSlot]
  | true =>
    let S := visitPhysicalSlot x H d hs
    let Z := visitSlotSpace x H d (· ≠ 0)
    change ⟪S.V ν w, u i - slotProjection x H d (· ≠ 0) (u i)⟫_ℂ =
      if true = true ∧ ν = visitVacuumWord then 0 else ⟪S.V ν w, u i⟫_ℂ
    rw [inner_sub_right, ← slotProjection_inner]
    by_cases hν : ν = visitVacuumWord
    · subst ν
      have hp : S.V visitVacuumWord w ∈ Z := by
        change S.V visitVacuumWord w ∈ (Z : Set x.H.E)
        rw [← visitSlotSpace_vacuum x H d hs]
        exact Set.mem_range_self w
      rw [(slotProjection_fixed x H d _ _).mpr hp]
      simp
    · have hp : slotProjection x H d (· ≠ 0) (S.V ν w) = 0 := by
        change Z.starProjection (S.V ν w) = 0
        apply (Z.starProjection_apply_eq_zero_iff).mpr
        apply (Z.mem_orthogonal _).mpr
        intro y hy
        change y ∈ (Z : Set x.H.E) at hy
        rw [← visitSlotSpace_vacuum x H d hs] at hy
        obtain ⟨z, rfl⟩ := hy
        exact S.orthogonal _ _ (Ne.symm hν) z w
      simp [hp, hν]

private theorem contact_column_right (G' : StationaryContactData d)
    (skipZero : Bool) (m : ℕ) (i : Labels (d := d) m) (a : Labels (d := d) m → ℂ)
    {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (· ≠ 0))
    (hC : ∀ b : Address, (skipZero = true → b.2.2 ≠ 0) →
      (physicalGates A F B G').C b (m, i.val, 0) =
        ∑ j, (physicalGates A F B G).C b (m, j.val, 0) * a j) :
    keepSlot x H skipZero (contact x H A F B G' (visitBody d x.H m i w)) =
      ∑ j, a j • keepSlot x H skipZero (contact x H A F B G (visitBody d x.H m j w)) := by
  let S := physicalSlot x H G
  have hw' : w ∈ Set.range (S.V visitVacuumWord) := by
    rw [visitSlotSpace_vacuum x H d G.spacing_pos]
    exact hw
  obtain ⟨u, rfl⟩ := hw'
  apply lp.ext
  funext q
  rcases q with ⟨l, k⟩
  rw [lp.coeFn_sum, Finset.sum_apply]
  apply eqByTotal (slotColumns_total x H d G.spacing_pos)
  rintro ⟨ν, y⟩
  change ⟪S.V ν y, keepSlot x H skipZero (contact x H A F B G'
      (visitBody d x.H m i (S.V visitVacuumWord u))) ⟨l, k⟩⟫_ℂ =
    ⟪S.V ν y, ∑ j, a j • keepSlot x H skipZero (contact x H A F B G
      (visitBody d x.H m j (S.V visitVacuumWord u))) ⟨l, k⟩⟫_ℂ
  rw [inner_sum]
  have hp (v : (Body (d := d) x).E) :
      ⟪S.V ν y, keepSlot x H skipZero v ⟨l, k⟩⟫_ℂ =
        if skipZero = true ∧ ν = visitVacuumWord then 0 else ⟪S.V ν y, v ⟨l, k⟩⟫_ℂ :=
    port_filter_inner x H G.spacing_pos skipZero ν y v ⟨l, k⟩
  simp only [inner_smul_right, hp]
  by_cases he : skipZero = true ∧ ν = visitVacuumWord
  · simp [he]
  · simp only [ite_eq_right he]
    have hC' := hC (l, k.val, ν.val) (fun h hn => he ⟨h, Subtype.ext hn⟩)
    have hrow (G₀ : StationaryContactData d) (j : Labels (d := d) m) :
        ⟪S.V ν y, contact x H A F B G₀ (visitBody d x.H m j (S.V visitVacuumWord u)) ⟨l, k⟩⟫_ℂ =
          (physicalGates A F B G₀).C (l, k.val, ν.val) (m, j.val, 0) * ⟪y, u⟫_ℂ := by
      have h := visitContact_matrix (physicalGates A F B G₀) S l m k j ν visitVacuumWord y u
      rw [visitBody_apply, lp.inner_single_left] at h
      exact h
    simp only [hrow]
    rw [hC', Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem physical_lower_congr (G' : StationaryContactData d) (initial : ℕ)
    (hC : ∀ m < initial, ∀ (i : Labels (d := d) m) b,
      (physicalGates A F B G').C b (m, i.val, 0) = (physicalGates A F B G).C b (m, i.val, 0))
    (v : (Body (d := d) x).E) (hv : v ∈ Past x H)
    (hv0 : ∀ i : VisitBodyIndex d, initial ≤ i.1 → v i = 0) :
    upperStep x H G' A F B v = upperStep x H G A F B v := by
  have he : contact x H A F B G' v = contact x H A F B G v := by
    let U₁ := unitaryOp (contact x H A F B G')
    let U₀ := unitaryOp (contact x H A F B G)
    have hs := lp.hasSum_single ENNReal.ofNat_ne_top v
    refine (U₁.hasSum hs).unique ((U₀.hasSum hs).congr_fun ?_)
    rintro ⟨m, i⟩
    by_cases hm : m < initial
    · have hw : v ⟨m, i⟩ ∈ visitSlotSpace x H d (· ≠ 0) :=
        visitSlotSpace_mono x H d (fun n hn => by omega) (hv ⟨m, i⟩)
      let a (j : Labels (d := d) m) : ℂ := if j = i then 1 else 0
      have hr := contact_column_right x H G A F B G' false m i a hw (fun b _ => by
        rw [hC m hm i b, Finset.sum_eq_single i]
        · simp [a]
        · intro j _ hj
          simp [a, hj]
        · simp)
      change contact x H A F B G' (visitBody d x.H m i (v ⟨m, i⟩)) =
        contact x H A F B G (visitBody d x.H m i (v ⟨m, i⟩))
      have hf (w : (Body (d := d) x).E) : keepSlot x H false w = w := rfl
      simp only [hf] at hr
      rw [hr, Finset.sum_eq_single i]
      · simp [a]
      · intro j _ hj
        simp [a, hj]
      · simp
    · have hm' : initial ≤ m := by omega
      have hz := hv0 ⟨m, i⟩ hm'
      simp only [hz, lp.single_zero, map_zero]
  change Q x H (visitFreeLift d (visitFree d x) (contact x H A F B G' v)) =
    Q x H (visitFreeLift d (visitFree d x) (contact x H A F B G v))
  rw [he]


private theorem Q_incident_eq (initial : ℕ) (hinit : ¬ (initial = 0 ∨ boundary d initial))
    (z : Labels (d := d) initial → ℂ) : Q x H (incident x initial z) = incident x initial z := by
  apply lp.ext
  funext i
  rw [q_coordinate x H (incident_past x H initial z)]
  split
  · rename_i hi
    have hne : i.1 ≠ initial := fun he => hinit (he ▸ hi)
    simp only [incident, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
    symm
    exact Finset.sum_eq_zero fun j _ => by
      rw [visitBody_apply, lp.single_apply_ne _ _ _ (fun he => hne (congrArg Sigma.fst he)), smul_zero]
  · rfl

private def spentNonzero (G : StationaryContactData d) : Op (Body (d := d) x) :=
  (1 - zeroSlot x H 1).comp (unitaryOp (advance x H A F B G))

private theorem spentNonzero_shift (G : StationaryContactData d) (v : (Body (d := d) x).E) :
    spentNonzero x H A F B G v =
      visitFreeLift d (visitFree d x) (keepSlot x H true (contact x H A F B G v)) := by
  apply lp.ext
  funext i
  let u := contact x H A F B G v i
  change visitFree d x u - slotProjection x H d (· ≠ 1) (visitFree d x u) =
    visitFree d x (u - slotProjection x H d (· ≠ 0) u)
  rw [map_sub, ← free_zeroSlot x H G.spacing_pos 0]
  rfl

private theorem strictStep_cut (G : StationaryContactData d) {v : (Body (d := d) x).E}
    (hv : v ∈ Past x H) : strictStep x H G A F B v = Q x H (spentNonzero x H A F B G v) := by
  let u := advance x H A F B G v
  change Q x H u - zeroSlot x H 1 (Q x H u) = Q x H (u - zeroSlot x H 1 u)
  rw [map_sub, q_zeroSlot x H G.spacing_pos _ (step_past x H G A F B hv)]

private theorem spentNonzero_right (G' : StationaryContactData d) (initial : ℕ)
    (U : Matrix (Labels (d := d) initial) (Labels (d := d) initial) ℂ)
    (hC : ∀ i : Labels (d := d) initial, ∀ b : Address, b.2.2 ≠ 0 →
      (physicalGates A F B G').C b (initial, i.val, 0) =
        ∑ j, (physicalGates A F B G).C b (initial, j.val, 0) * U j i)
    (z : Labels (d := d) initial → ℂ) :
    spentNonzero x H A F B G' (incident x initial z) =
      spentNonzero x H A F B G (incident x initial (U *ᵥ z)) := by
  let F₀ (G₀ : StationaryContactData d) :=
    (keepSlot x H true).comp (unitaryOp (contact x H A F B G₀))
  rw [spentNonzero_shift, spentNonzero_shift]
  apply congrArg (visitFreeLift d (visitFree d x))
  change F₀ G' (incident x initial z) = F₀ G (incident x initial (U *ᵥ z))
  simp only [incident, map_sum, map_smul]
  have ho : x.o ∈ visitSlotSpace x H d (· ≠ 0) := by
    have h := (StationaryFirstArrival.initial_past x H initial
      ⟨0, dimension_pos d initial⟩) ⟨initial, ⟨0, dimension_pos d initial⟩⟩
    rw [visitBody_apply, lp.single_apply_self] at h
    exact visitSlotSpace_mono x H d (fun n hn => by omega) h
  have he (i : Labels (d := d) initial) :
      F₀ G' (visitBody d x.H initial i x.o) =
        ∑ j, U j i • F₀ G (visitBody d x.H initial j x.o) :=
    contact_column_right x H G A F B G' true initial i (fun j => U j i) ho
      (fun b h => hC i b (h rfl))
  simp only [he, Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

private theorem zeroSlot_gram_sub (a b : (Body (d := d) x).E) :
    ⟪zeroSlot x H 1 a, zeroSlot x H 1 b⟫_ℂ =
      ⟪a,b⟫_ℂ - ⟪a - zeroSlot x H 1 a, b - zeroSlot x H 1 b⟫_ℂ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have h := zeroSlot_inner x H 1 a b
  have h' := zeroSlot_inner x H 1 (zeroSlot x H 1 a) b
  rw [zeroSlot_idem] at h'
  rw [← h, h']
  abel

/-- On an ordinary entrance level the installed contact's unitarity
preserves the zero effect under the same right mixing as its
nonempty emission columns. Lower vacuum-input contact columns
are kept fixed. -/
theorem effect_conjugate_of_contact_columns
    (G' : StationaryContactData d) (initial N : ℕ)
    (U : Matrix (Labels (d := d) initial) (Labels (d := d) initial) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Labels (d := d) initial) ℂ)
    (hinit : ¬ (initial = 0 ∨ boundary d initial))
    (hC : ∀ i : Labels (d := d) initial, ∀ b : Address, b.2.2 ≠ 0 →
      (physicalGates A F B G').C b (initial, i.val, 0) =
        ∑ j, (physicalGates A F B G).C b (initial, j.val, 0) * U j i)
    (hlower : ∀ m < initial, ∀ (i : Labels (d := d) m) b,
      (physicalGates A F B G').C b (m, i.val, 0) = (physicalGates A F B G).C b (m, i.val, 0)) :
    effect x H G' A F B initial N =
      Uᴴ * effect x H G A F B initial N * U := by
  have ho := spentNonzero_right x H G A F B G' initial U hC
  refine effect_conjugate x H G A F B G' initial N U ?_ ?_
    (physical_lower_congr x H G A F B G' initial hlower)
  · intro z
    rw [Q_incident_eq x H initial hinit, Q_incident_eq x H initial hinit,
      strictStep_cut x H A F B G' (incident_past x H initial z),
      strictStep_cut x H A F B G (incident_past x H initial (U *ᵥ z)), ho]
  · intro u v
    have hz (G₀ : StationaryContactData d) (z : Labels (d := d) initial → ℂ) :
        zeroStep x H G₀ A F B (Q x H (incident x initial z)) =
          zeroSlot x H 1 (advance x H A F B G₀ (incident x initial z)) := by
      change firstZero x H G₀ A F B (Q x H (incident x initial z)) 0 = _
      rw [firstZero_eq_uncompressed x H G₀ A F B (incident_past x H initial z)]
      change zeroSlot x H 1 (advance x H A F B G₀ (Q x H (incident x initial z))) = _
      rw [Q_incident_eq x H initial hinit]
    rw [hz, hz, hz, hz, zeroSlot_gram_sub x H, zeroSlot_gram_sub x H,
      (advance x H A F B G').inner_map_map, (advance x H A F B G).inner_map_map]
    change ⟪incident x initial u, incident x initial v⟫_ℂ -
        ⟪spentNonzero x H A F B G' (incident x initial u),
          spentNonzero x H A F B G' (incident x initial v)⟫_ℂ =
      ⟪incident x initial (U *ᵥ u), incident x initial (U *ᵥ v)⟫_ℂ -
        ⟪spentNonzero x H A F B G (incident x initial (U *ᵥ u)),
          spentNonzero x H A F B G (incident x initial (U *ᵥ v))⟫_ℂ
    rw [ho, ho, incident_gram, incident_gram]
    congr 1
    have hunitary : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunitary, Matrix.vecMul_one]

end ContactCoefficients


section FixedLowerMixers

open private chosenBlock vacuum_valid BlockAt.label BlockAt.gate ordinary_pos
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private actualExteriorBlocks exteriorBlocks stationaryGatesOfExterior
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorOverride

/-- Replace the initial level's mixer by the identity, holding all
other levels and the exterior installation inputs fixed. -/
def unmixedAt (G : StationaryContactData d) (initial : ℕ) : StationaryContactData d :=
  { G with
    mix := fun m => if m = initial then 1 else G.mix m
    unitary := fun m => by
      by_cases hm : m = initial
      · simp only [ite_eq_left hm]
        exact one_mem _
      · simpa only [ite_eq_right hm] using G.unitary m }

/-- Changing only the initial mixer leaves one common reference data
record for the entire family of initial mixers. -/
theorem unmixedAt_congr (initial : ℕ) {G G' : StationaryContactData d}
    (h : ∀ m ≠ initial, G.mix m = G'.mix m) : unmixedAt G initial = unmixedAt G' initial := by
  have hm : (unmixedAt G initial).mix = (unmixedAt G' initial).mix := by
    funext m
    by_cases he : m = initial
    · simp [unmixedAt, he]
    · simp [unmixedAt, he, h m he]
  cases G
  cases G'
  unfold unmixedAt at hm ⊢
  congr

private theorem fixed_vacuum_columns (G : StationaryContactData d) (initial m : ℕ)
    (hm : m ≠ initial) (i : Labels (d := d) m) (b : Address) :
    (physicalGates A F B (unmixedAt G initial)).C b (m, i.val, 0) =
      (physicalGates A F B G).C b (m,i.val,0) := by
  let G₀ := unmixedAt G initial
  let E₀ := exteriorBlocks (F := F) G₀ A (actualExteriorBlocks (F := F) G₀ B)
  let E := exteriorBlocks (F := F) G A (actualExteriorBlocks (F := F) G B)
  let a : Address := (m, i.val, 0)
  change E₀.C b a = E.C b a
  have ha : acceptable d m a := vacuum_valid d m i
  by_cases hb : acceptable d m b
  · rw [GateBlocks.C_at_charge _ hb ha, GateBlocks.C_at_charge _ hb ha]
    let T₀ := if he : exteriorFallback d m then actualExteriorBlocks (F := F) G₀ B m he
      else chosenBlock G₀ A F m
    let T := if he : exteriorFallback d m then actualExteriorBlocks (F := F) G B m he
      else chosenBlock G A F m
    change extendContact (BlockAt.label T₀) (BlockAt.gate T₀) b a =
      extendContact (BlockAt.label T) (BlockAt.gate T) b a
    have ht : T₀ = T := by
      by_cases he : exteriorFallback d m
      · simp only [T₀, T, dite_eq_left he]
        rfl
      · simp only [T₀, T, dite_eq_right he]
        unfold chosenBlock
        split
        · simp only [G₀, unmixedAt, ite_eq_right hm]
        · split
          · rfl
          · split
            · simp only [G₀, unmixedAt, ite_eq_right hm]
            · rfl
    rw [ht]
  · have h₀ : E₀.C b a = 0 := by
      by_contra hn
      exact hb (E₀.C_charge ha hn)
    have h₁ : E.C b a = 0 := by
      by_contra hn
      exact hb (E.C_charge ha hn)
    rw [h₀, h₁]

/-- With one installed ordinary entrance mixer, the physical
first-zero effect is conjugated by that mixer alone. All lower
contacts are literally the same in the reference installation. -/
theorem ordinary_effect_conjugate (initial N : ℕ) (hmain : main d initial ∨ lowRange d initial) :
    effect x H G A F B initial N =
      (G.mix initial)ᴴ * effect x H (unmixedAt G initial) A F B initial N * G.mix initial := by
  let G₀ := unmixedAt G initial
  have hn : ¬ (initial = 0 ∨ boundary d initial) := by
    rintro (hzero | hb)
    · exact (ordinary_pos G hmain).ne' hzero
    · rcases hmain with h | h
      · exact G.terminal_separate initial hb h
      · exact (not_lt_of_ge hb.2) h.1
  apply effect_conjugate_of_contact_columns x H G₀ A F B G initial N
    (G.mix initial) (G.unitary initial) hn
  · intro i b hb
    have hbase (j : Labels (d := d) initial) :
        (physicalGates A F B G₀).C b (initial, j.val, 0) = amplitude A F initial j.val b := by
      rw [(physicalGates A F B G₀).positive initial hmain j b hb]
      change (∑ r, amplitude A F initial r.val b * G₀.mix initial r j) = _
      rw [show G₀.mix initial = 1 by simp [G₀, unmixedAt], Finset.sum_eq_single j]
      · simp
      · intro k _ hne
        simp [hne]
      · simp
    rw [(physicalGates A F B G).positive initial hmain i b hb]
    simp only [hbase]
    rfl
  · intro m hm i b
    exact (fixed_vacuum_columns A F B G initial m (Nat.ne_of_lt hm) i b).symm

end FixedLowerMixers

/-- The surviving installed column at the integer-level cutoff is
bounded by the corresponding diagonal of the first-zero effect. -/
theorem installed_upper_le_effect (initial : ℕ) (i : Labels (d := d) initial) :
    ‖StationaryFirstArrival.upper x H G A F B (visitBody d x.H initial i x.o) (initial + 1)‖ ^ 2 ≤
      (effect x H G A F B initial (initial + 1) i i).re := by
  rw [effect_diagonal]
  exact installed_upper_le x H G A F B initial i

/-- The physical norm comparison in the form used by the Haar basis
diagonal estimate. The reference effect uses the same lower mixers. -/
theorem installed_upper_le_mixed_effect (initial : ℕ) (hmain : main d initial ∨ lowRange d initial)
    (i : Labels (d := d) initial) :
    ‖StationaryFirstArrival.upper x H G A F B (visitBody d x.H initial i x.o) (initial + 1)‖ ^ 2 ≤
      (((G.mix initial)ᴴ * effect x H (unmixedAt G initial) A F B initial (initial + 1) *
        G.mix initial) i i).re := by
  rw [← ordinary_effect_conjugate x H G A F B initial (initial + 1) hmain]
  exact installed_upper_le_effect x H G A F B initial i

end QG.Scalar.Microscopic.StationaryFirstZeroEffect
