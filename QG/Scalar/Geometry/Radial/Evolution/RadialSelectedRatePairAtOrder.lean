import QG.Scalar.Geometry.Radial.Regularity.RadialStrongProfileAtOrder
import QG.Scalar.Geometry.Radial.Regularity.RadialHigherRawRows
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedRatePair

/-! The compact-date Lebesgue L² rate pairing at every finite order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private radial_spatial_sqrt_weight from QG.Scalar.Geometry.Radial.Evolution.RadialLinearWeighted
open private bounded_factor_price finite_slot_price from QG.Scalar.Geometry.Radial.Evolution.RadialConjugationBudget

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} {m : ℕ}

private def baseSlot (c : Component) (b : Option Axis) : RadialEnergySlotSix :=
  ((⟨0, fun i => Fin.elim0 i⟩, c), b)

private abbrev slotWeight (A : Canonical.BH.Continuation g J) (t : ℝ)
    (i : RadialEnergySlot m) (x : Space3) : ℝ :=
  Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2)

private def rawPrincipal (A : Canonical.BH.Continuation g J) (t : ℝ)
    (k : Axis) (x : Space3) (i j : RadialEnergySlot m) : ℝ :=
  if i.1.1 = j.1.1 then radialRawPrincipalSix A t k x (baseSlot i.1.2 i.2) (baseSlot j.1.2 j.2)
  else 0

private def symmetricPrincipal (A : Canonical.BH.Continuation g J) (t : ℝ)
    (k : Axis) (x : Space3) : Matrix (RadialEnergySlot m) (RadialEnergySlot m) ℝ := fun i j =>
  if i.1.1 = j.1.1 then radialSymmetricPrincipalSix A t k x (baseSlot i.1.2 i.2) (baseSlot j.1.2 j.2)
  else 0

private theorem symmetricPrincipal_isSymm (A : Canonical.BH.Continuation g J) (t : ℝ)
    (k : Axis) (x : Space3) : (symmetricPrincipal (m := m) A t k x).IsSymm := by
  ext i j
  change symmetricPrincipal A t k x j i = symmetricPrincipal A t k x i j
  by_cases h : i.1.1 = j.1.1
  · simp only [symmetricPrincipal, ite_eq_left h, ite_eq_left h.symm]
    exact congrFun (congrFun (radialSymmetricPrincipalSix_isSymm A t k x)
      (baseSlot i.1.2 i.2)) (baseSlot j.1.2 j.2)
  · simp only [symmetricPrincipal, ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem principal_conjugation (A : Canonical.BH.Continuation g J) (t : ℝ)
    (k : Axis) (x : Space3) (i j : RadialEnergySlot m)
    (h : ∀ c a, 0 ≤ radialPrincipalWeight A t x c a) :
    slotWeight A t i x * rawPrincipal A t k x i j =
      symmetricPrincipal A t k x i j * slotWeight A t j x := by
  by_cases hEq : i.1.1 = j.1.1
  · simpa only [rawPrincipal, symmetricPrincipal, ite_eq_left hEq, slotWeight, baseSlot, Prod.fst, Prod.snd] using
      radial_principal_conjugation A t k x (baseSlot i.1.2 i.2) (baseSlot j.1.2 j.2) h
  · simp only [rawPrincipal, symmetricPrincipal, ite_eq_right hEq, mul_zero, zero_mul]

private theorem symmetricPrincipal_coefficients (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ D ≥ (0 : ℝ), ∃ N ≥ (0 : ℝ), ∀ t ∈ K, ∀ k (i j : RadialEnergySlot m),
      ContDiff ℝ 1 (fun x => symmetricPrincipal A t k x i j) ∧
      (∀ x, ‖symmetricPrincipal A t k x i j‖ ≤ D) ∧
      ∀ x, ‖partialD (fun y => symmetricPrincipal A t k y i j) k x‖ ≤ N := by
  obtain ⟨D,hD,N,hN,hP⟩ := radial_principal_coefficients_on_compact A hK
  refine ⟨D,hD,N,hN,fun t ht k i j => ?_⟩
  by_cases h : i.1.1 = j.1.1
  · simpa only [symmetricPrincipal, ite_eq_left h] using hP t ht k (baseSlot i.1.2 i.2) (baseSlot j.1.2 j.2)
  · simp only [symmetricPrincipal, ite_eq_right h]
    refine ⟨contDiff_const, fun x => ?_, fun x => ?_⟩
    · simpa only [norm_zero] using hD
    · simpa only [partialD, fderiv_const_apply, zero_apply, norm_zero] using hN

private theorem raw_profile_spatial {z : Amp} (hz : SmoothEnergy z) (i : RadialEnergySlot m) :
    ContDiff ℝ 1 (rawRadialProfile z i) ∧
      ∀ k, MemLp (partialD (rawRadialProfile z i) k) 2 volume := by
  rcases i with ⟨⟨⟨n, l⟩, c⟩, a⟩
  have hLen (k : Axis) : (k :: List.ofFn l).length ≤ m + 1 := by
    simp only [List.length_cons, List.length_ofFn]
    exact Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt)
  cases a with
  | none =>
    exact ⟨spatial_smooth (velocity_smooth_order hz c) _ 1,
      fun k => (radial_velocity_word_l2 (k :: List.ofFn l) (hLen k) hz c).1⟩
  | some a =>
    refine ⟨spatial_smooth (fun n => partialD_smooth (position_smooth_order hz c (n+1)) a) _ 1,
      fun k => ?_⟩
    simpa only [rawRadialProfile, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using
      (radial_position_word_l2 (m := m + 1) ((k :: List.ofFn l) ++ [a]) (by simp)
        (by simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hLen k)
        hz c).1

private theorem rawPrincipal_row_block (A : Canonical.BH.Continuation g J) (t : ℝ)
    (k : Axis) (x : Space3) (i j : RadialEnergySlot m) :
    rawPrincipal A t k x i j = if i.1 = j.1 then
      if i.2 = j.2 then (A.a t).2.2 k x
      else if (i.2 = none ∧ j.2 = some k) ∨ (j.2 = none ∧ i.2 = some k) then
        radialPrincipalWeight A t x j.1.2 j.2
      else 0
    else 0 := by
  rcases i with ⟨⟨l,c⟩,a⟩
  rcases j with ⟨⟨q,d⟩,b⟩
  by_cases hl : l = q <;> by_cases hc : c = d <;>
    simp [rawPrincipal, radialRawPrincipalSix, baseSlot, hl, hc]

private theorem rawPrincipal_row (A : Canonical.BH.Continuation g J) (t : ℝ)
    (u : RadialEnergySlot m → Function3) (x : Space3)
    (l : Σ n : Fin (m+1), Fin n.val → Axis) (c : Component) (b : Option Axis) :
    (∑ k, ∑ j, rawPrincipal A t k x ((l,c),b) j * partialD (u j) k x) =
      match b with
      | none => ∑ k, ((A.a t).2.2 k x * partialD (u ((l,c),none)) k x +
          radialPrincipalWeight A t x c (some k) * partialD (u ((l,c),some k)) k x)
      | some a => radialPrincipalWeight A t x c none * partialD (u ((l,c),none)) a x +
          ∑ k, (A.a t).2.2 k x * partialD (u ((l,c),some a)) k x := by
  have hBlock (k : Axis) :
      (∑ j, rawPrincipal A t k x ((l,c),b) j * partialD (u j) k x) =
        ∑ a : Option Axis, rawPrincipal A t k x ((l,c),b) ((l,c),a) * partialD (u ((l,c),a)) k x := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (l,c)]
    · intro j _ hj
      exact Finset.sum_eq_zero fun a _ => by
        simp [rawPrincipal_row_block, Ne.symm hj]
    · simp
  simp_rw [hBlock]
  cases b with
  | none =>
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_option, Finset.sum_eq_single k]
    · simp [rawPrincipal_row_block]
    · intro a _ ha
      simp [rawPrincipal_row_block, ha]
    · simp
  | some a =>
    simp only [Fintype.sum_option]
    have hGrad (k : Axis) :
        (∑ b : Axis, rawPrincipal A t k x ((l,c),some a) ((l,c),some b) *
          partialD (u ((l,c),some b)) k x) =
          (A.a t).2.2 k x * partialD (u ((l,c),some a)) k x := by
      rw [Finset.sum_eq_single a]
      · simp [rawPrincipal_row_block]
      · intro b _ hb
        simp [rawPrincipal_row_block, Ne.symm hb]
      · simp
    simp_rw [hGrad, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp [rawPrincipal_row_block]
    · intro k _ hk
      simp [rawPrincipal_row_block, Ne.symm hk]
    · simp

private theorem weighted_profile_spatial (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (hw : SmoothEnergy (toEnergy units w)) {D : ℝ}
    (hH : ∀ i : RadialEnergySlot m, ContDiff ℝ 1 (slotWeight A t i) ∧
      (∀ x, ‖slotWeight A t i x‖ ≤ D) ∧ ∀ k x, ‖partialD (slotWeight A t i) k x‖ ≤ D) :
    ∀ i : RadialEnergySlot m, ContDiff ℝ 1 (radialSymmetrizedProfile A t w i) ∧
      ∀ k, MemLp (partialD (radialSymmetrizedProfile A t w i) k) 2 volume := by
  intro i
  let u := rawRadialProfile (toEnergy units w) i
  have hu := raw_profile_spatial hw i
  refine ⟨(hH i).1.mul hu.1, fun k => ?_⟩
  have h1 := (bounded_factor_price (hH i).1.continuous.aestronglyMeasurable (hH i).2.1 (hu.2 k)).1
  have h2 := (bounded_factor_price ((partialD_smooth (m := 0) (hH i).1 k).continuous.aestronglyMeasurable)
    ((hH i).2.2 k) (rawRadialProfile_memLp hw i)).1
  apply (h1.add h2).ae_eq
  exact .of_forall fun x => by
    change slotWeight A t i x * partialD u k x + partialD (slotWeight A t i) k x * u x =
      partialD (fun y => slotWeight A t i y * u y) k x
    rw [partialD_mul ((hH i).1.differentiable one_ne_zero x) (hu.1.differentiable one_ne_zero x)]
    ring

private theorem weighted_equation_at_order (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (hw : SmoothEnergy (toEnergy units w))
    (R V : RadialEnergySlot m → PhysicalL2) {B D : ℝ} (hD : 0 ≤ D)
    (hPrice : ∀ i, ‖R i‖ ≤ B * xNorm m (toEnergy units w))
    (hV : ∀ i, ⇑(V i) =ᵐ[volume] fun x => slotWeight A t i x * (R i x + ∑ k, ∑ j,
      rawPrincipal A t k x i j * partialD (rawRadialProfile (toEnergy units w) j) k x))
    (hMargin : ∀ x c b, 0 ≤ radialPrincipalWeight A t x c b)
    (hH : ∀ i : RadialEnergySlot m, ContDiff ℝ 1 (slotWeight A t i) ∧
      (∀ x, ‖slotWeight A t i x‖ ≤ D) ∧ ∀ k x, ‖partialD (slotWeight A t i) k x‖ ≤ D)
    (hP : ∀ k (i j : RadialEnergySlot m), Continuous (fun x => symmetricPrincipal A t k x i j) ∧
      ∀ x, ‖symmetricPrincipal A t k x i j‖ ≤ D) :
    let C := D * B + (Fintype.card Axis : ℝ) * (Fintype.card (RadialEnergySlot m) : ℝ) * D ^ 2 * 2
    ∃ Q : RadialEnergySlot m → PhysicalL2,
      (∀ i, ⇑(V i) =ᵐ[volume] fun x => Q i x + ∑ k, ∑ j,
        symmetricPrincipal A t k x i j * partialD (radialSymmetrizedProfile A t w j) k x) ∧
      ∀ i, ‖Q i‖ ≤ C * xNorm m (toEnergy units w) := by
  intro C
  let z := toEnergy units w
  let u := rawRadialProfile (order := m) z
  let G := xNorm m z
  let F (i : RadialEnergySlot m) (k : Axis) (j : RadialEnergySlot m) (x : Space3) :=
    symmetricPrincipal A t k x i j * partialD (slotWeight A t j) k x * u j x
  have hu (j : RadialEnergySlot m) : lpNorm (u j) 2 volume ≤ 2 * G := by
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae (radial_raw_profile_clm_ae hw j), ← Lp.norm_def]
    exact ((radialRawProfileCLM j).le_opNorm _).trans
      (mul_le_mul (radial_raw_profile_clm_norm j) (coordinates_norm_le_xNorm (hw m)) (norm_nonneg _) (by norm_num))
  have hF (i : RadialEnergySlot m) (k : Axis) (j : RadialEnergySlot m) :
      MemLp (F i k j) 2 volume ∧ lpNorm (F i k j) 2 volume ≤ D ^ 2 * (2 * G) := by
    let f (x : Space3) := symmetricPrincipal A t k x i j * partialD (slotWeight A t j) k x
    have hf : Continuous f := (hP k i j).1.mul (partialD_smooth (m := 0) (hH j).1 k).continuous
    have hb (x : Space3) : ‖f x‖ ≤ D ^ 2 := by
      rw [show f x = _ from rfl, norm_mul, pow_two]
      exact mul_le_mul ((hP k i j).2 x) ((hH j).2.2 k x) (norm_nonneg _) hD
    obtain ⟨hM, hB⟩ := bounded_factor_price hf.aestronglyMeasurable hb (rawRadialProfile_memLp hw j)
    exact ⟨hM, hB.trans (mul_le_mul_of_nonneg_left (hu j) (sq_nonneg _))⟩
  let q (i : RadialEnergySlot m) (x : Space3) := slotWeight A t i x * R i x - ∑ k, ∑ j, F i k j x
  have hQ (i : RadialEnergySlot m) : ∃ h : MemLp (q i) 2 volume, ‖h.toLp (q i)‖ ≤ C * G := by
    obtain ⟨hS, hSP⟩ := finite_slot_price (fun k => finite_slot_price (hF i k))
    obtain ⟨hW, hWP⟩ := bounded_factor_price (hH i).1.continuous.aestronglyMeasurable (hH i).2.1 (Lp.memLp (R i))
    refine ⟨hW.sub hS, ?_⟩
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have hR : lpNorm (R i : Function3) 2 volume ≤ B * G := by
      rw [← toReal_eLpNorm, ← Lp.norm_def]
      exact hPrice i
    calc
      _ ≤ lpNorm (fun x => slotWeight A t i x * R i x) 2 volume +
          lpNorm (fun x => ∑ k, ∑ j, F i k j x) 2 volume :=
        lpNorm_sub_le hW (by norm_num)
      _ ≤ D * (B * G) + (Fintype.card Axis : ℝ) *
          ((Fintype.card (RadialEnergySlot m) : ℝ) * (D ^ 2 * (2 * G))) :=
        add_le_add (hWP.trans (mul_le_mul_of_nonneg_left hR hD)) hSP
      _ = C * G := by dsimp only [C]; ring
  choose hq hPriceQ using hQ
  refine ⟨fun i => (hq i).toLp (q i), ?_, hPriceQ⟩
  intro i
  filter_upwards [hV i, (hq i).coeFn_toLp] with x hVx hQx
  change _ = q i x at hQx
  rw [hVx, hQx, mul_add, Finset.mul_sum]
  have hS : (∑ k, ∑ j, symmetricPrincipal A t k x i j *
      partialD (radialSymmetrizedProfile A t w j) k x) =
        (∑ k, ∑ j, F i k j x) +
        (∑ k, slotWeight A t i x * ∑ j, rawPrincipal A t k x i j * partialD (u j) k x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * partialD (fun y => slotWeight A t j y * u j y) k x = _
    rw [partialD_mul ((hH j).1.differentiable one_ne_zero x)
      ((raw_profile_spatial hw j).1.differentiable one_ne_zero x), ← mul_assoc (slotWeight A t i x),
      principal_conjugation A t k x i j (hMargin x)]
    dsimp only [F]
    ring
  rw [hS]
  dsimp only [q]
  ring

/-- The weighted physical pairing with the selected affine generator is
bounded by the order-`m` state energy uniformly over compact dates. The
order-six affine identity identifies the same smooth rate at every order. -/
theorem radial_selected_rate_pair_bound_at_order (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ K, ∀ (w v : Amp),
      SmoothEnergy (toEnergy units w) → SmoothEnergy v →
      RadialAffinePhaseRate A t (toEnergy units w) (coordinates 6 v) →
      ∀ S : RadialEnergySlot m → PhysicalL2 →L[ℝ] PhysicalL2,
      (∀ i z, ⇑(S i z) =ᵐ[volume] fun x =>
        Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) * z x) →
      let U (i : RadialEnergySlot m) := S i (radialRawProfileCLM i (coordinates m (toEnergy units w)))
      |2 * ∑ i, ⟪U i,S i (radialRawProfileCLM i (coordinates m v))⟫_ℝ| ≤ L * ∑ i, ‖U i‖ ^ 2 := by
  obtain ⟨B, hB, hRows⟩ := radial_affine_physical_remainder A hK hm
  obtain ⟨m₀, hm₀, M₀, _, hMargins⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨a, ha, _, _, hNorm⟩ := radial_symmetrized_norm_comparison_at_order_on_compact A hK m
  obtain ⟨D₀, hD₀, hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨D₁, hD₁, N, hN, hPrincipal⟩ := symmetricPrincipal_coefficients A hK m
  let D := max D₁ (max (Real.sqrt M₀) (D₀ / (2 * Real.sqrt m₀)))
  have hD : 0 ≤ D := hD₁.trans (le_max_left _ _)
  let I : ℝ := Fintype.card (RadialEnergySlot m)
  have hI : 0 ≤ I := Nat.cast_nonneg _
  let C := D * B + (Fintype.card Axis : ℝ) * I * D ^ 2 * 2
  have hC : 0 ≤ C := by positivity
  refine ⟨1 + 3 * (N * I ^ 2) + I * C ^ 2 / a, by positivity, ?_⟩
  intro t ht w v hw hv hRate S hS U
  let V (i : RadialEnergySlot m) := S i (radialRawProfileCLM i (coordinates m v))
  have hU (i : RadialEnergySlot m) : ⇑(U i) =ᵐ[volume] radialSymmetrizedProfile A t w i := by
    filter_upwards [hS i (radialRawProfileCLM i (coordinates m (toEnergy units w))),
      radial_raw_profile_clm_ae hw i] with x h₁ h₂
    exact h₁.trans (congrArg (slotWeight A t i x * ·) h₂)
  have hH (i : RadialEnergySlot m) : ContDiff ℝ 1 (slotWeight A t i) ∧
      (∀ x, ‖slotWeight A t i x‖ ≤ D) ∧ ∀ k x, ‖partialD (slotWeight A t i) k x‖ ≤ D := by
    obtain ⟨hs, h₁, h₂⟩ := radial_spatial_sqrt_weight hm₀ hD₀
      ((hJets t ht).2 i.1.2 i.2) (fun x => hMargins t ht x i.1.2 i.2)
    exact ⟨hs, fun x => (h₁ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun k x => (h₂ k x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hP (k i j) : Continuous (fun x => symmetricPrincipal A t k x i j) ∧
      ∀ x, ‖symmetricPrincipal A t k x i j‖ ≤ D :=
    ⟨(hPrincipal t ht k i j).1.continuous,
      fun x => ((hPrincipal t ht k i j).2.1 x).trans (le_max_left _ _)⟩
  have hRaw (i : RadialEnergySlot m) : ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm m (toEnergy units w) ∧
      rawRadialProfile v i =ᵐ[volume] fun x => R x + ∑ k, ∑ j,
        rawPrincipal A t k x i j * partialD (rawRadialProfile (toEnergy units w) j) k x := by
    rcases i with ⟨⟨l,c⟩,b⟩
    have hl : (List.ofFn l.2).length ≤ m := by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ l.1.isLt
    obtain ⟨R, hR, hRep⟩ := hRows t ht hw hv hRate c b (List.ofFn l.2) hl
    refine ⟨R, hR, ?_⟩
    filter_upwards [hRep] with x hx
    have hEq : (∑ k, ∑ j, rawPrincipal A t k x ((l,c),b) j *
        partialD (rawRadialProfile (toEnergy units w) j) k x) =
          radialFrozenPhysicalRow A t (toEnergy units w) c b (List.ofFn l.2) x := by
      rw [rawPrincipal_row]
      cases b <;> rfl
    rw [hEq]
    change R x = rawRadialProfile v ((l,c),b) x -
      radialFrozenPhysicalRow A t (toEnergy units w) c b (List.ofFn l.2) x at hx
    linarith only [hx]
  choose R hPrice hR using hRaw
  have hV (i : RadialEnergySlot m) : ⇑(V i) =ᵐ[volume] fun x => slotWeight A t i x * (R i x + ∑ k, ∑ j,
      rawPrincipal A t k x i j * partialD (rawRadialProfile (toEnergy units w) j) k x) := by
    filter_upwards [hS i (radialRawProfileCLM i (coordinates m v)),
      radial_raw_profile_clm_ae hv i, hR i] with x h₁ h₂ h₃
    exact h₁.trans (congrArg (slotWeight A t i x * ·) (h₂.trans h₃))
  obtain ⟨Q, hEquation, hQ⟩ := weighted_equation_at_order A t w hw R V hD hPrice hV
    (fun x c b => hm₀.le.trans (hMargins t ht x c b).1) hH hP
  have hSpatial := weighted_profile_spatial A t w hw hH
  have hPair := radial_symmetric_rate_pair (symmetricPrincipal A t)
    (radialSymmetrizedProfile A t w) U V Q hN hU hEquation (symmetricPrincipal_isSymm A t)
    (fun k i j => (hPrincipal t ht k i j).1) (fun i => (hSpatial i).1)
    (fun i k => (hSpatial i).2 k) (fun k i j => (hPrincipal t ht k i j).2.1)
    (fun k i j => (hPrincipal t ht k i j).2.2)
  have hLow := (hNorm t ht w hw U hU).1
  have hEnergy : xNorm m (toEnergy units w) ^ 2 ≤ (∑ i, ‖U i‖ ^ 2) / a :=
    (le_div_iff₀ ha).2 (by rw [mul_comm]; exact hLow)
  have hBudget : (∑ i, ‖Q i‖ ^ 2) ≤ (I * C ^ 2 / a) * ∑ i, ‖U i‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : RadialEnergySlot m, (C * xNorm m (toEnergy units w)) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hQ i) 2
      _ = (I * C ^ 2) * xNorm m (toEnergy units w) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_assoc]
      _ ≤ (I * C ^ 2) * ((∑ i, ‖U i‖ ^ 2) / a) :=
        mul_le_mul_of_nonneg_left hEnergy (mul_nonneg hI (sq_nonneg _))
      _ = _ := by ring
  exact hPair.trans ((add_le_add le_rfl hBudget).trans_eq (by simp only [I, add_mul]))

end QG.Scalar.Geometry.Dirichlet
