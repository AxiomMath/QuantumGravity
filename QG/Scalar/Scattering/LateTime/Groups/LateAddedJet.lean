import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.Collision.Occupation.MarkedPairDenominators
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity

/-! Cartesian first jets of the added mark on the conserving common rest shell. -/

noncomputable section
open Filter Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private LateTreeBound lateTree_constant lateTree_mul lateTree_enlarge lateTree_compact_jet
  TreePoint lateTreeLeg lateTree_leg_smooth lateTree_leg_norm_sub from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private LateOrdinaryRealBound lateOrdinary_ofReal_bound lateOrdinary_real_const lateOrdinary_real_add
  lateOrdinary_real_mul lateOrdinary_real_prod lateOrdinary_real_congr lateOrdinary_inv lateOrdinary_log
  lateOrdinary_chi lateOrdinarySquare lateOrdinary_square_continuous from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
open private squareMass_eq_compl_of_total_eq from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

local notation "I₅" => PairIndex 2 3

private def lateAddedEnergy (a : I₅) (z : TreePoint 2 3) : ℝ := ‖lateTreeLeg a z‖

private def lateAddedMass (z : TreePoint 2 3) : ℝ := (total z.1).1

private def lateAddedFloor (c : Constants) (δ : ℝ) : ℝ := min 1 (c.vertex^7/8) * δ^9

private theorem lateAdded_floor_pos (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    0 < lateAddedFloor c δ := by
  unfold lateAddedFloor
  positivity [vertex_pos c]

private theorem lateAdded_floor_le (c : Constants) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    lateAddedFloor c δ ≤ δ := by
  calc
    _ ≤ δ^9 := mul_le_of_le_one_left (pow_nonneg hδ.1.le _) (min_le_left _ _)
    _ ≤ δ^1 := pow_le_pow_of_le_one hδ.1.le hδ.2 (by decide)
    _ = δ := pow_one δ

private theorem lateAdded_window_transfer (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2)
    (z : TreePoint 2 3) (a : Fin 3) {m : ℝ} (hm : 0 < m)
    (hp : total z.1 = (m,0)) (hq : total z.2 = (m,0))
    (hw : markedWindow A c z.1 z.2 a ≠ 0) (B : Finset I₅) (hB : B ∈ internal I₅) :
    (c.vertex^7/8) * m^9 ≤ |lateOrdinarySquare B z| := by
  let t := c.vertex*m
  let L := 1 + Real.log (1/t)
  let ρ := markedRho z.1 z.2 a
  obtain ⟨hL, _, hρ₁, hPairs⟩ := marked_pair_mass_lower A c z.1 z.2 a hm hp hq hR hw
  change 1 ≤ L at hL
  change ρ < 1/16 at hρ₁
  have ht : 0 < t := mul_pos (vertex_pos c) hm
  have hMass : invariantMass (total z.1) = m := by rw [hp, invariantMass_rest _ hm.le]
  have hCuts := markedWindow_cuts A c z.1 z.2 a (hMass.symm ▸ hm) hw
  have htρ : t^6 ≤ ρ := by
    have h := hCuts.softLower.le
    rwa [markedZ, hMass] at h
  have hLog : L ≤ 1/t := by
    dsimp only [L]
    linarith only [Real.log_le_sub_one_of_pos (one_div_pos.mpr ht)]
  have hDen : 0 < 8*L := by linarith
  -- The soft cutoff gives six powers of the scale, and the log loses at most one.
  have hLower : (c.vertex^7/8) * m^9 ≤ m^2 * ρ / (8*L) := by
    calc
      _ = m^2 * t^6 / (8*(1/t)) := by
        dsimp only [t]
        field_simp
      _ ≤ m^2 * t^6 / (8*L) :=
        div_le_div_of_nonneg_left (by positivity) hDen
          (mul_le_mul_of_nonneg_left hLog (by norm_num))
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htρ (sq_nonneg _)) hDen.le
  have hPair (D : Finset I₅) (hD : D.card = 2) :
      (c.vertex^7/8) * m^9 ≤ |lateOrdinarySquare D z| := by
    refine hLower.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      hDen.le).trans (hPairs D hD))
    split <;> linarith
  have hCard : Fintype.card I₅ = 5 := by decide
  have hB' := (Finset.mem_filter.mp hB).2
  by_cases h2 : B.card = 2
  · exact hPair B h2
  · have h3 : B.card = 3 := by omega
    have hComp : Bᶜ.card = 2 := by rw [Finset.card_compl, hCard, h3]
    have he := squareMass_eq_compl_of_total_eq z.1 z.2 (hp.trans hq.symm) B
    have h := hPair Bᶜ hComp
    change _ ≤ |squareMass (signedLegs z.1 z.2) Bᶜ| at h
    change _ ≤ |squareMass (signedLegs z.1 z.2) B|
    rwa [he] at h

private def LateAddedRegular (δ : ℝ) (z : TreePoint 2 3) : Prop :=
  ‖z‖ ≤ 1 ∧ lateAddedMass z ∈ Icc δ 1 ∧ ∀ a, δ ≤ lateAddedEnergy a z

private def LateAddedDomain (c : Constants) (δ : ℝ) (z : TreePoint 2 3) : Prop :=
  LateAddedRegular δ z ∧ ∀ B ∈ internal I₅, lateAddedFloor c δ ≤ |lateOrdinarySquare B z|

private theorem lateAdded_energy_lipschitz (a : I₅) : LipschitzWith 1 (lateAddedEnergy a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  exact (abs_norm_sub_norm_le _ _).trans (lateTree_leg_norm_sub a x y)

private theorem lateAdded_mass_eq (z : TreePoint 2 3) :
    lateAddedMass z = lateAddedEnergy (.inl 0) z + lateAddedEnergy (.inl 1) z := by
  simp only [lateAddedMass, total, Fin.sum_univ_two, Prod.fst_add, nullVec,
    lateAddedEnergy, lateTreeLeg, Sum.elim_inl]

private theorem lateAdded_mass_continuous : Continuous lateAddedMass := by
  rw [show lateAddedMass =
    (fun z => lateAddedEnergy (.inl 0) z + lateAddedEnergy (.inl 1) z) from funext lateAdded_mass_eq]
  exact (lateAdded_energy_lipschitz (.inl 0)).continuous.add
    (lateAdded_energy_lipschitz (.inl 1)).continuous

private theorem lateAdded_energy_bound (a : I₅) :
    LateOrdinaryRealBound LateAddedRegular (lateAddedEnergy a) := by
  refine ⟨0, 1, zero_le_one, fun δ hδ z hz => ?_⟩
  have hn : 0 < ‖lateTreeLeg a z‖ := hδ.1.trans_le (hz.2.2 a)
  have hs : ContDiffAt ℝ 1 (lateAddedEnergy a) z :=
    (lateTree_leg_smooth a).contDiffAt.norm ℝ (norm_pos_iff.mp hn)
  rw [pow_zero, div_one]
  refine ⟨hs, ?_, ?_⟩
  · have h := lateTree_leg_norm_sub a z 0
    have he : lateTreeLeg a 0 = 0 := by cases a <;> rfl
    simpa only [he, sub_zero, lateAddedEnergy, Real.norm_of_nonneg (norm_nonneg _)] using h.trans
      (by simpa only [sub_zero] using hz.1)
  · simpa only [NNReal.coe_one] using
      norm_fderiv_le_of_lipschitz ℝ (x₀:=z) (lateAdded_energy_lipschitz a)

private theorem lateAdded_mass_bound : LateOrdinaryRealBound LateAddedRegular lateAddedMass := by
  rw [show lateAddedMass =
    (fun z => lateAddedEnergy (.inl 0) z + lateAddedEnergy (.inl 1) z) from funext lateAdded_mass_eq]
  exact lateOrdinary_real_add (lateAdded_energy_bound (.inl 0)) (lateAdded_energy_bound (.inl 1))

private theorem lateAdded_inverse_mass_bound :
    LateOrdinaryRealBound LateAddedRegular (fun z => (lateAddedMass z)⁻¹) :=
  lateOrdinary_inv lateAdded_mass_bound fun _ hδ z hz => by
    rw [abs_of_nonneg (hδ.1.trans_le hz.2.1.1).le]
    exact hz.2.1.1

private theorem lateAdded_inverse_energy_bound (a : I₅) :
    LateOrdinaryRealBound LateAddedRegular (fun z => (lateAddedEnergy a z)⁻¹) :=
  lateOrdinary_inv (lateAdded_energy_bound a) fun _ _ z hz => by
    change _ ≤ |‖lateTreeLeg a z‖|
    rw [abs_of_nonneg (norm_nonneg (lateTreeLeg a z))]
    exact hz.2.2 a

private theorem lateAdded_real_pow {f : TreePoint 2 3 → ℝ} (hf : LateOrdinaryRealBound LateAddedRegular f)
    (n : ℕ) : LateOrdinaryRealBound LateAddedRegular (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using lateOrdinary_real_const (S:=LateAddedRegular) 1
  | succ n ih => simpa only [pow_succ] using lateOrdinary_real_mul ih hf

private theorem lateAdded_raw_inner_bound (a b : I₅) :
    LateOrdinaryRealBound LateAddedRegular (fun z => ⟪lateTreeLeg a z, lateTreeLeg b z⟫_ℝ) := by
  let g (z : TreePoint 2 3) := ⟪lateTreeLeg a z, lateTreeLeg b z⟫_ℝ
  have hg : ContDiff ℝ 1 g := (lateTree_leg_smooth a).inner ℝ (lateTree_leg_smooth b)
  obtain ⟨C, hC, h⟩ := lateTree_compact_jet (isCompact_closedBall (0 : TreePoint 2 3) 1)
    isOpen_univ (subset_univ _) hg.contDiffOn
  refine ⟨0, C, hC, fun δ hδ z hz => ?_⟩
  have h' := h z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1)
  exact ⟨hg.contDiffAt, by simpa only [pow_zero, div_one] using h'.1,
    by simpa only [pow_zero, div_one] using h'.2⟩

private theorem lateAdded_direction_inner_bound (a b : I₅) :
    LateOrdinaryRealBound LateAddedRegular
      (fun z => ⟪unitDirection (lateTreeLeg a z), unitDirection (lateTreeLeg b z)⟫_ℝ) := by
  simpa only [unitDirection, lateAddedEnergy, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] using
    lateOrdinary_real_mul (lateOrdinary_real_mul (lateAdded_inverse_energy_bound b)
      (lateAdded_inverse_energy_bound a)) (lateAdded_raw_inner_bound a b)

private def lateAddedScale (c : Constants) (z : TreePoint 2 3) : ℝ := c.vertex * lateAddedMass z

private def lateAddedLog (c : Constants) (z : TreePoint 2 3) : ℝ :=
  1 + Real.log (1 / lateAddedScale c z)

private def lateAddedFraction (a : Fin 3) (z : TreePoint 2 3) : ℝ :=
  lateAddedEnergy (.inr a) z / lateAddedMass z

private def lateAddedAngular (A : CollisionData) (c : Constants) (a b : I₅) (z : TreePoint 2 3) : ℝ :=
  A.χ (lateAddedLog c z *
    (1 - ⟪unitDirection (lateTreeLeg a z), unitDirection (lateTreeLeg b z)⟫_ℝ))

private def lateAddedHard (A : CollisionData) (a : I₅) (z : TreePoint 2 3) : ℝ :=
  A.χ (12 * lateAddedEnergy a z / lateAddedMass z - 2)

private def lateAddedRestWindow (A : CollisionData) (c : Constants) (a : Fin 3) (z : TreePoint 2 3) : ℝ :=
  A.zeta (lateAddedScale c z / A.Rs) *
    A.χ (lateAddedFraction a z / (lateAddedScale c z)^6) *
    A.χ ((lateAddedScale c z)^4 / lateAddedFraction a z) *
    (∏ i : Fin 2, lateAddedHard A (.inl i) z * lateAddedAngular A c (.inr a) (.inl i) z) *
    ∏ j ∈ (Finset.univ : Finset (Fin 3)).erase a,
      lateAddedHard A (.inr j) z * lateAddedAngular A c (.inr a) (.inr j) z *
        ∏ i : Fin 2, lateAddedAngular A c (.inl i) (.inr j) z

private theorem lateAdded_window_eq (A : CollisionData) (c : Constants) (a : Fin 3)
    (z : TreePoint 2 3) {m : ℝ} (hm : 0 < m) (hp : total z.1 = (m,0)) :
    lateAddedRestWindow A c a z = markedWindow A c z.1 z.2 a := by
  have hm' : lateAddedMass z = m := congrArg Prod.fst hp
  have hρ : -minkowski (m, 0) (‖z.2 a‖, z.2 a) / m^2 = ‖z.2 a‖ / m := by
    simp only [minkowski, inner_zero_left, add_zero, neg_mul, neg_neg]
    field_simp
  simp only [lateAddedRestWindow, lateAddedScale, lateAddedFraction, lateAddedHard, lateAddedAngular,
    lateAddedLog, lateAddedEnergy, lateTreeLeg, Sum.elim_inl, Sum.elim_inr, hm',
    markedWindow, hp, invariantMass_rest m hm.le, rest_at_rest m hm, nullVec, hρ]

private theorem lateAdded_log_bound (c : Constants) :
    LateOrdinaryRealBound LateAddedRegular (lateAddedLog c) := by
  have hlog := lateOrdinary_log lateAdded_mass_bound (fun _ _ _ h => h.2.1)
  refine lateOrdinary_real_congr
    (lateOrdinary_real_add (lateOrdinary_real_const (1 - Real.log c.vertex))
      (lateOrdinary_real_mul (lateOrdinary_real_const (-1)) hlog)) ?_
  intro δ hδ z hz
  have hnear : ∀ᶠ y in 𝓝 z, 0 < lateAddedMass y :=
    lateAdded_mass_continuous.continuousAt.eventually (Ioi_mem_nhds (hδ.1.trans_le hz.2.1.1))
  filter_upwards [hnear] with y hy
  change (1 - Real.log c.vertex) + -1 * Real.log (lateAddedMass y) =
    1 + Real.log (1/(c.vertex*lateAddedMass y))
  rw [one_div, Real.log_inv, Real.log_mul (vertex_pos c).ne' hy.ne']
  ring

private theorem lateAdded_angular_bound (A : CollisionData) (c : Constants) (a b : I₅) :
    LateOrdinaryRealBound LateAddedRegular (lateAddedAngular A c a b) := by
  unfold lateAddedAngular
  simpa only [sub_eq_add_neg, neg_one_mul] using
    lateOrdinary_chi A (lateOrdinary_real_mul (lateAdded_log_bound c)
      (lateOrdinary_real_add (lateOrdinary_real_const 1)
        (lateOrdinary_real_mul (lateOrdinary_real_const (-1)) (lateAdded_direction_inner_bound a b))))

private theorem lateAdded_hard_bound (A : CollisionData) (a : I₅) :
    LateOrdinaryRealBound LateAddedRegular (lateAddedHard A a) := by
  unfold lateAddedHard
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using
    lateOrdinary_chi A (lateOrdinary_real_add
      (lateOrdinary_real_mul (lateOrdinary_real_mul (lateOrdinary_real_const 12)
        (lateAdded_energy_bound a)) lateAdded_inverse_mass_bound) (lateOrdinary_real_const (-2)))

private theorem lateAdded_window_bound (A : CollisionData) (c : Constants) (a : Fin 3) :
    LateOrdinaryRealBound LateAddedRegular (lateAddedRestWindow A c a) := by
  have hScale : LateOrdinaryRealBound LateAddedRegular (lateAddedScale c) :=
    lateOrdinary_real_mul (lateOrdinary_real_const c.vertex) lateAdded_mass_bound
  have hScaleInv : LateOrdinaryRealBound LateAddedRegular (fun z => (lateAddedScale c z)⁻¹) := by
    simpa only [lateAddedScale, mul_inv] using
      lateOrdinary_real_mul (lateOrdinary_real_const c.vertex⁻¹) lateAdded_inverse_mass_bound
  have hRho : LateOrdinaryRealBound LateAddedRegular (lateAddedFraction a) := by
    unfold lateAddedFraction
    simpa only [div_eq_mul_inv] using
      lateOrdinary_real_mul (lateAdded_energy_bound (.inr a)) lateAdded_inverse_mass_bound
  have hRhoInv : LateOrdinaryRealBound LateAddedRegular (fun z => (lateAddedFraction a z)⁻¹) := by
    have he : (fun z => (lateAddedFraction a z)⁻¹) =
        fun z => lateAddedMass z * (lateAddedEnergy (.inr a) z)⁻¹ := by
      funext z
      rw [lateAddedFraction, inv_div, div_eq_mul_inv]
    rw [he]
    exact lateOrdinary_real_mul lateAdded_mass_bound (lateAdded_inverse_energy_bound (.inr a))
  have hζ : LateOrdinaryRealBound LateAddedRegular (fun z => A.zeta (lateAddedScale c z / A.Rs)) := by
    have h := lateOrdinary_real_add (lateOrdinary_real_const 1) (lateOrdinary_real_mul
      (lateOrdinary_real_const (-1)) (lateOrdinary_chi A
        (lateOrdinary_real_mul (lateOrdinary_real_const (2/A.Rs)) hScale)))
    have he : (fun z => 1 + -1 * A.χ ((2/A.Rs)*lateAddedScale c z)) =
        fun z => A.zeta (lateAddedScale c z / A.Rs) := by
      funext z
      rw [CollisionData.zeta, neg_one_mul, sub_eq_add_neg]
      congr 3
      ring
    exact he ▸ h
  have h1 : LateOrdinaryRealBound LateAddedRegular
      (fun z => A.χ (lateAddedFraction a z / (lateAddedScale c z)^6)) := by
    simpa only [div_eq_mul_inv, inv_pow] using
      lateOrdinary_chi A (lateOrdinary_real_mul hRho (lateAdded_real_pow hScaleInv 6))
  have h2 : LateOrdinaryRealBound LateAddedRegular
      (fun z => A.χ ((lateAddedScale c z)^4 / lateAddedFraction a z)) := by
    simpa only [div_eq_mul_inv] using
      lateOrdinary_chi A (lateOrdinary_real_mul (lateAdded_real_pow hScale 4) hRhoInv)
  have hIncoming := lateOrdinary_real_prod (Finset.univ : Finset (Fin 2)) fun i _ =>
    lateOrdinary_real_mul (lateAdded_hard_bound A (.inl i)) (lateAdded_angular_bound A c (.inr a) (.inl i))
  have hOutgoing := lateOrdinary_real_prod ((Finset.univ : Finset (Fin 3)).erase a) fun j _ =>
    lateOrdinary_real_mul
      (lateOrdinary_real_mul (lateAdded_hard_bound A (.inr j)) (lateAdded_angular_bound A c (.inr a) (.inr j)))
      (lateOrdinary_real_prod (Finset.univ : Finset (Fin 2)) fun i _ =>
        lateAdded_angular_bound A c (.inl i) (.inr j))
  exact lateOrdinary_real_mul
    (lateOrdinary_real_mul (lateOrdinary_real_mul (lateOrdinary_real_mul hζ h1) h2) hIncoming) hOutgoing

private def lateAddedEntry (A : CollisionData) (c : Constants) (i : Spins 2) (j : Spins 3)
    (a : Fin 3) (z : TreePoint 2 3) : ℂ :=
  match j a with
  | .inr _ => 0
  | .inl _ =>
    if allScalar i ∧ (∀ b, b ≠ a → j b = sc) then 0
    else lateAddedRestWindow A c a z * treeEntry c z.1 z.2 i j / Real.sqrt 12

private theorem lateAdded_entry_eq (A : CollisionData) (c : Constants) (i : Spins 2) (j : Spins 3)
    (a : Fin 3) (z : TreePoint 2 3) {m : ℝ} (hm : 0 < m) (hp : total z.1 = (m,0)) :
    lateAddedEntry A c i j a z = markEntry A c false z.1 z.2 i j a := by
  rcases hja : j a with ⟨u,v⟩ | b <;>
    simp [lateAddedEntry, markEntry, hja, lateAdded_window_eq A c a z hm hp]

private theorem lateAdded_tree_bound (c : Constants) (i : Spins 2) (j : Spins 3) :
    LateTreeBound (LateAddedDomain c) (fun _ z => treeEntry c z.1 z.2 i j) := by
  obtain ⟨b, C, hC, h⟩ := late_tree_jet c 2 3
  let K := C/(min 1 (c.vertex^7/8))^b
  have hκ : 0 < min 1 (c.vertex^7/8) := by positivity [vertex_pos c]
  refine ⟨9*b, K, div_nonneg hC (pow_nonneg hκ.le _), fun δ hδ z hz => ?_⟩
  have hε : lateAddedFloor c δ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lateAdded_floor_pos c hδ.1, (lateAdded_floor_le c hδ).trans hδ.2⟩
  have hlegs := hz.1.2.2
  have hp : ‖z.1‖ ≤ 1 := (norm_fst_le z).trans hz.1.1
  have hq : ‖z.2‖ ≤ 1 := (norm_snd_le z).trans hz.1.1
  have hp' : C/(lateAddedFloor c δ)^b = K/δ^(9*b) := by
    simp only [lateAddedFloor, K, mul_pow, ← pow_mul, div_div]
  simpa only [hp'] using h _ hε z.1 z.2 hp hq
    (fun a => (lateAdded_floor_le c hδ).trans (hlegs (.inl a)))
    (fun a => (lateAdded_floor_le c hδ).trans (hlegs (.inr a))) hz.2 i j

private theorem lateAdded_entry_bound (A : CollisionData) (c : Constants) (i : Spins 2) (j : Spins 3)
    (a : Fin 3) : LateTreeBound (LateAddedDomain c) (fun _ z => lateAddedEntry A c i j a z) := by
  have hw : LateOrdinaryRealBound (LateAddedDomain c) (lateAddedRestWindow A c a) := by
    obtain ⟨b, C, hC, h⟩ := lateAdded_window_bound A c a
    exact ⟨b, C, hC, fun δ hδ z hz => h δ hδ z hz.1⟩
  let D : ℂ := Real.sqrt 12
  have hD : LateTreeBound (LateAddedDomain c) (fun _ _ => D⁻¹) :=
    lateTree_constant (norm_nonneg _) (fun _ _ => le_rfl)
  have h := lateTree_mul (lateTree_mul (lateOrdinary_ofReal_bound.mpr hw) (lateAdded_tree_bound c i j)) hD
  have h0 : LateTreeBound (LateAddedDomain c) (fun _ _ => 0) :=
    lateTree_constant (C:=0) le_rfl (fun _ _ => by simp)
  rcases hja : j a with ⟨u,v⟩ | b
  · by_cases hs : allScalar i ∧ (∀ b, b ≠ a → j b = sc)
    · simpa only [lateAddedEntry, hja, ite_eq_left hs] using h0
    · simpa only [lateAddedEntry, hja, ite_eq_right hs, div_eq_mul_inv, D] using h
  · simpa only [lateAddedEntry, hja] using h0

private theorem lateAdded_entry_zero_near (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2)
    (i : Spins 2) (j : Spins 3) (a : Fin 3) (z : TreePoint 2 3) {B : Finset I₅}
    (hB : B ∈ internal I₅) (ht : |lateOrdinarySquare B z| < (c.vertex^7/8)*lateAddedMass z^9) :
    ∀ᶠ y in 𝓝 z, ∀ M : ℝ, 0 < M → total y.1 = (M,0) → total y.2 = (M,0) →
      (0 : ℂ) = markEntry A c false y.1 y.2 i j a := by
  have hOpen : IsOpen {y : TreePoint 2 3 |
      |lateOrdinarySquare B y| < (c.vertex^7/8)*lateAddedMass y^9} :=
    isOpen_lt (continuous_abs.comp (lateOrdinary_square_continuous B))
      (continuous_const.mul (lateAdded_mass_continuous.pow 9))
  filter_upwards [hOpen.mem_nhds ht] with y hy
  intro M hM hp hq
  have hm : lateAddedMass y = M := congrArg Prod.fst hp
  have hw : markedWindow A c y.1 y.2 a = 0 := by
    by_contra hn
    have ht' := lateAdded_window_transfer A c hR y a hM hp hq hn B hB
    change |lateOrdinarySquare B y| < (c.vertex^7/8)*lateAddedMass y^9 at hy
    rw [hm] at hy
    exact (not_lt_of_ge ht') hy
  rcases hja : j a with ⟨u,v⟩ | b <;> simp [markEntry, hja, hw]

private theorem lateAdded_sum_bound {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    [PartialOrder α] [AddLeftMono α] (f : ι → α) (hf : ∀ j, 0 ≤ f j) (i : ι) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)

/-- The added mark has a local Cartesian extension on every conserving rest
pair, with polynomial bounds in the common mass and leg floor. -/
theorem late_added_jet (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (p : Shell 2) (q : Shell 3) (m : ℝ),
      total p = (m,0) → total q = (m,0) → m ∈ Icc δ 1 →
      (∀ a, δ ≤ ‖p a‖) → (∀ a, δ ≤ ‖q a‖) →
      ∀ (i : Spins 2) (j : Spins 3) (a : Fin 3), ∃ f : Shell 2 × Shell 3 → ℂ,
        (∀ᶠ z in 𝓝 (p,q), ∀ M : ℝ, 0 < M → total z.1 = (M,0) → total z.2 = (M,0) →
          f z = Canonical.ActiveBands.markEntry A c false z.1 z.2 i j a) ∧
        ContDiffAt ℝ 1 f (p,q) ∧ ‖f (p,q)‖ ≤ C/δ^b ∧ ‖fderiv ℝ f (p,q)‖ ≤ C/δ^b := by
  have h (ija : Spins 2 × Spins 3 × Fin 3) := lateAdded_entry_bound A c ija.1 ija.2.1 ija.2.2
  simp only [LateTreeBound] at h
  choose b C hC h using h
  let N := ∑ ija, b ija
  let K := ∑ ija, C ija
  have hK : 0 ≤ K := Finset.sum_nonneg fun ija _ => hC ija
  refine ⟨N, K, hK, fun δ hδ p q m hp hq hm hpf hqf i j a => ?_⟩
  let z : TreePoint 2 3 := (p,q)
  have hm' : lateAddedMass z = m := congrArg Prod.fst hp
  by_cases ht : ∀ B ∈ internal I₅, lateAddedFloor c δ ≤ |lateOrdinarySquare B z|
  · have hp₁ : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
      (shell_leg_norm_le_total p k).trans (by rw [hp]; exact hm.2)
    have hq₁ : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
      (shell_leg_norm_le_total q k).trans (by rw [hq]; exact hm.2)
    have hz : LateAddedDomain c δ z := by
      refine ⟨⟨max_le hp₁ hq₁, hm'.symm ▸ hm, ?_⟩, ht⟩
      rintro (b | b)
      · exact hpf b
      · exact hqf b
    obtain ⟨hS, hv, hd⟩ := h (i,j,a) δ hδ z hz
    have hb : b (i,j,a) ≤ N := lateAdded_sum_bound b (fun ija => Nat.zero_le (b ija)) (i,j,a)
    have hCK : C (i,j,a) ≤ K := lateAdded_sum_bound C hC (i,j,a)
    have hle : C (i,j,a)/δ^(b (i,j,a)) ≤ K/δ^N :=
      (lateTree_enlarge hδ (hC (i,j,a)) hb).trans
        (div_le_div_of_nonneg_right hCK (pow_nonneg hδ.1.le _))
    exact ⟨lateAddedEntry A c i j a,
      Filter.Eventually.of_forall (fun y _ hM hp' _ => lateAdded_entry_eq A c i j a y hM hp'),
      hS, hv.trans hle, hd.trans hle⟩
  · have hsmall : ∃ B ∈ internal I₅, |lateOrdinarySquare B z| < lateAddedFloor c δ := by
      by_contra! hn
      exact ht hn
    obtain ⟨B, hB, hsmall⟩ := hsmall
    have hfloor : lateAddedFloor c δ ≤ (c.vertex^7/8)*lateAddedMass z^9 := by
      rw [hm']
      exact mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hδ.1.le hm.1 9)
        (pow_nonneg hδ.1.le _) (div_nonneg (pow_nonneg (vertex_pos c).le 7) (by norm_num))
    have hKδ : 0 ≤ K/δ^N := div_nonneg hK (pow_nonneg hδ.1.le _)
    exact ⟨fun _ => 0, lateAdded_entry_zero_near A c hR i j a z hB (hsmall.trans_le hfloor),
      contDiffAt_const, by simpa only [norm_zero] using hKδ,
      by simpa only [fderiv_const_apply, norm_zero] using hKδ⟩

end QG.Scalar.Scattering
