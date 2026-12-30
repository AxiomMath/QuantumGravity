import QG.Scalar.Scattering.Shifts.HardShiftTransport
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity

/-! The literal hard-shift spin transport at zero recoil and under common dilation. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private boostTo_scale_total from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private hardShiftRestLeg_spatial_ne_zero from QG.Scalar.Scattering.Shifts.HardShiftTransport
open private hardShift_nullBoostEnergy_pos from QG.Scalar.Scattering.Shifts.HardShiftScreen
open private continuousAt_boost_joint from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity

private theorem flipped_future {P : Four} (hP : P ∈ futureCone) :
    (P.1, -P.2) ∈ futureCone := by
  change ‖-P.2‖ < P.1
  rwa [norm_neg]

private theorem restLeg_boostEnergy_pos (P : Four) (hP : P ∈ futureCone)
    (n : Angle) (j : Fin 2) : 0 < (boostTo P (restLeg P n.val j)).1 := by
  have hnull : restLeg P n.val j = nullVec (restLeg P n.val j).2 :=
    hardShiftRestLeg_eq_nullVec P hP n j
  rw [hnull]
  exact hardShift_nullBoostEnergy_pos P hP (hardShiftRestLeg_spatial_ne_zero P hP n j)

private theorem screenBoost_roundTrip (P : Four) (hP : P ∈ futureCone) (k : Four)
    (hk : k.1 ≠ 0) (hk' : (boostTo P k).1 ≠ 0) (v : Space3) :
    screenBoost P k (screenBoost (P.1, -P.2) (boostTo P k) v) = v := by
  let w := screenBoost (P.1, -P.2) (boostTo P k) v
  let ratio := (rest P (0, v)).1 / k.1
  have hw : (0, w) = rest P (0, v) - ratio • k := by
    apply Prod.ext
    · change (0 : ℝ) = (rest P (0, v)).1 - ((rest P (0, v)).1 / k.1) * k.1
      rw [div_mul_cancel₀ _ hk, sub_self]
    · change (rest P (0, v)).2 - ((rest P (0, v)).1 / (rest P (boostTo P k)).1) •
        (rest P (boostTo P k)).2 = (rest P (0, v)).2 - ratio • k.2
      rw [rest_boostTo P hP]
  have hb : boostTo P (0, w) = (0, v) - ratio • boostTo P k := by
    rw [hw]
    change (pairBoost P hP).L (rest P (0, v) - ratio • k) = _
    rw [map_sub, map_smul]
    change boostTo P (rest P (0, v)) - ratio • boostTo P k = _
    rw [boostTo_rest P hP]
  change screenBoost P k w = v
  simp only [screenBoost, hb, Prod.snd_sub, Prod.smul_snd, Prod.fst_sub, Prod.smul_fst,
    smul_eq_mul, zero_sub]
  rw [neg_div, mul_div_cancel_right₀ _ hk', neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem turn_self_eq (n v : Space3) : turn n n v = v := by simp [turn]

/-- When the mark vanishes and the two axes coincide, the literal transport
returns every spatial input vector. -/
theorem hardShiftTransport_zero (P : Four) (hP : P ∈ futureCone)
    (n : Angle) (j : Fin 2) (v : Space3) :
    hardShiftTransport P (invariantMass P, 0) P n n j v = v := by
  have hm := invariantMass_pos_of_future P hP
  have hleg : restLeg (invariantMass P, 0) n.val j = restLeg P n.val j := by
    simp only [restLeg, invariantMass_rest _ hm.le]
  have hscreen (k : Four) (w : Space3) : screenBoost (invariantMass P, 0) k w = w := by
    simp [screenBoost, boostTo_at_rest hm]
  simp only [hardShiftTransport, hleg, turn_self_eq, boostTo_at_rest hm, hscreen]
  exact screenBoost_roundTrip P hP (restLeg P n.val j)
    (half_pos hm).ne' (restLeg_boostEnergy_pos P hP n j).ne' v

private theorem restLeg_scale {a : ℝ} (ha : 0 < a) (P : Four) (n : Angle) (j : Fin 2) :
    restLeg (a • P) n.val j = a • restLeg P n.val j := by
  have hm := invariantMass_smul a ha.le P
  apply Prod.ext
  · simp only [restLeg, Prod.smul_fst, smul_eq_mul, hm, mul_div_assoc]
  · fin_cases j
    · change (invariantMass (a • P) / 2) • n.val = a • ((invariantMass P / 2) • n.val)
      rw [hm, smul_smul, mul_div_assoc]
    · change (-invariantMass (a • P) / 2) • n.val = a • ((-invariantMass P / 2) • n.val)
      rw [hm, smul_smul, ← mul_div_assoc, mul_neg]

private theorem screenBoost_scale {a : ℝ} (ha : 0 < a) (P : Four) (hP : P ∈ futureCone)
    (k : Four) (v : Space3) : screenBoost (a • P) (a • k) v = screenBoost P k v := by
  have hcoef (x y : ℝ) : (x / (a * y)) * a = x / y := by
    rw [mul_comm _ a, ← mul_div_assoc, mul_div_mul_left _ _ ha.ne']
  simp only [screenBoost, boostTo_scale_total ha P hP, boostTo_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, smul_smul, hcoef]

/-- A positive common dilation changes the momenta while preserving the
literal hard-shift spin transport. -/
theorem hardShiftTransport_smul {a : ℝ} (ha : 0 < a) (S Q P : Four)
    (hS : S ∈ futureCone) (hQ : Q ∈ futureCone) (hP : P ∈ futureCone)
    (n₀ n : Angle) (j : Fin 2) (v : Space3) :
    hardShiftTransport (a • S) (a • Q) (a • P) n₀ n j v = hardShiftTransport S Q P n₀ n j v := by
  have hflip : ((a • S).1, -(a • S).2) = a • ((S.1, -S.2) : Four) := by
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_neg]
  simp only [hardShiftTransport, hflip, restLeg_scale ha,
    boostTo_scale_total ha S hS, boostTo_scale_total ha Q hQ, boostTo_smul,
    screenBoost_scale ha (S.1, -S.2) (flipped_future hS), screenBoost_scale ha Q hQ,
    screenBoost_scale ha P hP]

private theorem tendsto_transport_boost {α : Type*} {l : Filter α} {P k : α → Four}
    {P₀ k₀ : Four} (hP : Tendsto P l (𝓝 P₀)) (hk : Tendsto k l (𝓝 k₀))
    (ht : P₀ ∈ futureCone) : Tendsto (fun x => boostTo (P x) (k x)) l (𝓝 (boostTo P₀ k₀)) :=
  (continuousAt_boost_joint ht k₀).tendsto.comp (hP.prodMk_nhds hk)

private theorem tendsto_transport_screen {α : Type*} {l : Filter α} {P k : α → Four}
    {v : α → Space3} {P₀ k₀ : Four} {v₀ : Space3} (hP : Tendsto P l (𝓝 P₀))
    (hk : Tendsto k l (𝓝 k₀)) (hv : Tendsto v l (𝓝 v₀)) (ht : P₀ ∈ futureCone)
    (hne : (boostTo P₀ k₀).1 ≠ 0) :
    Tendsto (fun x => screenBoost (P x) (k x) (v x)) l (𝓝 (screenBoost P₀ k₀ v₀)) := by
  have hA := tendsto_transport_boost hP ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hv) ht
  have hB := tendsto_transport_boost hP hk ht
  exact hA.snd_nhds.sub ((hA.fst_nhds.div hB.fst_nhds hne).smul hB.snd_nhds)

private theorem tendsto_transport_restLeg {α : Type*} {l : Filter α} {P : α → Four}
    {u : α → Space3} {P₀ : Four} {u₀ : Space3} (hP : Tendsto P l (𝓝 P₀))
    (hu : Tendsto u l (𝓝 u₀)) (j : Fin 2) :
    Tendsto (fun x => restLeg (P x) (u x) j) l (𝓝 (restLeg P₀ u₀ j)) := by
  have hmass : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have hm := hmass.continuousAt.tendsto.comp hP
  have hhalf := hm.div_const 2
  fin_cases j
  · exact hhalf.prodMk_nhds (hhalf.smul hu)
  · exact hhalf.prodMk_nhds ((hm.neg.div_const 2).smul hu)

private theorem tendsto_transport_turn {α : Type*} {l : Filter α} {a b v : α → Space3}
    {a₀ b₀ v₀ : Space3} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hv : Tendsto v l (𝓝 v₀)) (hne : 1 + ⟪a₀, b₀⟫_ℝ ≠ 0) :
    Tendsto (fun x => turn (a x) (b x) (v x)) l (𝓝 (turn a₀ b₀ v₀)) := by
  have hskew {w : α → Space3} {w₀ : Space3} (hw : Tendsto w l (𝓝 w₀)) :
      Tendsto (fun x => ⟪a x, w x⟫_ℝ • b x - ⟪b x, w x⟫_ℝ • a x) l
        (𝓝 (⟪a₀, w₀⟫_ℝ • b₀ - ⟪b₀, w₀⟫_ℝ • a₀)) :=
    ((ha.inner hw).smul hb).sub ((hb.inner hw).smul ha)
  have hcoef := (tendsto_const_nhds.add (ha.inner hb)).inv₀ hne
  exact (hv.add (hskew hv)).add (hcoef.smul (hskew (hskew hv)))

/-- Along any filter, the literal spin transport tends to the identity at
the zero-recoil configuration with matching axes. -/
theorem hardShiftTransport_tendsto {α : Type*} {l : Filter α} (P : Four)
    (hP : P ∈ futureCone) (n : Angle) (j : Fin 2) (v : Space3)
    (S Q T : α → Four) (n₀ n' : α → Angle)
    (hS : Tendsto S l (𝓝 P)) (hQ : Tendsto Q l (𝓝 (invariantMass P, 0)))
    (hT : Tendsto T l (𝓝 P)) (hn₀ : Tendsto n₀ l (𝓝 n)) (hn' : Tendsto n' l (𝓝 n)) :
    Tendsto (fun x => hardShiftTransport (S x) (Q x) (T x) (n₀ x) (n' x) j v) l (𝓝 v) := by
  let R : Four := (invariantMass P, 0)
  let a := restLeg P n.val j
  let b := restLeg R n.val j
  have hm := invariantMass_pos_of_future P hP
  have hR : R ∈ futureCone := by
    change ‖(0 : Space3)‖ < invariantMass P
    simpa using hm
  have hfl := hS.fst_nhds.prodMk_nhds hS.snd_nhds.neg
  have hu₀ := continuous_subtype_val.continuousAt.tendsto.comp hn₀
  have hu := continuous_subtype_val.continuousAt.tendsto.comp hn'
  have ha := tendsto_transport_restLeg hS hu₀ j
  have hb := tendsto_transport_restLeg hQ hu j
  have hSa := tendsto_transport_boost hS ha hP
  have hQb := tendsto_transport_boost hQ hb hR
  have hEa : (boostTo (P.1, -P.2) (boostTo P a)).1 ≠ 0 := by
    change (rest P (boostTo P a)).1 ≠ 0
    rw [rest_boostTo P hP]
    exact (half_pos hm).ne'
  have hw := tendsto_transport_screen hfl hSa (tendsto_const_nhds (x := v))
    (flipped_future hP) hEa
  have hdiag : 1 + ⟪n.val, n.val⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp n.property]
    norm_num
  have hz := tendsto_transport_turn hu₀ hu hw hdiag
  have hEb : (boostTo R b).1 ≠ 0 := (restLeg_boostEnergy_pos R hR n j).ne'
  have ht := tendsto_transport_screen hQ hb hz hR hEb
  have hE : (boostTo P (boostTo R b)).1 ≠ 0 := by
    have hleg : b = a := by simp only [b, a, R, restLeg, invariantMass_rest _ hm.le]
    rw [show boostTo R b = b from boostTo_at_rest hm b, hleg]
    exact (restLeg_boostEnergy_pos P hP n j).ne'
  have hresult := tendsto_transport_screen hT hQb ht hP hE
  change Tendsto _ l (𝓝 (hardShiftTransport P (invariantMass P, 0) P n n j v)) at hresult
  rwa [hardShiftTransport_zero P hP] at hresult

end QG.Scalar.Scattering
