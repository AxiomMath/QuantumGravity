import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCoarea

/-! Continuity of the physical marked window under a common total transport. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private continuousAt_shellAt_invariantMass from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
open private invariantMass_total_shellAt shellAt_leg_ne_zero_iff from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
open private restEnergy_eq from QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame

private theorem continuousAt_boost_joint {P : Four} (hP : P ∈ futureCone) (p : Four) :
    ContinuousAt (fun z : Four × Four => boostTo z.1 z.2) (P,p) := by
  have hm : 0 < invariantMass P := invariantMass_pos_of_future P hP
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have cM : Continuous (fun z : Four × Four => invariantMass z.1) := by
    unfold invariantMass minkowski
    fun_prop
  have ci : Continuous (fun z : Four × Four => ⟪z.1.2, z.2.2⟫_ℝ) :=
    continuous_fst.snd.inner continuous_snd.snd
  unfold boostTo
  refine (((continuous_fst.fst.mul continuous_snd.fst).add ci).continuousAt.div cM.continuousAt
    hm.ne').prodMk ?_
  have hcoef : ContinuousAt (fun z : Four × Four =>
      (z.2.1 + ⟪z.1.2,z.2.2⟫_ℝ / (z.1.1 + invariantMass z.1)) / invariantMass z.1) (P,p) :=
    (continuous_snd.fst.continuousAt.add (ci.continuousAt.div
      (continuous_fst.fst.add cM).continuousAt (add_pos hE hm).ne')).div cM.continuousAt hm.ne'
  exact continuous_snd.snd.continuousAt.add (hcoef.smul continuous_fst.snd.continuousAt)

private theorem continuousAt_rest_joint {P : Four} (hP : P ∈ futureCone) (p : Four) :
    ContinuousAt (fun z : Four × Four => rest z.1 z.2) (P,p) := by
  have hneg : (P.1, -P.2) ∈ futureCone := by simpa [futureCone, norm_neg] using hP
  have hf : Continuous (fun z : Four × Four => ((z.1.1, -z.1.2), z.2)) := by fun_prop
  exact (continuousAt_boost_joint hneg p).comp_of_eq hf.continuousAt rfl

private theorem continuousAt_unitDirection_of_ne_zero {p : Space3} (hp : p ≠ 0) :
    ContinuousAt unitDirection p := by
  unfold unitDirection
  exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hp)).smul continuous_id.continuousAt

/-- The complete added marked window is continuous on the positive
active chart with nonzero legs. The lab and active totals can differ. -/
theorem continuousAt_markedWindow_shellAt (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (hp : total p ∈ futureCone)
    (hp₀ : ∀ i, p i ≠ 0) (hq₀ : ∀ j, q j ≠ 0) (a : Fin 3)
    {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => markedWindow A c (shellAt p (invariantMass Q) Q)
      (shellAt q (invariantMass Q) Q) a) P := by
  let u (Q : Four) := shellAt p (invariantMass Q) Q
  let v (Q : Four) := shellAt q (invariantMass Q) Q
  let T (Q : Four) := total (u Q)
  let m (Q : Four) := invariantMass (T Q)
  let z (Q : Four) := c.vertex * m Q
  let ρ (Q : Four) := -minkowski (T Q) (nullVec (v Q a)) / (m Q)^2
  let N (Q : Four) (k : Space3) := rest (T Q) (nullVec k)
  have hTc : ContinuousAt T P := by
    have h : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
    exact h.continuousAt.comp (continuousAt_shellAt_invariantMass p hP)
  have hm : 0 < m P := by
    dsimp only [m, T, u]
    rw [invariantMass_total_shellAt p hP]
    exact mul_pos (invariantMass_pos_of_future P hP) (invariantMass_pos_of_future _ hp)
  have hTP : T P ∈ futureCone := ordinary_total_future_of_mass_pos (u P) hm
  have hmC : ContinuousAt m P := by
    have h : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
    exact h.continuousAt.comp hTc
  have hzC : ContinuousAt z P := continuousAt_const.mul hmC
  have hz : 0 < z P := mul_pos (vertex_pos c) hm
  have huC (i) : ContinuousAt (fun Q => u Q i) P :=
    (continuous_apply i).continuousAt.comp (continuousAt_shellAt_invariantMass p hP)
  have hvC (j) : ContinuousAt (fun Q => v Q j) P :=
    (continuous_apply j).continuousAt.comp (continuousAt_shellAt_invariantMass q hP)
  have hnull : Continuous nullVec := by unfold nullVec; fun_prop
  have hnC {g : Four → Space3} (hg : ContinuousAt g P) :
      ContinuousAt (fun Q => N Q (g Q)) P :=
    (continuousAt_rest_joint hTP (nullVec (g P))).comp_of_eq
      (hTc.prodMk (hnull.continuousAt.comp hg)) rfl
  have hn₀ {k : Space3} (hk : k ≠ 0) : (N P k).2 ≠ 0 := by
    let L := inverseBoost (pairBoost (T P) hTP)
    change momentumMap L k ≠ 0
    intro hz
    rw [← momentumMap_zero L] at hz
    exact hk (momentumMap_injective L hz)
  have hρC : ContinuousAt ρ P := by
    have hmi : Continuous (fun z : Four × Four => minkowski z.1 z.2) := by
      unfold minkowski
      fun_prop
    exact (hmi.continuousAt.comp (hTc.prodMk (hnull.continuousAt.comp (hvC a)))).neg.div
      (hmC.pow _) (pow_ne_zero _ hm.ne')
  have hρ : 0 < ρ P := by
    have hq : v P a ≠ 0 := (shellAt_leg_ne_zero_iff q hP a).mpr (hq₀ a)
    have ht := momentum_time_pos (inverseBoost (pairBoost (T P) hTP)) hq
    change 0 < (rest (T P) (nullVec (v P a))).1 at ht
    rw [restEnergy_eq _ hTP] at ht
    exact pos_of_mul_pos_right ht hm.le
  have hχ : Continuous A.χ := (A.smooth 0).continuous
  have hlog : ContinuousAt (fun Q => 1 + Real.log (1 / z Q)) P :=
    continuousAt_const.add ((continuousAt_const.div hzC hz.ne').log (div_ne_zero one_ne_zero hz.ne'))
  have hhard {g : Four → Space3} (hg : ContinuousAt g P) :
      ContinuousAt (fun Q => A.χ (12 * (N Q (g Q)).1 / m Q - 2)) P :=
    hχ.continuousAt.comp
      (((continuousAt_const.mul (hnC hg).fst).div hmC hm.ne').sub continuousAt_const)
  have hang {g h : Four → Space3} (hg : ContinuousAt g P) (hh : ContinuousAt h P)
      (hg₀ : g P ≠ 0) (hh₀ : h P ≠ 0) :
      ContinuousAt (fun Q => A.χ ((1 + Real.log (1/z Q)) *
        (1 - ⟪unitDirection (N Q (g Q)).2, unitDirection (N Q (h Q)).2⟫_ℝ))) P := by
    have hg' : ContinuousAt (fun Q => unitDirection (N Q (g Q)).2) P :=
      (continuousAt_unitDirection_of_ne_zero (hn₀ hg₀)).comp_of_eq (hnC hg).snd rfl
    have hh' : ContinuousAt (fun Q => unitDirection (N Q (h Q)).2) P :=
      (continuousAt_unitDirection_of_ne_zero (hn₀ hh₀)).comp_of_eq (hnC hh).snd rfl
    exact hχ.continuousAt.comp (hlog.mul (continuousAt_const.sub (hg'.inner hh')))
  have hu₀ (i) : u P i ≠ 0 := (shellAt_leg_ne_zero_iff p hP i).mpr (hp₀ i)
  have hv₀ (j) : v P j ≠ 0 := (shellAt_leg_ne_zero_iff q hP j).mpr (hq₀ j)
  have hzeta : ContinuousAt (fun Q => A.zeta (z Q / A.Rs)) P :=
    continuousAt_const.sub (hχ.continuousAt.comp (continuousAt_const.mul (hzC.div_const _)))
  have hs₁ := hχ.continuousAt.comp (hρC.div (hzC.pow 6) (pow_ne_zero _ hz.ne'))
  have hs₂ := hχ.continuousAt.comp ((hzC.pow 4).div hρC hρ.ne')
  have hpi := tendsto_finsetProd Finset.univ fun i _ =>
    (hhard (huC i)).mul (hang (hvC a) (huC i) (hv₀ a) (hu₀ i))
  have hpj := tendsto_finsetProd (Finset.univ.erase a) fun j _ =>
    ((hhard (hvC j)).mul (hang (hvC a) (hvC j) (hv₀ a) (hv₀ j))).mul
      (tendsto_finsetProd Finset.univ fun i _ => hang (huC i) (hvC j) (hu₀ i) (hv₀ j))
  exact (((hzeta.mul hs₁).mul hs₂).mul hpi).mul hpj

open private shellAt_eq_momentumMap treeRegular_momentumMap_smul
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
open private squareMass_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary

private theorem squareMass_eq_compl_of_total_eq (p : Shell 2) (q : Shell 3)
    (he : total p = total q) (D : Finset (PairIndex 2 3)) :
    squareMass (signedLegs p q) Dᶜ = squareMass (signedLegs p q) D := by
  have htotal : ∑ l, signedLegs p q l = 0 := by rw [signedLegs_sum_eq, he, sub_self]
  have hsum : ∑ l ∈ Dᶜ, signedLegs p q l = -(∑ l ∈ D, signedLegs p q l) := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_compl_add_sum, htotal]
  simp only [squareMass, hsum, minkowski, Prod.fst_neg, Prod.snd_neg, inner_neg_left,
    inner_neg_right, mul_neg, neg_mul, neg_neg]

private theorem treeRegular_of_markedWindow_ne_zero (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (a : Fin 3) (hp : total p ∈ futureCone) (he : total p = total q)
    (hw : markedWindow A c p q a ≠ 0) : (p,q) ∈ treeRegular 2 3 := by
  let L := inverseBoost (pairBoost (total p) hp)
  obtain ⟨h₁,h₂,hD⟩ := markedWindow_rest_regular A c p q a he (invariantMass_pos_of_future _ hp) hw
  change (∀ i, momentumMap L (p i) ≠ 0) at h₁
  change (∀ j, momentumMap L (q j) ≠ 0) at h₂
  change ∀ D : Finset (PairIndex 2 3), D.card = 2 →
    squareMass (signedLegs (momentumMap L ∘ p) (momentumMap L ∘ q)) D ≠ 0 at hD
  have hh (D : Finset (PairIndex 2 3)) (h : D.card = 2) :
      squareMass (signedLegs p q) D ≠ 0 := by
    have hh := hD D h
    rwa [ordinary_signedLegs_momentumMap, squareMass_lorentz] at hh
  refine ⟨⟨fun i hi => h₁ i (by change p i = 0 at hi; rw [hi, momentumMap_zero]), invariantMass_pos_of_future _ hp⟩,
    ⟨fun j hj => h₂ j (by change q j = 0 at hj; rw [hj, momentumMap_zero]), invariantMass_pos_of_future _ (he ▸ hp)⟩, ?_⟩
  intro D hD'
  by_cases h : D.card = 2
  · exact hh D h
  have hcard : Fintype.card (PairIndex 2 3) = 5 := by decide
  have hc : Dᶜ.card = 2 := by
    have hD'' := (Finset.mem_filter.mp hD').2
    rw [Finset.card_compl]
    omega
  rw [← squareMass_eq_compl_of_total_eq p q he D]
  exact hh Dᶜ hc

/-- The physical added mark is continuous under common boost and dilation
for each active conserving shape. Shapes excluded by the window contribute zero. -/
theorem continuousAt_addedMarkSlot_shellAt (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (hp : total p ∈ futureCone) (he : total p = total q)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => addedMarkSlot A c (shellAt p (invariantMass Q) Q)
      (shellAt q (invariantMass Q) Q) a i j) P := by
  by_cases hreg : (p,q) ∈ treeRegular 2 3
  · have htr : (shellAt p (invariantMass P) P, shellAt q (invariantMass P) P) ∈
        treeRegular 2 3 := by
      rw [shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP]
      exact treeRegular_momentumMap_smul _ (invariantMass_pos_of_future P hP) hreg
    have ht := (smooth_treeEntry c i j _ htr.1.1 htr.2.1.1 htr.2.2).continuousAt
    have hq := (continuousAt_shellAt_invariantMass p hP).prodMk
      (continuousAt_shellAt_invariantMass q hP)
    have hw := continuousAt_markedWindow_shellAt A c hp hreg.1.1 hreg.2.1.1 a hP
    rcases hj : j a with ⟨u,v⟩ | ⟨⟩
    · by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
      · simp only [addedMarkSlot, hj, ite_eq_left h, continuousAt_const]
      · simp only [addedMarkSlot, hj, ite_eq_right h]
        exact ((Complex.continuous_ofReal.continuousAt.comp hw).mul (ht.comp_of_eq hq rfl)).div_const _
    · simp only [addedMarkSlot, hj, continuousAt_const]
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [isOpen_futureCone.mem_nhds hP] with Q hQ
    let u := shellAt p (invariantMass Q) Q
    let v := shellAt q (invariantMass Q) Q
    have hm := invariantMass_pos_of_future Q hQ
    have htu : total u ∈ futureCone := ordinary_total_future_of_mass_pos u (by
      rw [invariantMass_total_shellAt p hQ]
      exact mul_pos hm (invariantMass_pos_of_future _ hp))
    have huv : total u = total v := by
      dsimp only [u, v]
      rw [shellAt_eq_momentumMap p hQ, shellAt_eq_momentumMap q hQ,
        ordinary_total_momentumMap, ordinary_total_momentumMap, total_smul _ hm.le,
        total_smul _ hm.le, he]
    have hw : markedWindow A c u v a = 0 := by
      by_contra hw
      have hr := treeRegular_of_markedWindow_ne_zero A c a htu huv hw
      apply hreg
      refine ⟨⟨fun i => (shellAt_leg_ne_zero_iff p hQ i).mp (hr.1.1 i),
        invariantMass_pos_of_future _ hp⟩, ⟨fun j => (shellAt_leg_ne_zero_iff q hQ j).mp (hr.2.1.1 j),
        invariantMass_pos_of_future _ (he ▸ hp)⟩, ?_⟩
      intro D hD hz
      have hb := hr.2.2 D hD
      apply hb
      change squareMass (signedLegs (shellAt p (invariantMass Q) Q) (shellAt q (invariantMass Q) Q)) D = 0
      rw [squareMass_shellAt p q hQ, hz, mul_zero]
    exact (addedMarkSlot_eq_zero_of_window_zero A c u v a i j hw).symm

end QG.Scalar.Scattering
