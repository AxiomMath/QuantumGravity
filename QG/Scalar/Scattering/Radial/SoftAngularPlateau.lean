import QG.Scalar.Scattering.SoftLimits.Packets.SoftLastBlock
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
import QG.Scalar.Scattering.Radial.RadialHardDilation
import QG.Scalar.Scattering.SoftLimits.Packets.HardTest

/-! Eventual removal of the angular masks under the anisotropic soft dilation. -/

noncomputable section
open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private continuousAt_rest_joint continuousAt_unitDirection_of_ne_zero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private nullVec_smul from QG.Scalar.Scattering.SoftLimits.Packets.Hard
open private directionFactor nullDifferenceMass from QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private rest_smul_total from QG.Scalar.Scattering.Radial.RadialHardDilation

private theorem markedAngle_pos_of_pairing {p : Shell 2} (hp : total p ∈ futureCone)
    {x y : Space3} (hxy : minkowski (nullVec x) (nullVec y) ≠ 0) :
    0 < markedAngle p x y := by
  let L := inverseBoost (pairBoost (total p) hp)
  have hnegative := lt_of_le_of_ne (minkowski_null_nonpos x y) hxy
  have hmetric := L.metric (nullVec x) (nullVec y)
  rw [← hmetric, momentum_null, momentum_null, directionFactor] at hnegative
  change -(‖momentumMap L x‖ * ‖momentumMap L y‖ * markedAngle p x y) < 0 at hnegative
  exact pos_of_mul_pos_right (neg_lt_zero.mp hnegative) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem markedAngle_pos_smul {p : Shell 2} (hp : total p ∈ futureCone)
    {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (x y : Space3) :
    markedAngle (a • p) (b • x) (e • y) = markedAngle p x y := by
  have hrest (f : ℝ) (q : Four) : rest (total p) (f • q) = f • rest (total p) q :=
    boostTo_smul ((total p).1, -(total p).2) f q
  simp only [markedAngle, total_smul a ha.le, rest_smul_total ha hp, nullVec_smul b hb.le,
    nullVec_smul e he.le, hrest, Prod.smul_snd, unitDirection_pos_smul b hb,
    unitDirection_pos_smul e he]

private theorem signed_soft_pairing_ne_zero {s : Space3} (hs : s ≠ 0) {t : Four}
    (hg : t.1 - ⟪t.2, unitDirection s⟫_ℝ ≠ 0) : minkowski t (nullVec s) ≠ 0 := by
  have hnorm := norm_ne_zero_iff.mpr hs
  have hdir : ‖s‖ • unitDirection s = s := by
    rw [unitDirection, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have he : minkowski t (nullVec s) = -‖s‖ * (t.1 - ⟪t.2, unitDirection s⟫_ℝ) := by
    change -t.1 * ‖s‖ + ⟪t.2, s⟫_ℝ = _
    calc
      _ = -t.1 * ‖s‖ + ‖s‖ * ⟪t.2, unitDirection s⟫_ℝ := by
        rw [← real_inner_smul_right, hdir]
      _ = _ := by ring
  rw [he]
  exact mul_ne_zero (neg_ne_zero.mpr hnorm) hg

/-- On a convergent anisotropic packet, a conserving hard limit and four
nonzero soft gaps make every factor of the last angular mask eventually one. -/
theorem softAngularPlateau (A : CollisionData) (c : Constants)
    {U V : Set (Shell 2)} (hUV : Hard U V)
    {ι : Type*} {d : Filter ι} {a : ι → ℝ} {p : ι → Shell 2} {k : ι → Shell 3}
    {u : Shell 2} {v : Shell 3}
    (ha : Tendsto a d (𝓝[>] 0)) (hp : Tendsto p d (𝓝 u)) (hk : Tendsto k d (𝓝 v))
    (hu : u ∈ U) (hv : firstTwo v ∈ V) (hcon : total u = total (firstTwo v))
    (hsoft : v 2 ≠ 0)
    (hgap : ∀ i : PairIndex 2 3, i ≠ Sum.inr 2 →
      (signedLegs u v i).1 - ⟪(signedLegs u v i).2, unitDirection (v 2)⟫_ℝ ≠ 0) :
    ∀ᶠ n in d, softLastAngular A c (a n • p n)
      ![a n • k n 0, a n • k n 1, a n ^ 6 • k n 2] = 1 := by
  classical
  obtain ⟨_, _, δ, hδ, hU, hV, hvirtuality⟩ := hUV
  have hmass : 0 < invariantMass (total u) := hδ.trans_le (hU u hu).2
  have hfuture := ordinary_total_future_of_mass_pos u hmass
  have htotalC : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  have htotal : Tendsto (fun n => total (p n)) d (𝓝 (total u)) :=
    htotalC.continuousAt.tendsto.comp hp
  have hcone := htotal.eventually (isOpen_futureCone.mem_nhds hfuture)
  have hapos : ∀ᶠ n in d, 0 < a n := ha.eventually self_mem_nhdsWithin
  have hfirst (j : Fin 2) : firstTwo v j = v j.castSucc := by fin_cases j <;> rfl
  have hune (i : Fin 2) : u i ≠ 0 := norm_pos_iff.mp (hδ.trans_le ((hU u hu).1 i))
  have hvne (j : Fin 2) : v j.castSucc ≠ 0 := by
    rw [← hfirst]
    exact norm_pos_iff.mp (hδ.trans_le ((hV (firstTwo v) hv).1 j))
  have hsum : (∑ i, signedLegs u (firstTwo v) i) = 0 := by
    rw [signedLegs_sum_eq, hcon, sub_self]
  have hmix (i j : Fin 2) : minkowski (nullVec (u i)) (nullVec (v j.castSucc)) ≠ 0 := by
    let B : Finset (PairIndex 2 2) := {Sum.inl i, Sum.inr j}
    have hij : (Sum.inl i : PairIndex 2 2) ≠ Sum.inr j := by simp
    have hB : B ∈ internal (PairIndex 2 2) := by
      simp [B, internal, Finset.card_pair hij, Fintype.card_sum]
    have h := hδ.trans_le (hvirtuality u hu (firstTwo v) hv hsum B hB)
    have hsquare : squareMass (signedLegs u (firstTwo v)) B =
        -(2 * minkowski (nullVec (u i)) (nullVec (v j.castSucc))) := by
      rw [squareMass]
      dsimp only [B]
      rw [Finset.sum_pair hij]
      change minkowski (nullVec (u i) - nullVec (firstTwo v j))
        (nullVec (u i) - nullVec (firstTwo v j)) = _
      rw [hfirst, nullDifferenceMass]
    intro hz
    simp [hsquare, hz] at h
  have hsin (i : Fin 2) : minkowski (nullVec (v 2)) (nullVec (u i)) ≠ 0 := by
    rw [minkowski_comm]
    exact signed_soft_pairing_ne_zero hsoft (hgap (Sum.inl i) (by simp))
  have hsout (j : Fin 2) : minkowski (nullVec (v 2)) (nullVec (v j.castSucc)) ≠ 0 := by
    rw [minkowski_comm]
    apply signed_soft_pairing_ne_zero hsoft
    intro hz
    have hj : (Sum.inr j.castSucc : PairIndex 2 3) ≠ Sum.inr 2 :=
      fun he => Fin.castSucc_ne_last j (Sum.inr.inj he)
    apply hgap _ hj
    change (-(nullVec (v j.castSucc))).1 -
      ⟪(-(nullVec (v j.castSucc))).2, unitDirection (v 2)⟫_ℝ = 0
    simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left]
    linarith only [hz]
  have hmassC : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have hscaledMass : Tendsto (fun n => invariantMass (total (a n • p n))) d (𝓝 0) := by
    have hm := (ha.mono_right nhdsWithin_le_nhds).mul (hmassC.continuousAt.tendsto.comp htotal)
    rw [zero_mul] at hm
    apply hm.congr'
    filter_upwards [hapos] with n hn
    rw [total_smul _ hn.le, invariantMass_smul _ hn.le]
    rfl
  have hz : Tendsto (fun n => markedZ c (a n • p n)) d (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [markedZ, mul_zero] using hscaledMass.const_mul c.vertex
    · filter_upwards [hapos, hcone] with n han hpn
      change 0 < c.vertex * invariantMass (total (a n • p n))
      rw [total_smul _ han.le, invariantMass_smul _ han.le]
      exact mul_pos (vertex_pos c) (mul_pos han (invariantMass_pos_of_future _ hpn))
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hz
  have hnullC : Continuous nullVec := by unfold nullVec; fun_prop
  have directionLimit {x : ι → Space3} {x₀ : Space3}
      (hx : Tendsto x d (𝓝 x₀)) (hx₀ : x₀ ≠ 0) :
      Tendsto (fun n => unitDirection (rest (total (p n)) (nullVec (x n))).2) d
        (𝓝 (unitDirection (rest (total u) (nullVec x₀)).2)) := by
    have hrest := (continuousAt_rest_joint hfuture (nullVec x₀)).tendsto.comp
      (htotal.prodMk_nhds (hnullC.continuousAt.tendsto.comp hx))
    have hrest₀ : (rest (total u) (nullVec x₀)).2 ≠ 0 :=
      momentum_ne_zero (inverseBoost (pairBoost (total u) hfuture)) hx₀
    exact (continuousAt_unitDirection_of_ne_zero hrest₀).tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hrest)
  let gate (n : ι) (x y : Space3) :=
    A.χ ((1 + Real.log (1 / markedZ c (a n • p n))) * markedAngle (a n • p n) x y)
  have gateEventually {x y : ι → Space3} {x₀ y₀ : Space3}
      (hx : Tendsto x d (𝓝 x₀)) (hy : Tendsto y d (𝓝 y₀))
      (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) (hxy : minkowski (nullVec x₀) (nullVec y₀) ≠ 0)
      {b e : ι → ℝ} (hb : ∀ᶠ n in d, 0 < b n) (he : ∀ᶠ n in d, 0 < e n) :
      ∀ᶠ n in d, gate n (b n • x n) (e n • y n) = 1 := by
    have hangle : Tendsto (fun n => markedAngle (p n) (x n) (y n)) d
        (𝓝 (markedAngle u x₀ y₀)) :=
      tendsto_const_nhds.sub ((directionLimit hx hx₀).inner (directionLimit hy hy₀))
    let θ := markedAngle u x₀ y₀ / 2
    have hθ : 0 < θ := half_pos (markedAngle_pos_of_pairing hfuture hxy)
    have hlower : ∀ᶠ n in d, θ < markedAngle (p n) (x n) (y n) :=
      hangle.eventually (lt_mem_nhds (half_lt_self (markedAngle_pos_of_pairing hfuture hxy)))
    have hlarge := tendsto_atBot.mp hlog (-(2 / θ))
    filter_upwards [hapos, hcone, hb, he, hlower, hlarge] with n han hpn hbn hen hln hzn
    apply A.step.2.2
    rw [markedAngle_pos_smul hpn han hbn hen, one_div, Real.log_inv]
    have hfactor : 2 / θ ≤ 1 + -Real.log (markedZ c (a n • p n)) := by
      change Real.log (markedZ c (a n • p n)) ≤ -(2 / θ) at hzn
      linarith
    calc
      (2 : ℝ) = (2 / θ) * θ := (div_mul_cancel₀ _ hθ.ne').symm
      _ ≤ _ := mul_le_mul hfactor hln.le hθ.le
        ((div_pos (by norm_num) hθ).le.trans hfactor)
  have hpCoord (i : Fin 2) : Tendsto (fun n => p n i) d (𝓝 (u i)) :=
    tendsto_pi_nhds.mp hp i
  have hkCoord (j : Fin 3) : Tendsto (fun n => k n j) d (𝓝 (v j)) :=
    tendsto_pi_nhds.mp hk j
  have hsoftScale : ∀ᶠ n in d, 0 < a n ^ 6 := hapos.mono fun _ hn => pow_pos hn _
  have hIn : ∀ᶠ n in d, ∀ i : Fin 2, gate n (a n ^ 6 • k n 2) (a n • p n i) = 1 :=
    eventually_all.mpr fun i =>
      gateEventually (hkCoord 2) (hpCoord i) hsoft (hune i) (hsin i) hsoftScale hapos
  have hOut : ∀ᶠ n in d, ∀ j : Fin 2, gate n (a n ^ 6 • k n 2) (a n • k n j.castSucc) = 1 :=
    eventually_all.mpr fun j =>
      gateEventually (hkCoord 2) (hkCoord j.castSucc) hsoft (hvne j) (hsout j) hsoftScale hapos
  have hMix : ∀ᶠ n in d, ∀ i j : Fin 2, gate n (a n • p n i) (a n • k n j.castSucc) = 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      gateEventually (hpCoord i) (hkCoord j.castSucc) (hune i) (hvne j) (hmix i j) hapos hapos
  filter_upwards [hIn, hOut, hMix] with n hin hout hmix
  let q : Shell 3 := ![a n • k n 0, a n • k n 1, a n ^ 6 • k n 2]
  have hq (j : Fin 2) : q j.castSucc = a n • k n j.castSucc := by fin_cases j <;> rfl
  change (∏ i : Fin 2, gate n (a n ^ 6 • k n 2) (a n • p n i)) *
    (∏ j ∈ Finset.univ.erase (2 : Fin 3), gate n (a n ^ 6 • k n 2) (q j) *
      ∏ i : Fin 2, gate n (a n • p n i) (q j)) = 1
  rw [Finset.prod_eq_one (fun i _ => hin i), one_mul]
  apply Finset.prod_eq_one
  intro j hj
  obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last (n := 2) (Finset.mem_erase.mp hj).1
  rw [hq, hout l, one_mul]
  exact Finset.prod_eq_one fun i _ => hmix i l

end QG.Scalar.Scattering
