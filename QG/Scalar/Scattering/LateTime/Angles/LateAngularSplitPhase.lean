import QG.Scalar.Scattering.Transport.FieldPairEnergy
import QG.Scalar.Scattering.LateTime.Groups.LateGroupMargin
import QG.Scalar.Scattering.LateTime.Angles.LateAngularStrip
import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure

/-! The physical phase and slope of a replacement pair in distinct groups. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

theorem late_angular_split_phase (c : Constants) {m n : ℕ}
    {π : SignedPhasePartition (2+m+n)} (hπ : FieldMany π)
    {B C : Finset (Fin (2+m+n))} {i j : Fin (2+m)}
    (hb : (B,false) ∈ π) (hc : (C,false) ∈ π) (hbc : B ≠ C)
    (hi : i.castAdd n ∈ B) (hj : j.castAdd n ∈ C)
    {Q : Four} (hQ : Q ∈ futureCone) (p : Angle → Shell (2+m))
    (hp : ∀ x, p x i = boostedRestPair Q x 0)
    (hq : ∀ x, p x j = boostedRestPair Q x 1)
    (hfix : ∀ x y k, k ≠ i → k ≠ j → p x k = p y k)
    (w : Shell n) :
    ∃ (d : ℝ) (u v : Space3), ∀ x,
      let k := lateGroupLabel (w,c.hbar⁻¹ • p x)
      let z := boostedRestPair Q x
      let a := unitDirection (z 0) - unitDirection (z 1)
      let g := unitDirection (z 0 + u) - unitDirection (z 1 + v)
      signedPhaseEnergy c π k = d + (‖z 0 + u‖ + ‖z 1 + v‖) ∧
        ∀ ε ∈ Ioc (0:ℝ) 1, ε ≤ c.hbar → LateGroupRegular ε k →
          ε^4 ≤ lateAngularSlope B C (i.castAdd n) (j.castAdd n) k →
          ε^2 ≤ ‖z 0 + u‖ ∧ ε^2 ≤ ‖z 1 + v‖ ∧
          ε^10 ≤ invariantMass Q ^ 2 * ⟪g,lateTangent a g⟫_ℝ := by
  classical
  obtain ⟨_, hblocks, _, _⟩ := hπ
  let i' := i.castAdd n
  let j' := j.castAdd n
  let x₀ : Angle := ⟨axis 0, by simp [axis]⟩
  let physical (x : Angle) : Shell (2+m+n) := Fin.append (p x) (c.hbar • w)
  obtain ⟨hdisj, d, hphase⟩ := fieldPairEnergy c hblocks hb hc hbc i' j' hi hj (physical x₀)
  have hij : i' ≠ j' := by
    intro e
    exact Finset.disjoint_left.mp hdisj hi (show i' ∈ C by rw [e]; exact hj)
  let u : Space3 := ∑ l ∈ B.erase i', physical x₀ l
  let v : Space3 := ∑ l ∈ C.erase j', physical x₀ l
  have hfreeze (x : Angle) (l : Fin (2+m+n)) (hli : l ≠ i') (hlj : l ≠ j') :
      physical x l = physical x₀ l := by
    refine Fin.addCases (fun a ha hb => ?_) (fun a _ _ => ?_) l hli hlj
    · simp only [physical, Fin.append_left]
      exact hfix x x₀ a (fun e => ha (congrArg (Fin.castAdd n) e))
        (fun e => hb (congrArg (Fin.castAdd n) e))
    · simp only [physical, Fin.append_right]
  have hdir (y : Space3) : unitDirection (c.hbar⁻¹ • y) = unitDirection y := by
    have hpos : 0 < c.hbar⁻¹ := inv_pos.mpr c.quantum
    unfold unitDirection
    rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_inv, smul_smul]
    congr 1
    rw [mul_comm (c.hbar⁻¹)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  refine ⟨d, u, v, fun x => ?_⟩
  let k := lateGroupLabel (w,c.hbar⁻¹ • p x)
  let z := boostedRestPair Q x
  let a := unitDirection (z 0) - unitDirection (z 1)
  let g := unitDirection (z 0 + u) - unitDirection (z 1 + v)
  change signedPhaseEnergy c π k = d + (‖z 0 + u‖ + ‖z 1 + v‖) ∧
    ∀ ε ∈ Ioc (0:ℝ) 1, ε ≤ c.hbar → LateGroupRegular ε k →
      ε^4 ≤ lateAngularSlope B C i' j' k →
      ε^2 ≤ ‖z 0 + u‖ ∧ ε^2 ≤ ‖z 1 + v‖ ∧
      ε^10 ≤ invariantMass Q ^ 2 * ⟪g,lateTangent a g⟫_ℝ
  have hk : k = c.hbar⁻¹ • physical x := by
    funext l
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) l
    · simp only [k, lateGroupLabel, physical, Pi.smul_apply, Fin.append_left]
    · simp only [k, lateGroupLabel, physical, Pi.smul_apply, Fin.append_right,
        smul_smul, inv_mul_cancel₀ c.quantum.ne', one_smul]
  have hzi : physical x i' = z 0 := by simpa only [physical, i', Fin.append_left, z] using hp x
  have hzj : physical x j' = z 1 := by simpa only [physical, j', Fin.append_left, z] using hq x
  refine ⟨by simpa only [hk, hzi, hzj, u, v] using hphase (physical x) (hfreeze x), ?_⟩
  have hgroup (D : Finset (Fin (2+m+n))) {l r : Fin (2+m+n)} (hl : l ∈ D) (hr : r ∉ D)
      (hfixed : ∀ t, t ≠ l → t ≠ r → physical x t = physical x₀ t) :
      lateGroupVector D (physical x) = physical x l + ∑ t ∈ D.erase l, physical x₀ t := by
    rw [lateGroupVector, ← Finset.sum_erase_add D (physical x) hl, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have htl := Finset.ne_of_mem_erase ht
    have htr : t ≠ r := fun e => hr (e ▸ Finset.mem_of_mem_erase ht)
    exact hfixed t htl htr
  have hB : lateGroupVector B (physical x) = z 0 + u := by
    rw [hgroup B hi (fun hjB => Finset.disjoint_left.mp hdisj hjB hj)
      (hfreeze x), hzi]
  have hC : lateGroupVector C (physical x) = z 1 + v := by
    rw [hgroup C hj (fun hiC => Finset.disjoint_left.mp hdisj hi hiC)
      (fun t htj hti => hfreeze x t hti htj), hzj]
  have hscale (D : Finset (Fin (2+m+n))) :
      lateGroupVector D k = c.hbar⁻¹ • lateGroupVector D (physical x) := by
    simp only [hk, lateGroupVector, Pi.smul_apply, Finset.smul_sum]
  have hki : k i' = c.hbar⁻¹ • z 0 := by rw [hk, Pi.smul_apply, hzi]
  have hkj : k j' = c.hbar⁻¹ • z 1 := by rw [hk, Pi.smul_apply, hzj]
  intro ε hε hhbar hreg hs
  have hnorm (D : Finset (Fin (2+m+n))) (hD : D.Nonempty) :
      ε^2 ≤ ‖lateGroupVector D (physical x)‖ := by
    have hl := hreg.1 D hD
    have hscaled : c.hbar * ‖lateGroupVector D k‖ = ‖lateGroupVector D (physical x)‖ := by
      rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le),
        ← mul_assoc, mul_inv_cancel₀ c.quantum.ne', one_mul]
    rw [← hscaled, pow_two]
    exact mul_le_mul hhbar hl hε.1.le c.quantum.le
  have hMass : ε^3 ≤ invariantMass Q := by
    have hpair : ε^2 ≤ invariantMass (total (c.hbar⁻¹ • z)) := by
      simpa only [total, Fin.sum_univ_two, Pi.smul_apply, hki, hkj] using hreg.pair hε.1 hij
    rw [total_smul _ (inv_nonneg.mpr c.quantum.le), total_boostedRestPair Q hQ x,
      invariantMass_smul _ (inv_nonneg.mpr c.quantum.le)] at hpair
    have hmul := mul_le_mul hhbar hpair (sq_nonneg ε) c.quantum.le
    rw [← mul_assoc, mul_inv_cancel₀ c.quantum.ne', one_mul] at hmul
    calc
      ε^3 = ε * ε^2 := by ring
      _ ≤ invariantMass Q := hmul
  have hSlope : ε^4 ≤ ⟪g,lateTangent a g⟫_ℝ := by
    simpa only [lateAngularSlope, hki, hkj, hscale B, hscale C, hB, hC, hdir, a, g] using hs
  refine ⟨hB ▸ hnorm B ⟨i', hi⟩, hC ▸ hnorm C ⟨j', hj⟩, ?_⟩
  calc
    ε^10 = (ε^3)^2 * ε^4 := by ring
    _ ≤ invariantMass Q ^ 2 * ⟪g,lateTangent a g⟫_ℝ :=
      mul_le_mul (pow_le_pow_left₀ (pow_nonneg hε.1.le _) hMass _) hSlope
        (pow_nonneg hε.1.le _) (sq_nonneg _)

end QG.Scalar.Scattering
