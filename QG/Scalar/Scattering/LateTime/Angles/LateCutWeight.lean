import QG.Scalar.Scattering.LateTime.Angles.LateOriginalCone
import QG.Scalar.Scattering.LateTime.Groups.LateHardMinimum
import QG.Scalar.Scattering.LateTime.Angles.LateLabJet

/-! Local Cartesian extensions of the two regularized angular-weighted marks. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private lateTree_enlarge from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private lateOrdinary_ofReal_fderiv_norm from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet

/-- The original slot uses both cone cutoffs. The added slot uses the
smoothed minimum of its four hard chord distances. -/
def lateCutWeight (η : ℝ) (k : ℕ) (o : Bool) (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  if o then canonicalActiveBands.angular k (originalDistance p q a) * lateOriginalCone η p q a
  else canonicalActiveBands.angular k (lateHardMinimum η a (p,q))

private theorem lateCut_angular_norm (k : ℕ) (u : ℝ) :
    ‖canonicalActiveBands.angular k u‖ ≤ 1 := by
  by_cases h : canonicalActiveBands.angular k u = 0
  · simp [h]
  obtain ⟨l, L, hl, _, hsupp⟩ := canonicalActiveBands.support
  have hu : 0 < u := (mul_pos hl (by unfold dyad; positivity)).trans_le (hsupp k u h).1
  have hsum := canonicalActiveBands.sum_one u hu
  rw [Real.norm_of_nonneg (canonicalActiveBands.nonneg k u)]
  exact (hsum.summable.le_tsum k
    (fun j _ => canonicalActiveBands.nonneg j u)).trans_eq hsum.tsum_eq

private theorem lateCut_ofReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} {B : ℝ} (hs : ContDiffAt ℝ 1 f x)
    (hv : ‖f x‖ ≤ B) (hd : ‖fderiv ℝ f x‖ ≤ B) :
    LateLabJet (fun z => (f z : ℂ)) x B :=
  ⟨Complex.ofRealCLM.contDiff.contDiffAt.fun_comp x hs,
    by simpa only [Complex.norm_real] using hv,
    (lateOrdinary_ofReal_fderiv_norm (hs.differentiableAt one_ne_zero)).trans_le hd⟩

private theorem lateCut_added_angular_jet (D : ℝ) (hD : 1 ≤ D) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Icc ρ 1,
      ∀ (k : ℕ), (4 : ℝ)^k ≤ D/ρ →
      ∀ (p : Shell 2) (q : Shell 3) (m : ℝ), total p = (m,0) → total q = (m,0) →
      m ∈ Icc ρ 1 → (∀ a, ρ ≤ ‖p a‖) → (∀ a, ρ ≤ ‖q a‖) → ∀ a : Fin 3,
      LateLabJet (fun z : Shell 2 × Shell 3 => (lateCutWeight η k false z.1 z.2 a : ℂ))
        (p,q) (C/ρ^b) := by
  obtain ⟨b,B,hB,hmin⟩ := late_hard_minimum
  obtain ⟨E,hE,hderiv⟩ := late_angular_jet
  let C := max 1 (E*D*B)
  have hC : 0 ≤ C := (mul_nonneg (mul_nonneg hE (zero_le_one.trans hD)) hB).trans
    (le_max_right _ _)
  refine ⟨b+1,C,hC, ?_⟩
  intro ρ hρ η hη k hk p q m hp hq hm hpf hqf a
  let g := lateHardMinimum η a
  let v := canonicalActiveBands.angular k
  obtain ⟨_,hgs,hgd⟩ := hmin ρ hρ p q m hp hq hm hpf hqf η (hρ.1.trans_le hη.1) a
  have hvs : ContDiffAt ℝ 1 v (g (p,q)) := (canonicalActiveBands.smooth k 1).contDiffAt
  have hvd : ‖fderiv ℝ v (g (p,q))‖ ≤ (E*D)/ρ := by
    rw [← norm_deriv_eq_norm_fderiv, mul_div_assoc]
    exact (hderiv k _).trans (mul_le_mul_of_nonneg_left hk hE)
  have hG : LateMotion g (p,q) (B/ρ^b) := ⟨hgs,hgd⟩
  have hV : LateMotion v (g (p,q)) (E*D/ρ) := ⟨hvs,hvd⟩
  have h := hG.comp hV
  have h₁ : 1 ≤ C/ρ^(b+1) := (le_div_iff₀ (pow_pos hρ.1 _)).mpr (by
    rw [one_mul]
    exact (pow_le_one₀ hρ.1.le hρ.2).trans (le_max_left _ _))
  have h₂ : (E*D/ρ)*(B/ρ^b) ≤ C/ρ^(b+1) := by
    rw [div_mul_div_comm, pow_succ, mul_comm ρ]
    exact div_le_div_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (pow_nonneg hρ.1.le b) hρ.1.le)
  change LateLabJet (fun z => (v (g z) : ℂ)) (p,q) (C/ρ^(b+1))
  exact lateCut_ofReal h.1 ((lateCut_angular_norm k _).trans h₁) (h.2.trans h₂)

/-- Each regularized weighted mark has a first Cartesian jet on common rest shells.
The estimate is uniform in the angular band subject to its reciprocal width bound. -/
theorem late_cut_weight_jet (A : CollisionData) (c : Constants) (hA : A.ratio = ratio)
    (hR : A.Rs ≤ 1/2) (D : ℝ) (hD : 1 ≤ D) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Icc ρ 1,
      ∀ (k : ℕ), (4 : ℝ)^k ≤ D/ρ →
      ∀ (o : Bool) (p : Shell 2) (q : Shell 3) (m : ℝ), total p = (m,0) → total q = (m,0) →
      m ∈ Icc ρ 1 → (∀ a, ρ ≤ ‖p a‖) → (∀ a, ρ ≤ ‖q a‖) → ∀ (i : Spins 2) (j : Spins 3),
      ∃ f : Shell 2 × Shell 3 → ℂ,
        (∀ᶠ z in 𝓝 (p,q), ∀ M : ℝ, 0 < M → total z.1 = (M,0) → total z.2 = (M,0) →
          f z = ∑ a, (lateCutWeight η k o z.1 z.2 a : ℂ) * markEntry A c o z.1 z.2 i j a) ∧
        ContDiffAt ℝ 1 f (p,q) ∧ ‖f (p,q)‖ ≤ C/ρ^b ∧ ‖fderiv ℝ f (p,q)‖ ≤ C/ρ^b := by
  classical
  obtain ⟨b,B,hB,hOriginal⟩ := late_original_cone_jet A c hA
  obtain ⟨d,H,hH,hAdded⟩ := late_added_jet A c hR
  obtain ⟨e,J,hJ,hAngular⟩ := lateCut_added_angular_jet D hD
  let n := max b (e+d)
  let C := max B (2*J*H)
  have hC : 0 ≤ C := hB.trans (le_max_left _ _)
  refine ⟨n,3*C,by positivity, ?_⟩
  intro ρ hρ η hη k hk o p q m hp hq hm hpf hqf i j
  let target (a : Fin 3) (z : Shell 2 × Shell 3) :=
    (lateCutWeight η k o z.1 z.2 a : ℂ) * markEntry A c o z.1 z.2 i j a
  have hOrigLe : B/ρ^b ≤ C/ρ^n :=
    (lateTree_enlarge hρ hB (le_max_left _ _)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.1.le _))
  have hAddedLe : 2*(J/ρ^e)*(H/ρ^d) ≤ C/ρ^n := by
    rw [← mul_div_assoc 2 J, div_mul_div_comm, ← pow_add]
    exact (lateTree_enlarge hρ (by positivity) (le_max_right _ _)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le _))
  have hslot (a : Fin 3) : ∃ f : Shell 2 × Shell 3 → ℂ,
      (∀ᶠ z in 𝓝 (p,q), ∀ M : ℝ, 0 < M → total z.1 = (M,0) → total z.2 = (M,0) →
        f z = target a z) ∧ LateLabJet f (p,q) (C/ρ^n) := by
    cases o
    · obtain ⟨f,hf,hs,hv,hd⟩ := hAdded ρ hρ p q m hp hq hm hpf hqf i j a
      have hF : LateLabJet f (p,q) (H/ρ^d) := ⟨hs,hv,hd⟩
      have hW := hAngular ρ hρ η hη k hk p q m hp hq hm hpf hqf a
      refine ⟨fun z => (lateCutWeight η k false z.1 z.2 a : ℂ) * f z, ?_,
        (hW.mul hF).mono hAddedLe⟩
      filter_upwards [hf] with z hz
      intro M hM hp' hq'
      rw [hz M hM hp' hq']
    · have hzero (hz : ∀ z : Shell 2 × Shell 3, markEntry A c true z.1 z.2 i j a = 0) :
          ∃ f : Shell 2 × Shell 3 → ℂ,
            (∀ᶠ z in 𝓝 (p,q), ∀ M : ℝ, 0 < M → total z.1 = (M,0) → total z.2 = (M,0) →
              f z = target a z) ∧ LateLabJet f (p,q) (C/ρ^n) := by
        refine ⟨fun _ => 0, Eventually.of_forall (fun z _ _ _ _ => ?_),
          LateLabJet.zero EventuallyEq.rfl (div_nonneg hC (pow_nonneg hρ.1.le _))⟩
        simp [target, hz z]
      rcases hja : j a with ⟨u,v⟩ | s
      · by_cases hs : allScalar i ∧ (∀ s, s ≠ a → j s = sc)
        · obtain ⟨f,hf,hfs,hfv,hfd⟩ := hOriginal ρ hρ η hη p q m hp hq hm hpf hqf k a u v
          refine ⟨fun z => (f z : ℂ), ?_, (lateCut_ofReal hfs hfv hfd).mono hOrigLe⟩
          filter_upwards [hf] with z hz
          intro M hM hp' hq'
          simp only [hz M hM hp' hq', target, lateCutWeight, markEntry, hja, ite_eq_left hs,
            ↓reduceIte, Complex.ofReal_mul, mul_assoc]
        · exact hzero fun z => by simp [markEntry, hja, hs]
      · exact hzero fun z => by simp [markEntry, hja]
  choose f hf hj using hslot
  refine ⟨fun z => ∑ a, f a z, ?_, ?_⟩
  · filter_upwards [eventually_all.mpr hf] with z hz
    intro M hM hp' hq'
    exact Finset.sum_congr rfl (fun a _ => hz a M hM hp' hq')
  · simpa only [LateLabJet, Fintype.card_fin, Nat.cast_ofNat, mul_div_assoc] using LateLabJet.sum hj

end QG.Scalar.Scattering
