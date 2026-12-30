import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalConjugation

/-! Physical L² budget of the conjugated remainder. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem bounded_factor_price {f v : Function3} {D : ℝ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ x, ‖f x‖ ≤ D) (hv : MemLp v 2 volume) :
    MemLp (fun x => f x * v x) 2 volume ∧
      lpNorm (fun x => f x * v x) 2 volume ≤ D * lpNorm v 2 volume := by
  have hn : 0 ≤ D := (norm_nonneg (f 0)).trans (hb 0)
  have hMeas := hf.mul hv.aestronglyMeasurable
  have hDom : ∀ᵐ x ∂volume, ‖f x * v x‖ ≤ ‖D • v x‖ := .of_forall fun x => by
    rw [norm_mul, norm_smul, Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  let h := hv.const_smul D
  refine ⟨h.mono hMeas hDom, ?_⟩
  have hp := ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_mono_ae hMeas hDom)
  change lpNorm (fun x => f x * v x) 2 volume ≤ lpNorm (D • v) 2 volume at hp
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hn] at hp
  exact hp

private theorem finite_slot_price {ι : Type*} [Fintype ι] {f : ι → Function3}
    {C : ℝ} (h : ∀ i, MemLp (f i) 2 volume ∧ lpNorm (f i) 2 volume ≤ C) :
    MemLp (fun x => ∑ i, f i x) 2 volume ∧
      lpNorm (fun x => ∑ i, f i x) 2 volume ≤ (Fintype.card ι : ℝ) * C := by
  have he : (fun x => ∑ i, f i x) = ∑ i, f i := funext fun x => (Finset.sum_apply x _ _).symm
  rw [he]
  refine ⟨memLp_finsetSum' Finset.univ (fun i _ => (h i).1),
    (lpNorm_sum_le (s := Finset.univ) (fun i _ => (h i).1) (by norm_num)).trans ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2)

/-- The three terms of the exact conjugated force have a uniform squared
bound in physical Lebesgue L². The raw per-word prices can be taken
with respect to the common order-six energy norm. The coefficient
bounds include the time derivative of the weight's square root. -/
theorem radial_conjugated_remainder_budget (A : Canonical.BH.Continuation g J) (t : ℝ)
    (u R Hdot : RadialEnergySlotSix → Function3) {D B G : ℝ}
    (hD : 0 ≤ D)
    (hu : ∀ j, MemLp (u j) 2 volume ∧ lpNorm (u j) 2 volume ≤ G)
    (hR : ∀ j, MemLp (R j) 2 volume ∧ lpNorm (R j) 2 volume ≤ B * G)
    (hTime : ∀ j, AEStronglyMeasurable (Hdot j) volume ∧ ∀ x, ‖Hdot j x‖ ≤ D)
    (hWeight : ∀ j : RadialEnergySlotSix,
      let H := fun x => Real.sqrt (radialPrincipalWeight A t x j.1.2 j.2)
      ContDiff ℝ 1 H ∧ (∀ x, ‖H x‖ ≤ D) ∧ ∀ k x, ‖partialD H k x‖ ≤ D)
    (hPrincipal : ∀ k i j, Continuous (fun x => radialSymmetricPrincipalSix A t k x i j) ∧
      ∀ x, ‖radialSymmetricPrincipalSix A t k x i j‖ ≤ D) :
    let Q (i : RadialEnergySlotSix) (x : Space3) :=
      Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) * R i x + Hdot i x * u i x - ∑ k, ∑ j,
        radialSymmetricPrincipalSix A t k x i j *
          partialD (fun y => Real.sqrt (radialPrincipalWeight A t y j.1.2 j.2)) k x * u j x
    let C := D * B + D + (Fintype.card Axis : ℝ) * (Fintype.card RadialEnergySlotSix : ℝ) * D ^ 2
    ∃ h : ∀ i, MemLp (Q i) 2 volume,
      (∑ i, ‖(h i).toLp (Q i)‖ ^ 2) ≤ (Fintype.card RadialEnergySlotSix : ℝ) * C ^ 2 * G ^ 2 := by
  intro Q C
  let H (i : RadialEnergySlotSix) (x : Space3) :=
    Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2)
  let F (i : RadialEnergySlotSix) (k : Axis) (j : RadialEnergySlotSix) (x : Space3) :=
    radialSymmetricPrincipalSix A t k x i j * partialD (H j) k x * u j x
  have hF (i : RadialEnergySlotSix) (k : Axis) (j : RadialEnergySlotSix) :
      MemLp (F i k j) 2 volume ∧ lpNorm (F i k j) 2 volume ≤ D ^ 2 * G := by
    let f (x : Space3) := radialSymmetricPrincipalSix A t k x i j * partialD (H j) k x
    have hf : Continuous f := (hPrincipal k i j).1.mul
      (partialD_smooth (m := 0) (hWeight j).1 k).continuous
    have hb (x : Space3) : ‖f x‖ ≤ D ^ 2 := by
      rw [show f x = _ from rfl, norm_mul, pow_two]
      exact mul_le_mul ((hPrincipal k i j).2 x) ((hWeight j).2.2 k x) (norm_nonneg _) hD
    obtain ⟨hm, hp⟩ := bounded_factor_price hf.aestronglyMeasurable hb (hu j).1
    exact ⟨hm, hp.trans (mul_le_mul_of_nonneg_left (hu j).2 (sq_nonneg _))⟩
  have hQ (i : RadialEnergySlotSix) : ∃ h : MemLp (Q i) 2 volume,
      ‖h.toLp (Q i)‖ ≤ C * G := by
    let Fsum (x : Space3) := ∑ k, ∑ j, F i k j x
    have hEach (k : Axis) := finite_slot_price (hF i k)
    obtain ⟨hS, hSP⟩ := finite_slot_price hEach
    obtain ⟨hW, hWP⟩ := bounded_factor_price (hWeight i).1.continuous.aestronglyMeasurable
      (hWeight i).2.1 (hR i).1
    obtain ⟨hT, hTP⟩ := bounded_factor_price (hTime i).1 (hTime i).2 (hu i).1
    refine ⟨(hW.add hT).sub hS, ?_⟩
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have hSum := lpNorm_add_le hW (g := fun x => Hdot i x * u i x) (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    have hSub := lpNorm_sub_le (hW.add hT) (g := Fsum) (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    change lpNorm (Q i) 2 volume ≤ C * G
    apply hSub.trans ((add_le_add hSum le_rfl).trans _)
    calc
      _ ≤ D * (B * G) + D * G +
          (Fintype.card Axis : ℝ) * ((Fintype.card RadialEnergySlotSix : ℝ) * (D ^ 2 * G)) :=
        add_le_add (add_le_add (hWP.trans (mul_le_mul_of_nonneg_left (hR i).2 hD))
          (hTP.trans (mul_le_mul_of_nonneg_left (hu i).2 hD))) hSP
      _ = C * G := by dsimp only [C]; ring
  choose h hp using hQ
  refine ⟨h, ?_⟩
  calc
    _ ≤ ∑ _ : RadialEnergySlotSix, (C * G) ^ 2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hp j) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_assoc]

end QG.Scalar.Geometry.Dirichlet
