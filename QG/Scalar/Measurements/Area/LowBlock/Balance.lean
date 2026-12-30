import QG.Scalar.Measurements.Area.LowBlock.Restriction
import QG.Scalar.Measurements.Area.Exterior.LegMoments

/-! The same unit vector on the disjoint shells kills all retained-leg
moments and all two-moment kernel tests. Each diagonal term has weight
the square of the corresponding coordinate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel ScalarModel.BH ScalarModel.Null Boson Barriers QG.Scalar.Laboratory Exterior Synthesis
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants} {R L : ℝ} {d M : ℕ} {ι : Type} [Fintype ι]

abbrev PairTerm (d : ℕ) := Component × CartIndex d × CartIndex d
abbrev RestrictionIndex (d M : ℕ) := OrbitIndex d M ⊕ (Option (PairTerm d) × Fin (M+1))

private theorem normalized_kernel {σ : Type} [Fintype σ]
    (H : ι → σ → ℝ) (h : Fintype.card σ < Fintype.card ι) :
    ∃ v : ι → ℝ, (∑ p, (v p)^2) = 1 ∧ ∀ j, ∑ p, v p * H p j = 0 := by
  let A := (Fintype.linearCombination ℝ H).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  have hker : LinearMap.ker A ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [finrank_euclideanSpace,Module.finrank_pi] using h
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let w := ‖u‖⁻¹ • u
  have hw : A w = 0 := LinearMap.mem_ker.mp (Submodule.smul_mem _ _ hu)
  have hn : ‖w‖ = 1 := by
    rw [show w = ‖u‖⁻¹ • u from rfl,norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  refine ⟨fun p => w p,?_,fun j => ?_⟩
  · rw [← EuclideanSpace.real_norm_sq_eq,hn,one_pow]
  · change Fintype.linearCombination ℝ H (fun p => w p) = 0 at hw
    rw [Fintype.linearCombination_apply] at hw
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hw j

theorem balanced_abs {v : ι → ℝ} (hn : (∑ p, (v p)^2) = 1) (p : ι) :
    |v p| ≤ 1 := by
  have hp : (v p)^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun q => (v q)^2) (fun q _ => sq_nonneg _)
      (Finset.mem_univ p)).trans_eq hn
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; exact hp)

theorem BandScale.double {cut : ShearCut} {t : ℝ} (b : BandScale cut L R t) :
    2*t ≤ lowRadius R :=
  (mul_le_mul_of_nonneg_right (by linarith [b.large] : (2:ℝ) ≤ R) b.pos.le).trans b.outer

variable {a : Shear c} {t : ι → ℝ}

def packetSum {cut : ShearCut} (b : ∀ p, BandScale cut L R (t p)) (v : ι → ℝ)
    (o : Option Component) (m : CartIndex d) : realFrameSpace :=
  slotFrameAssemble (fun p => shellLeg (b p).pos o m) v

private theorem real_inner_combination {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (z : ι → E) (v : ι → ℝ) :
    ⟪x,∑ p, v p • z p⟫_ℝ = ∑ p, v p * ⟪x,z p⟫_ℝ := by
  simp only [inner_sum,real_inner_smul_right]

private theorem packetSum_fixed (b : ∀ p, BandScale a.cut L R (t p)) (v : ι → ℝ)
    (hv : ∀ s ≤ M, ∑ p, v p * (t p)^(s+1) = 0) (o : Option Component) (m : CartIndex d) :
    whiteInfraredResidual (lowRadius R) M (packetSum b v o m) = packetSum b v o m := by
  have hd : whiteInfraredCut (lowRadius R) (packetSum b v o m) = packetSum b v o m := by
    rw [packetSum,slot_assembly_map]
    simp_rw [fun p => (shellLeg_inBand (b p).pos o m).cut (a := a) (b p)]
  have hp : whiteMomentProjection (lowRadius R) M (packetSum b v o m) = 0 := by
    apply (whiteMomentProjection_eq_zero_iff _ _ _).mpr
    intro j _ s hs
    refine (real_inner_combination _ (fun p => shellLeg (b p).pos o m) v).trans ?_
    simp_rw [fun p => shellLeg_moment (b p).pos (b p).double j s o m,← mul_assoc,
      ← Finset.sum_mul,hv s hs,zero_mul]
  change whiteInfraredCut (lowRadius R) _ - whiteMomentProjection (lowRadius R) M _ = _
  rw [hd,hp,sub_zero]

theorem exists_balanced_weights (a : Shear c) (hL : 0 < L)
    (b : ∀ p, BandScale a.cut L R (t p)) (w : ι → PairTerm d → ℝ)
    (hcard : Fintype.card (RestrictionIndex d M) < Fintype.card ι) :
    ∃ v : ι → ℝ, (∑ p, (v p)^2) = 1 ∧
      (∀ m : CartIndex d, whiteInfraredResidual (lowRadius R) M (packetSum b v none m) =
        packetSum b v none m) ∧
      (∀ e : PairTerm d,
        let z := packetSum b (fun p => v p * w p e) (some e.1) e.2.2
        whiteInfraredResidual (lowRadius R) M z = z) ∧
      (∀ m : CartIndex d, ∀ x y, scaledKernel a hL (packetSum b v none m)
        (whiteMomentProjection (lowRadius R) M x) (whiteMomentProjection (lowRadius R) M y) = 0) := by
  obtain ⟨C,hC⟩ := exists_orbit_constraints a d M hL b
  let H (p : ι) : RestrictionIndex d M → ℝ :=
    Sum.elim (C p) (fun i => (i.1.elim 1 (w p)) * t p ^ (i.2.val+1))
  obtain ⟨v,hn,hv⟩ := normalized_kernel H hcard
  refine ⟨v,hn,?_,?_,hC v (fun i => hv (.inl i))⟩
  · intro m
    apply packetSum_fixed (a := a)
    intro s hs
    simpa [H] using hv (.inr (none,⟨s,Nat.lt_succ_of_le hs⟩))
  · intro e
    apply packetSum_fixed (a := a)
    intro s hs
    simpa [H,mul_assoc] using hv (.inr (some e,⟨s,Nat.lt_succ_of_le hs⟩))

end QG.Scalar.Measurements.Area.LowBlock
