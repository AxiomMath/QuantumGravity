import QG.Scalar.Measurements.Area.LowBlock.Probe

/-! The separated terms tested on the real physical frame. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Area.LowBlock
open ScalarModel Boson Boson.Removal Recognition

open private tensor tensor_mem component_sqrt_le from QG.Boson.PlaneSquare
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

private theorem leg_bound {g : Space3 → ℂ} (hg : MemLp g 2 volume)
    (i : Component) (u : realFrameSpace) :
    ‖∫ k, g k * frameRep u k i‖ ≤ ‖sqRep volume (star g)‖ * ‖u‖ := by
  have hu := (frameRep_real u).1
  let f (k : Space3) := frameRep u k i
  have hf : MemLp f 2 volume := hu.1 i
  have h : (∫ k, g k * frameRep u k i) = ⟪sqRep volume (star g),sqRep volume f⟫_ℂ := by
    rw [sqInner hg.star hf]
    simp [f]
  rw [h]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg (sqRep volume f)),sqNorm hf]
  exact (component_sqrt_le i hu).trans_eq (frame_normAmp u)

/-- The complex Cartesian linear test, on real white labels. -/
def legFunctional {g : Space3 → ℂ} (hg : MemLp g 2 volume) (i : Component) :
    realFrameSpace →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ k, g k * frameRep u k i
      map_add' := by
        intro u v
        have hI (w : realFrameSpace) : Integrable (fun k => g k * frameRep w k i) :=
          hg.integrable_mul ((frameRep_real w).1.1 i)
        rw [← integral_add (hI u) (hI v)]
        apply integral_congr_ae
        filter_upwards [frameRep_add u v] with k hk
        change g k * frameRep ((u : RealFrameAmbient) + v) k i = _
        rw [hk,Pi.add_apply,Pi.add_apply,mul_add]
      map_smul' := by
        intro r u
        rw [RingHom.id_apply,← integral_smul]
        apply integral_congr_ae
        filter_upwards [frameRep_real_smul r u] with k hk
        rw [hk,Pi.smul_apply,Pi.smul_apply,mul_smul_comm] }
    ‖sqRep volume (star g)‖ (leg_bound hg i)

variable {R t : ℝ} {D : ℕ}

abbrev ProbeIndex (D : ℕ) := Component × CartIndex D × Bool

def probeLabel (R t : ℝ) (D : ℕ) (a : ProbeIndex D) : realFrameSpace :=
  (InnerProductSpace.toDual ℝ realFrameSpace).symm
    ((if a.2.2 then Complex.imCLM else Complex.reCLM).comp
      (legFunctional (boxProbe_mem R t a.2.1) a.1))

theorem legFunctional_zero {u : realFrameSpace}
    (h : ∀ a, ⟪probeLabel R t D a,u⟫_ℝ = 0)
    (i : Component) (m : CartIndex D) :
    legFunctional (boxProbe_mem R t m) i u = 0 := by
  have hr := h (i,m,false)
  have hi := h (i,m,true)
  rw [probeLabel,InnerProductSpace.toDual_symm_apply] at hr hi
  exact Complex.ext hr hi

private def realProduct {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℂ) (F G : E →L[ℝ] ℂ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM).comp
    ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp (z • F) G)

private theorem exists_form {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (q : ι → ι → ℂ) (F G : ι → E →L[ℝ] ℂ) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ u v,
      B u v = ∑ a, ∑ b, (q a b * F a u * G b v).re := by
  refine ⟨∑ a, ∑ b, realProduct (q a b) (F a) (G b),?_⟩
  intro u v
  simp only [_root_.sum_apply]
  rfl

theorem separatedKernel_mem (R t : ℝ) (q : CartIndex D → CartIndex D → ℂ) :
    MemLp (separatedKernel R t q) 2 volume := by
  have h (a b : CartIndex D) : MemLp (fun p : MomentumPair =>
      q a b * boxProbe R t a p.1 * boxProbe R t b p.2) 2 volume :=
    tensor_mem ((boxProbe_mem R t a).const_mul (q a b)) (boxProbe_mem R t b)
  exact memLp_finsetSum Finset.univ (fun a _ => memLp_finsetSum Finset.univ (fun b _ => h a b))

def planeValue (F : MomentumPair → ℂ) (i j : Component) (u v : realFrameSpace) :=
  ∫ p, F p * frameRep u p.1 i * frameRep v p.2 j

theorem planeTerm_integrable {F : MomentumPair → ℂ} (hF : MemLp F 2 volume)
    (i j : Component) (u v : realFrameSpace) :
    Integrable (fun p => F p * frameRep u p.1 i * frameRep v p.2 j) := by
  simpa only [tensor,Pi.mul_def,Function.comp_apply,mul_assoc] using
    hF.integrable_mul (tensor_mem ((frameRep_real u).1.1 i) ((frameRep_real v).1.1 j))

theorem planeValue_sub {F G : MomentumPair → ℂ} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (i j : Component) (u v : realFrameSpace) :
    planeValue (F-G) i j u v = planeValue F i j u v - planeValue G i j u v := by
  unfold planeValue
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub (planeTerm_integrable hF i j u v) (planeTerm_integrable hG i j u v)

theorem separatedKernel_form (R t : ℝ) (q : CartIndex D → CartIndex D → ℂ) (i j : Component) :
    ∃ B : WhiteBilinear, (∀ u v, B u v = (planeValue (separatedKernel R t q) i j u v).re) ∧
      (∀ u v, (∀ a, ⟪probeLabel R t D a,v⟫_ℝ = 0) → B u v = 0 ∧ B v u = 0) := by
  let g := fun a : CartIndex D => legFunctional (boxProbe_mem R t a)
  obtain ⟨B,hB⟩ := exists_form q (fun a => g a i) (fun b => g b j)
  refine ⟨B,?_,?_⟩
  · intro u v
    have hI (a b : CartIndex D) : Integrable (fun p : MomentumPair =>
        q a b * boxProbe R t a p.1 * boxProbe R t b p.2 *
          frameRep u p.1 i * frameRep v p.2 j) :=
      planeTerm_integrable (F := fun p => q a b * boxProbe R t a p.1 * boxProbe R t b p.2)
        (tensor_mem ((boxProbe_mem R t a).const_mul (q a b)) (boxProbe_mem R t b)) i j u v
    rw [hB,planeValue]
    simp only [separatedKernel,Finset.sum_mul]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hI a b),Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum _ (fun b _ => hI a b),Complex.re_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg Complex.re
    change q a b * (∫ k, boxProbe R t a k * frameRep u k i) *
      (∫ k, boxProbe R t b k * frameRep v k j) = _
    rw [mul_assoc,← integral_prod_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by ring
  · intro u v hv
    rw [hB,hB]
    simp [g,legFunctional_zero hv]

end QG.Scalar.Measurements.Area.LowBlock
