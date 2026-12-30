import QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
import QG.Scalar.Geometry.Dirichlet.PhysicalRates
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! In the actual finite density coordinates, all value jets are in L∞
and all rate jets are in L³. The derivatives are ordered Cartesian derivatives. -/

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.ScalarModel.BH

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048

open private metricGrad_eq from QG.Scalar.Geometry.Dirichlet.PhysicalRates
open private lpNorm_three_le_of_two_and_six from QG.Scalar.Geometry.Dirichlet.AuxSobolev

section DifferentialWords

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Cartesian directional derivative of a Banach-valued spatial field. -/
def spatialDirection (i : Axis) (f : Space3 → E) : Space3 → E :=
  fun x => fderiv ℝ f x (axis i)

/-- An ordered word of Cartesian derivatives, with the outermost derivative first. -/
def spatialDifferentialWord (f : Space3 → E) (l : List Axis) : Space3 → E :=
  l.foldr spatialDirection f

@[simp] theorem spatialDifferentialWord_nil (f : Space3 → E) : spatialDifferentialWord f [] = f := rfl

@[simp] theorem spatialDifferentialWord_cons (f : Space3 → E) (i : Axis) (l : List Axis) :
    spatialDifferentialWord f (i :: l) = spatialDirection i (spatialDifferentialWord f l) := rfl

@[simp] theorem spatialDifferentialWord_real (f : Function3) (l : List Axis) :
    spatialDifferentialWord f l = spatialDerivative f l := rfl

/-- Smooth spatial fields whose ordered derivatives use a common Lebesgue exponent. -/
structure SpatialJetMemLp (p : ℝ≥0∞) (f : Space3 → E) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  memLp : ∀ l : List Axis, MemLp (spatialDifferentialWord f l) p volume

variable {p : ℝ≥0∞} {f g : Space3 → E}

theorem spatialDifferentialWord_smooth (hf : ∀ n : ℕ, ContDiff ℝ n f) (l : List Axis) (n : ℕ) :
    ContDiff ℝ n (spatialDifferentialWord f l) := by
  induction l generalizing n with
  | nil => exact hf n
  | cons i l ih =>
    exact ((ih (n + 1)).fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

theorem SpatialJetMemLp.direction (hf : SpatialJetMemLp p f) (i : Axis) :
    SpatialJetMemLp p (spatialDirection i f) := by
  refine ⟨spatialDifferentialWord_smooth hf.smooth [i], fun l => ?_⟩
  simpa only [spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
    using hf.memLp (l ++ [i])

private theorem spatialDifferentialWord_add (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hg : ∀ n : ℕ, ContDiff ℝ n g) (l : List Axis) :
    spatialDifferentialWord (f + g) l = spatialDifferentialWord f l + spatialDifferentialWord g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [spatialDifferentialWord_cons, ih]
    funext x
    simp only [spatialDirection, fderiv_add ((spatialDifferentialWord_smooth hf l 1).differentiable one_ne_zero x)
      ((spatialDifferentialWord_smooth hg l 1).differentiable one_ne_zero x),
      add_apply, Pi.add_apply]

theorem SpatialJetMemLp.add (hf : SpatialJetMemLp p f) (hg : SpatialJetMemLp p g) :
    SpatialJetMemLp p (f + g) :=
  ⟨fun n => (hf.smooth n).add (hg.smooth n), fun l => by
    rw [spatialDifferentialWord_add hf.smooth hg.smooth]
    exact (hf.memLp l).add (hg.memLp l)⟩

private theorem spatialDifferentialWord_const_smul (c : ℝ) (l : List Axis) :
    spatialDifferentialWord (c • f) l = c • spatialDifferentialWord f l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [spatialDifferentialWord_cons, ih]
    funext x
    simp only [spatialDirection, fderiv_const_smul_field, Pi.smul_apply, smul_apply]

theorem SpatialJetMemLp.const_smul (hf : SpatialJetMemLp p f) (c : ℝ) :
    SpatialJetMemLp p (c • f) :=
  ⟨fun n => (hf.smooth n).const_smul c, fun l => by
    rw [spatialDifferentialWord_const_smul]
    exact (hf.memLp l).const_smul c⟩

theorem SpatialJetMemLp.sub (hf : SpatialJetMemLp p f) (hg : SpatialJetMemLp p g) :
    SpatialJetMemLp p (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.const_smul (-1))

@[simp] private theorem spatialDirection_const (i : Axis) (c : E) :
    spatialDirection i (fun _ => c) = 0 := by
  funext x
  rw [spatialDirection, fderiv_const_apply, zero_apply, Pi.zero_apply]

@[simp] private theorem spatialDifferentialWord_zero (l : List Axis) :
    spatialDifferentialWord (0 : Space3 → E) l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [spatialDifferentialWord_cons, ih]
    exact spatialDirection_const i 0

theorem SpatialJetMemLp.const (c : E) : SpatialJetMemLp ∞ (fun _ => c) := by
  refine ⟨fun _ => contDiff_const, fun l => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (.of_forall fun _ => le_rfl)
  | append_singleton l i _ =>
    rw [show spatialDifferentialWord (fun _ => c) (l ++ [i]) =
        spatialDifferentialWord (0 : Space3 → E) l by
      simp only [spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil,
        spatialDirection_const], spatialDifferentialWord_zero]
    exact MemLp.zero

private theorem spatialDifferentialWord_prodMk {g : Space3 → F}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g) (l : List Axis) :
    spatialDifferentialWord (fun x => (f x,g x)) l =
      fun x => (spatialDifferentialWord f l x, spatialDifferentialWord g l x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [spatialDifferentialWord_cons, ih]
    funext x
    simp only [spatialDirection, DifferentiableAt.fderiv_prodMk
      ((spatialDifferentialWord_smooth hf l 1).differentiable one_ne_zero x)
      ((spatialDifferentialWord_smooth hg l 1).differentiable one_ne_zero x),
      ContinuousLinearMap.prod_apply]

theorem SpatialJetMemLp.prodMk {g : Space3 → F}
    (hf : SpatialJetMemLp p f) (hg : SpatialJetMemLp p g) :
    SpatialJetMemLp p (fun x => (f x, g x)) :=
  ⟨fun n => (hf.smooth n).prodMk (hg.smooth n), fun l => by
    rw [spatialDifferentialWord_prodMk hf.smooth hg.smooth]
    exact MemLp.of_fst_snd ⟨hf.memLp l, hg.memLp l⟩⟩

private theorem spatialDifferentialWord_pi {ι : Type*} [Fintype ι] {f : ι → Space3 → E}
    (hf : ∀ (i : ι) (n : ℕ), ContDiff ℝ n (f i)) (l : List Axis) :
    spatialDifferentialWord (fun x i => f i x) l =
      fun x i => spatialDifferentialWord (f i) l x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [spatialDifferentialWord_cons, ih]
    funext x i
    simp only [spatialDirection, fderiv_pi fun i =>
      (spatialDifferentialWord_smooth (hf i) l 1).differentiable one_ne_zero x,
      ContinuousLinearMap.pi_apply]

theorem SpatialJetMemLp.pi {ι : Type*} [Fintype ι] {f : ι → Space3 → E}
    (hf : ∀ i, SpatialJetMemLp p (f i)) : SpatialJetMemLp p (fun x i => f i x) :=
  ⟨fun n => contDiff_pi.mpr fun i => (hf i).smooth n, fun l => by
    rw [spatialDifferentialWord_pi fun i => (hf i).smooth]
    exact MemLp.of_eval fun i => (hf i).memLp l⟩

theorem SpatialJetMemLp.sum {ι : Type*} (s : Finset ι) {f : ι → Space3 → E}
    (hf : ∀ i ∈ s, SpatialJetMemLp p (f i)) : SpatialJetMemLp p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (show SpatialJetMemLp p (0 : Space3 → E) from
      ⟨fun _ => contDiff_const, fun l => by rw [spatialDifferentialWord_zero]; exact MemLp.zero⟩)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end DifferentialWords

private theorem spatialJetMemLp_three_of_two {f : Function3}
    (hf : SpatialJetMemLp 2 f) : SpatialJetMemLp 3 f := by
  refine ⟨hf.smooth, fun l => ?_⟩
  have h6 := (sobolev_l6_of_memLp (spatialDifferentialWord_smooth hf.smooth l 1)
    (fun j => hf.memLp (j :: l)) (Or.inl (hf.memLp l))).1
  exact (lpNorm_three_le_of_two_and_six (hf.memLp l) h6).1

/-- The actual value coordinates of the entrance have spatial derivatives
of all orders in L∞, including order zero. -/
theorem continuation_centre_value_spatialJetMemLp
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    SpatialJetMemLp ∞ (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) := by
  obtain ⟨_, hy, _, _, _, hstat, _⟩ := A.lift t
  have haux (q : AuxiliarySlot) : SpatialJetMemLp ∞ (auxiliarySlot (A.a t) q) := by
    have hs := (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1
    refine ⟨hs, fun l => ?_⟩
    obtain ⟨C, hC⟩ := (continuation_centre_auxiliary_spatialDerivative_bounds A t q l).1
    exact memLp_top_of_bound (spatial_smooth hs l 0).continuous.aestronglyMeasurable C (.of_forall hC)
  have hq (i : Component) : SpatialJetMemLp ∞ (position (A.y t) i) :=
    ⟨position_smooth_order hy i, fun l => (free_spatial_jets hy i l).1.1⟩
  have hm (i j : Axis) : SpatialJetMemLp ∞
      (fun x => (baseDensityValues units (A.y t) (A.a t) x).metric i j) := by
    have h := (((SpatialJetMemLp.const (1 : ℝ)).add (haux (false, none))).const_smul (kr i j)).add
      ((hq (tt i j)).const_smul units.kappa)
    convert h using 1
    funext x
    change (1 + (A.a t).1.1 x) * kr i j + units.kappa * position (A.y t) (tt i j) x =
      kr i j * (1 + (A.a t).1.1 x) + units.kappa * position (A.y t) (tt i j) x
    rw [mul_comm (kr i j)]
  exact (SpatialJetMemLp.pi fun i => SpatialJetMemLp.pi fun j => hm i j).prodMk
    ((haux (true, none)).prodMk (SpatialJetMemLp.pi fun i => haux (true, some i)))

/-- The actual rate coordinates of the entrance have spatial derivatives
of all orders in L³, including order zero. -/
theorem continuation_centre_rate_spatialJetMemLp
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    SpatialJetMemLp 3 (fun x => (baseDensityRates units (A.y t) (A.a t) x).coords) := by
  obtain ⟨_, hy, _, _, _, hstat, _⟩ := A.lift t
  have haux (q : AuxiliarySlot) (i : Axis) :
      SpatialJetMemLp 3 (partialD (auxiliarySlot (A.a t) q) i) := by
    refine ⟨fun n => partialD_smooth ((hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 (n+1)) i,
      fun l => ?_⟩
    simpa only [spatialDifferentialWord_real, spatialDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil] using
      (continuation_centre_auxiliary_spatialDerivative_bounds A t q (l ++ [i])).2.2 (by simp)
  have hq (j : Component) (i : Axis) : SpatialJetMemLp 3 (partialD (position (A.y t) j) i) := by
    apply spatialJetMemLp_three_of_two
    refine ⟨fun n => partialD_smooth (position_smooth_order hy j (n+1)) i, fun l => ?_⟩
    simpa only [spatialDifferentialWord_real, spatialDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil] using (free_spatial_jets hy j (l ++ [i])).1.2 (by simp)
  have hp (j : Component) : SpatialJetMemLp 3 (velocity (A.y t) j) :=
    spatialJetMemLp_three_of_two ⟨velocity_smooth_order hy j,
      fun l => (free_spatial_jets hy j l).2.2⟩
  have hmg (k i j : Axis) : SpatialJetMemLp 3
      (fun x => (baseDensityRates units (A.y t) (A.a t) x).metricGrad k i j) := by
    rw [metricGrad_eq hy hstat]
    exact ((haux (false, none) k).const_smul (kr i j)).add ((hq (tt i j) k).const_smul units.kappa)
  have hm (i j : Axis) : SpatialJetMemLp 3
      (fun x => (baseDensityRates units (A.y t) (A.a t) x).momentum i j) := by
    have h := ((((hp (tt i j)).const_smul units.kappa⁻¹).add (haux (false, some j) i)).add
      (haux (false, some i) j)).sub ((SpatialJetMemLp.sum Finset.univ
        (fun k _ => haux (false, some k) k)).const_smul (2 / 3 * kr i j))
    convert h using 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      baseDensityRates, densityRates, Fields.momentum, Energy.data, Energy.potentials,
      auxiliarySlot, Matrix.of_apply, div_eq_mul_inv, mul_comm units.kappa⁻¹]
  exact (SpatialJetMemLp.pi fun k => SpatialJetMemLp.pi fun i => SpatialJetMemLp.pi fun j => hmg k i j).prodMk
    ((SpatialJetMemLp.pi fun i => SpatialJetMemLp.pi fun j => hm i j).prodMk
      ((hp sc).prodMk ((SpatialJetMemLp.pi fun i => hq sc i).prodMk
        ((SpatialJetMemLp.pi fun i => haux (true, none) i).prodMk
          (SpatialJetMemLp.pi fun i => SpatialJetMemLp.pi fun j => haux (true, some j) i)))))

end QG.Scalar.Geometry.Dirichlet
