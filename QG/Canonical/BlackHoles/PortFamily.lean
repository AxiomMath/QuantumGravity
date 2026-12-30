import QG.ScalarModel.BlackHoles.StaticWave
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Volume IV §5.7.1, `sp:IV:sec:angular-aperture-currents`, and `sp:IV:eq:pre`. The passive
frequency ports have the specified smooth even completion. A measurable field of
isometries acts on the entire direct integral, including every auxiliary arm. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal ComplexConjugate
namespace QG.Canonical.PortFamily
open QG.ScalarModel

def aperture (s t θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s * Real.sin θ, Real.cos θ, t * Real.sin θ;
     s * Real.cos θ, -Real.sin θ, t * Real.cos θ;
     t, 0, -s]

theorem aperture_column (s t θ : ℝ) :
    (fun i => aperture s t θ i 0) = ![s * Real.sin θ,s * Real.cos θ,t] := by
  ext i
  fin_cases i <;> rfl

theorem aperture_orthogonal {s t : ℝ} (h : s^2 + t^2 = 1) (θ : ℝ) :
    (aperture s t θ).transpose * aperture s t θ = 1 := by
  have circle := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aperture, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [congrArg (fun a => s*t*a) circle]

def completion (d : BH.Taper) (i : BH.Multiplet) (k : ℝ) :=
  aperture (d.σ k) (d.cosPort k) (d.angle i)

theorem completion_loss (d : BH.Taper) (i : BH.Multiplet) (k : ℝ) :
    (completion d i k).transpose * completion d i k = 1 ∧
    completion d i (-k) = completion d i k ∧
    (fun j => completion d i k j 0) =
      ![BH.amplitudeOpen d i k,d.σ k*Real.cos (d.angle i),d.cosPort k] := by
  refine ⟨aperture_orthogonal (d.opening.2.2.2.2.1 k) _, ?_,
    aperture_column _ _ _⟩
  simp only [completion, d.opening.2.2.1 k, d.opening.2.2.2.1 k]

theorem aperture_vacuum_power {s t : ℝ} (h : s^2 + t^2 = 1) (θ : ℝ) :
    (aperture s t θ 0 1)^2 + (aperture s t θ 0 2)^2 =
      1 - (aperture s t θ 0 0)^2 := by
  change (Real.cos θ)^2 + (t * Real.sin θ)^2 = 1 - (s * Real.sin θ)^2
  have circle := Real.sin_sq_add_cos_sq θ
  nlinarith [congrArg (fun a => a * (Real.sin θ)^2) h]

theorem completion_smooth (d : BH.Taper) (i : BH.Multiplet) (n : ℕ)
    (r a : Fin 3) : ContDiff ℝ n (fun k => completion d i k r a) := by
  have hs := (d.opening.1 n).1
  have ht := (d.opening.1 n).2
  fin_cases r <;> fin_cases a <;> simp only [completion, aperture, Matrix.of_apply] <;>
    first | exact contDiff_const | exact hs.mul contDiff_const | exact ht.mul contDiff_const |
      exact ht | exact hs.neg

section DirectIntegral

variable {α : Type} [MeasurableSpace α] {H K : Hilbert}

def JointMeasurable (f : α → Iso H K) : Prop :=
  let : MeasurableSpace H.E := borel H.E
  let : MeasurableSpace K.E := borel K.E
  Measurable (fun p : α × H.E => f p.1 p.2)

structure IsometryField (α : Type) [MeasurableSpace α] (H K : Hilbert) where
  fibre : α → Iso H K
  measurable : JointMeasurable fibre

variable (F : IsometryField α H K) {μ : Measure α}

theorem IsometryField.apply_measurable {v : α → H.E} (h : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun a => F.fibre a (v a)) μ := by
  let : MeasurableSpace H.E := borel H.E
  let : MeasurableSpace K.E := borel K.E
  let : BorelSpace H.E := ⟨rfl⟩
  let : BorelSpace K.E := ⟨rfl⟩
  exact (F.measurable.comp_aemeasurable (aemeasurable_id.prodMk h.aemeasurable)).aestronglyMeasurable

theorem IsometryField.apply_eLpNorm {v : α → H.E} (h : AEStronglyMeasurable v μ) :
    eLpNorm (fun a => F.fibre a (v a)) 2 μ = eLpNorm v 2 μ :=
  eLpNorm_congr_norm_ae (F.apply_measurable h) h (ae_of_all _ fun _ => (F.fibre _).norm_map _)

theorem IsometryField.apply_memLp {v : α → H.E} (h : MemLp v 2 μ) :
    MemLp (fun a => F.fibre a (v a)) 2 μ := by
  rw [memLp_iff, F.apply_eLpNorm h.aestronglyMeasurable]
  exact h

private def IsometryField.output (v : Lp H.E 2 μ) : Lp K.E 2 μ :=
  (F.apply_memLp (Lp.memLp v)).toLp _

private theorem IsometryField.coe_output (v : Lp H.E 2 μ) :
    F.output v =ᵐ[μ] fun a => F.fibre a (v a) :=
  (F.apply_memLp (Lp.memLp v)).coeFn_toLp

def IsometryField.lift (μ : Measure α) : Lp H.E 2 μ →ₗᵢ[ℂ] Lp K.E 2 μ where
  toFun := F.output
  map_add' v w := by
    apply Lp.ext
    filter_upwards [F.coe_output (v+w), F.coe_output v, F.coe_output w,
      Lp.coeFn_add v w, Lp.coeFn_add (F.output v) (F.output w)] with a hvw hv hw hi ho
    change F.output (v+w) a = (F.output v + F.output w) a
    rw [hvw, ho, Pi.add_apply, hv, hw, hi, Pi.add_apply, map_add]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [F.coe_output (z • v), F.coe_output v, Lp.coeFn_smul z v,
      Lp.coeFn_smul z (F.output v)] with a hzv hv hi ho
    change F.output (z • v) a = (z • F.output v) a
    rw [hzv, ho, Pi.smul_apply, hv, hi, Pi.smul_apply, map_smul]
  norm_map' v := by
    change ‖F.output v‖ = ‖v‖
    rw [IsometryField.output, Lp.norm_toLp, Lp.norm_def,
      F.apply_eLpNorm (Lp.aestronglyMeasurable v)]

theorem IsometryField.coe_lift (v : Lp H.E 2 μ) :
    F.lift μ v =ᵐ[μ] fun a => F.fibre a (v a) :=
  F.coe_output v

/-- The pointwise prescription holds for any representative, so
superpositions need no choice of new histories or ports. -/
theorem IsometryField.lift_section {v : α → H.E} (h : MemLp v 2 μ) :
    F.lift μ (h.toLp v) =ᵐ[μ] fun a => F.fibre a (v a) := by
  filter_upwards [F.coe_lift (h.toLp v), h.coeFn_toLp] with a hf hv
  exact hf.trans (congrArg (F.fibre a) hv)

end DirectIntegral

abbrev portSpace : Hilbert where
  E := EuclideanSpace ℂ (Fin 3)

def matrixIso (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.transpose * P = 1) :
    Iso portSpace portSpace := by
  let M := Complex.ofRealHom.mapMatrix P
  have transpose : M.conjTranspose = Complex.ofRealHom.mapMatrix P.transpose := by
    ext i j
    simp [M, Matrix.conjTranspose_apply]
  have orthogonal : M.conjTranspose * M = 1 := by
    rw [transpose, ← map_mul, hP, map_one]
  let L := M.toEuclideanLin
  have hL : L.adjoint.comp L = LinearMap.id := by
    change M.toEuclideanLin.adjoint.comp M.toEuclideanLin = LinearMap.id
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same,
      orthogonal, Matrix.toLpLin_one]
  have norm : ∀ v, ‖L v‖ = ‖v‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self L.toContinuousLinearMap).2 (by
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun hL v)
  exact ⟨L, norm⟩

theorem matrixIso_apply (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.transpose * P = 1)
    (v : portSpace.E) (i : Fin 3) :
    matrixIso P hP v i = ∑ a, (P i a : ℂ) * v a := rfl

theorem completion_mate (d : BH.Taper) (i : BH.Multiplet) (k : ℝ)
    (v : portSpace.E) (a : Fin 3) :
    matrixIso (completion d i (-k)) (completion_loss d i (-k)).1
      (WithLp.toLp 2 (fun b => conj (v b))) a =
    conj (matrixIso (completion d i k) (completion_loss d i k).1 v a) := by
  rw [matrixIso_apply, matrixIso_apply, (completion_loss d i k).2.1, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, Complex.conj_ofReal]

/-- Apply all three real port rows on complex sections. A measurable
completion is necessary on the two vacuum columns as well. -/
def matrixField {α : Type} [MeasurableSpace α]
    (P : α → Matrix (Fin 3) (Fin 3) ℝ) (hP : ∀ a, (P a).transpose * P a = 1)
    (h : Measurable P) : IsometryField α portSpace portSpace where
  fibre := fun a => matrixIso (P a) (hP a)
  measurable := by
    let : MeasurableSpace portSpace.E := borel portSpace.E
    let : BorelSpace portSpace.E := ⟨rfl⟩
    let input : α × portSpace.E → Fin 3 → ℂ := fun p i =>
      ∑ a, (P p.1 i a : ℂ) * p.2 a
    have hinput : Measurable input := by
      refine Measurable.of_eval fun i => Finset.measurable_sum _ fun a _ => ?_
      have entry : Measurable (fun p : α × portSpace.E => P p.1 i a) :=
        (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (h.comp measurable_fst))
      have coord : Measurable (fun p : α × portSpace.E => p.2 a) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) a).measurable.comp measurable_snd
      exact (Complex.continuous_ofReal.measurable.comp entry).mul coord
    unfold JointMeasurable
    change Measurable (fun p : α × portSpace.E => WithLp.toLp 2 (input p))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp hinput

end QG.Canonical.PortFamily
