import QG.ScalarModel.Packets
import QG.Boson.Removal.Modes
import QG.Boson.TripleBound

/-! Constant-one partial pairing and symmetrization on the actual momentum
and spin spaces. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal
namespace QG.Scalar.Laboratory
open ScalarModel Boson Boson.Removal Recognition

private def integralNorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)

private theorem integralNorm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) : integralNorm μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem integralNorm_eq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) : integralNorm μ f = ‖sqRep μ f‖ := by
  rw [integralNorm, ← sqNorm hf, Real.sqrt_sq (norm_nonneg _)]

private theorem sectionNorm_sq_integrable {A Z : Type} [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure A} {ρ : Measure Z} [SigmaFinite μ] [SigmaFinite ρ]
    {U : A × Z → ℂ} (hU : MemLp U 2 (μ.prod ρ)) :
    Integrable (fun a => integralNorm ρ (fun z => U (a,z)) ^ 2) μ := by
  simpa only [integralNorm_sq] using (sqInt hU).integral_prod_left

private theorem section_memLp {A Z : Type} [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure A} {ρ : Measure Z} [SigmaFinite μ] [SigmaFinite ρ]
    {U : A × Z → ℂ} (hU : MemLp U 2 (μ.prod ρ)) :
    ∀ᵐ a ∂μ, MemLp (fun z => U (a,z)) 2 ρ := by
  filter_upwards [hU.aestronglyMeasurable.prodMk_left, (sqInt hU).prod_right_ae] with a ha hi
  exact (memLp_two_iff_integrable_sq_norm ha).mpr hi

private theorem norm_integral_conj_mul_le {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
    {U V : Z → ℂ} (hU : MemLp U 2 ρ) (hV : MemLp V 2 ρ) :
    ‖∫ z, conj (U z) * V z ∂ρ‖ ≤ integralNorm ρ U * integralNorm ρ V := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, Complex.norm_conj, integralNorm]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun z => norm_nonneg (U z)) (ae_of_all _ fun z => norm_nonneg (V z))
    (by simpa using hU.norm) (by simpa using hV.norm)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

private theorem partial_pairing {A B Z : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace Z] {μ : Measure A} {ν : Measure B} {ρ : Measure Z}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {U : A × Z → ℂ} {V : B × Z → ℂ}
    (hU : MemLp U 2 (μ.prod ρ)) (hV : MemLp V 2 (ν.prod ρ)) :
    let W := fun p : A × B => ∫ z, conj (U (p.1,z)) * V (p.2,z) ∂ρ
    MemLp W 2 (μ.prod ν) ∧
      integralNorm (μ.prod ν) W ≤ integralNorm (μ.prod ρ) U * integralNorm (ν.prod ρ) V := by
  intro W
  let P (p : A × B) := integralNorm ρ (fun z => U (p.1,z)) *
    integralNorm ρ (fun z => V (p.2,z))
  have hp : Integrable (fun p => P p ^ 2) (μ.prod ν) := by
    simpa only [P, mul_pow] using
      (sectionNorm_sq_integrable hU).mul_prod (sectionNorm_sq_integrable hV)
  have hm : AEStronglyMeasurable W (μ.prod ν) := by
    have hj : AEStronglyMeasurable (fun q : (A × B) × Z =>
        conj (U (q.1.1,q.2)) * V (q.1.2,q.2)) ((μ.prod ν).prod ρ) :=
      ((hU.aestronglyMeasurable.comp_quasiMeasurePreserving
      triple_fst_quasiMeasurePreserving).star).mul
      (hV.aestronglyMeasurable.comp_quasiMeasurePreserving triple_snd_quasiMeasurePreserving)
    exact hj.integral_prod_right'
  have hW : ∀ᵐ p ∂μ.prod ν, ‖W p‖ ≤ P p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (section_memLp hU),
      Measure.quasiMeasurePreserving_snd.ae (section_memLp hV)] with p hu hv
    exact norm_integral_conj_mul_le hu hv
  have hs := hW.mono fun p hp => pow_le_pow_left₀ (norm_nonneg (W p)) hp 2
  have hWi : Integrable (fun p => ‖W p‖ ^ 2) (μ.prod ν) :=
    hp.mono' (hm.norm.pow 2) (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hs)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hWi, ?_⟩
  have hnorm : integralNorm (μ.prod ν) W ^ 2 ≤
      (integralNorm (μ.prod ρ) U * integralNorm (ν.prod ρ) V)^2 := by
    calc
      _ = ∫ p, ‖W p‖ ^ 2 ∂μ.prod ν := integralNorm_sq _ _
      _ ≤ ∫ p, P p ^ 2 ∂μ.prod ν := integral_mono_ae hWi hp hs
      _ = _ := by
        simp only [P, mul_pow, integralNorm_sq]
        rw [integral_prod_mul (f := fun a => ∫ z, ‖U (a,z)‖ ^ 2 ∂ρ)
          (g := fun b => ∫ z, ‖V (b,z)‖ ^ 2 ∂ρ),
          ← integral_prod _ (sqInt hU), ← integral_prod _ (sqInt hV)]
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hnorm

private theorem joinEquiv_preserving (u v : ℕ) :
    MeasurePreserving (joinEquiv u v) ((dm u).prod (dm v)) (dm (u + v)) := by
  simpa only [funext (joinEquiv_apply (d := u) (n := v)), Function.uncurry_def] using join_preserving u v

/-- A partial pairing in the actual ordered occupation coordinates, with
the shared modes integrated against (d^3k) and spin counting measure. -/
def enclosureWickPair {u v r : ℕ} (U : Sector (u + r)) (V : Sector (v + r)) :
    Sector (u + v) :=
  fun k a =>
    let p := (joinEquiv u v).symm (k,a)
    ∫ z : Modes r, conj (U (join p.1 z).1 (join p.1 z).2) *
      V (join p.2 z).1 (join p.2 z).2 ∂dm r

/-- The (L^2) occupation norm in the joint mode measure, also for
ordered waves. -/
def enclosureModeNorm {n : ℕ} (U : Sector n) : ℝ :=
  integralNorm (dm n) fun p => U p.1 p.2

theorem enclosureModeNorm_eq_sqRep {n : ℕ} {U : Sector n}
    (hU : MemLp (fun p : Modes n => U p.1 p.2) 2 (dm n)) :
    enclosureModeNorm U = ‖sqRep (dm n) (fun p => U p.1 p.2)‖ :=
  integralNorm_eq hU

theorem enclosureModeNorm_sector {n : ℕ} {U : Sector n} (hU : SymmetricSector U) :
    enclosureModeNorm U = normSector U := by
  simp only [enclosureModeNorm, integralNorm, normSector, sector_integral_sq hU]

/-- Partial pairing has bilinear norm at most one, for the entire two
input waves. -/
theorem enclosureWickPair_bound {u v r : ℕ} {U : Sector (u+r)} {V : Sector (v+r)}
    (hU : MemLp (fun p : Modes (u+r) => U p.1 p.2) 2 (dm (u+r)))
    (hV : MemLp (fun p : Modes (v+r) => V p.1 p.2) 2 (dm (v+r))) :
    MemLp (fun p : Modes (u+v) => enclosureWickPair U V p.1 p.2) 2 (dm (u+v)) ∧
      enclosureModeNorm (enclosureWickPair U V) ≤ enclosureModeNorm U * enclosureModeNorm V := by
  let A (p : Modes (u+r)) := U p.1 p.2
  let B (p : Modes (v+r)) := V p.1 p.2
  let W (p : Modes u × Modes v) :=
    ∫ z : Modes r, conj (A (joinEquiv u r (p.1,z))) * B (joinEquiv v r (p.2,z)) ∂dm r
  have h : MemLp W 2 ((dm u).prod (dm v)) ∧
      integralNorm ((dm u).prod (dm v)) W ≤
        integralNorm ((dm u).prod (dm r)) (A ∘ joinEquiv u r) *
        integralNorm ((dm v).prod (dm r)) (B ∘ joinEquiv v r) :=
    partial_pairing (hU.comp_measurePreserving (joinEquiv_preserving u r))
      (hV.comp_measurePreserving (joinEquiv_preserving v r))
  have he : (fun p : Modes (u+v) => enclosureWickPair U V p.1 p.2) =
      W ∘ (joinEquiv u v).symm := by
    funext p
    simp only [enclosureWickPair, Function.comp_apply, W, A, B, joinEquiv_apply]
  refine ⟨he.symm ▸ h.1.comp_measurePreserving (joinEquiv_preserving u v).symm, ?_⟩
  unfold enclosureModeNorm
  rw [he]
  unfold integralNorm at *
  simp only [Function.comp_apply] at h ⊢
  rw [(joinEquiv_preserving u v).symm.integral_comp' (fun p => ‖W p‖ ^ 2)]
  rw [(joinEquiv_preserving u r).integral_comp' (fun p => ‖A p‖ ^ 2),
    (joinEquiv_preserving v r).integral_comp' (fun p => ‖B p‖ ^ 2)] at h
  exact h.2

private def permModes {n : ℕ} (σ : Equiv.Perm (Fin n)) : Modes n ≃ᵐ Modes n :=
  (MeasurableEquiv.piCongrLeft (fun _ => Space3) σ.symm).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Component) σ.symm)

private theorem permModes_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Modes n) :
    permModes σ p = (p.1 ∘ σ, p.2 ∘ σ) := by
  have h (α : Type) [MeasurableSpace α] (y : Fin n → α) :
      (MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm) y = y ∘ σ := by
    funext i
    calc
      _ = (MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm) y (σ.symm (σ i)) := by
        rw [Equiv.symm_apply_apply]
      _ = y (σ i) :=
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => α) σ.symm y (σ i)
  exact Prod.ext (h Space3 p.1) (h Component p.2)

private theorem permModes_preserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permModes σ) (dm n) (dm n) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => Component) σ.symm
  have hs : MeasurePreserving e (Measure.count : Measure (Spins n)) Measure.count := by
    refine ⟨e.measurable, Measure.ext_of_singleton fun a => ?_⟩
    rw [e.map_apply, show (e ⁻¹' {a}) = {e.symm a} by
      ext b
      exact e.toEquiv.eq_symm_apply.symm]
    simp
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin n => Space3) σ.symm).prod hs

/-- The installed normalized permutation average is contractive in the
joint momentum and spin measure. -/
theorem enclosureSymmetrize_bound {n : ℕ} {U : Sector n}
    (hU : MemLp (fun p : Modes n => U p.1 p.2) 2 (dm n)) :
    MemLp (fun p : Modes n => symmetrize U p.1 p.2) 2 (dm n) ∧
      enclosureModeNorm (symmetrize U) ≤ enclosureModeNorm U := by
  classical
  let V (σ : Equiv.Perm (Fin n)) (p : Modes n) := U (permModes σ p).1 (permModes σ p).2
  have hV (σ) : MemLp (V σ) 2 (dm n) := hU.comp_measurePreserving (permModes_preserving σ)
  have hsum : MemLp (∑ σ, V σ) 2 (dm n) := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ fun σ _ => hV σ
  have hnorm (σ) : ‖sqRep (dm n) (V σ)‖ = enclosureModeNorm U := by
    rw [← integralNorm_eq (hV σ)]
    unfold integralNorm enclosureModeNorm
    exact congrArg Real.sqrt ((permModes_preserving σ).integral_comp'
      (fun p : Modes n => ‖U p.1 p.2‖ ^ 2))
  have he : (fun p : Modes n => symmetrize U p.1 p.2) =
      ((n.factorial : ℂ)⁻¹ • (∑ σ, V σ)) := by
    funext p
    simp [symmetrize, V, permModes_apply, div_eq_mul_inv, mul_comm]
  have hsym : MemLp (fun p : Modes n => symmetrize U p.1 p.2) 2 (dm n) := by
    rw [he]
    exact hsum.const_smul _
  refine ⟨hsym, ?_⟩
  unfold enclosureModeNorm at *
  rw [integralNorm_eq hsym, he, sqSmul _ hsum, norm_smul]
  have heq : sqRep (dm n) (∑ σ, V σ) = ∑ σ, sqRep (dm n) (V σ) := by
    apply Lp.ext
    filter_upwards [sqCoe hsum, Lp.coeFn_finsetSum Finset.univ fun σ => sqRep (dm n) (V σ),
      ae_all_iff.2 fun σ => sqCoe (hV σ)] with p hp hsp hvp
    simp only [hp, hsp, Finset.sum_apply, hvp]
  rw [heq, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ σ, ‖sqRep (dm n) (V σ)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn,
        one_mul]

end QG.Scalar.Laboratory
