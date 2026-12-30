import QG.Scalar.Measurements.Area.Resolvent.Transfer
import QG.Scalar.Measurements.Area.Resolvent.WeylBudget

/-! The physical cutoff trial and its two ordinary column comparisons. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Area.Resolvent

open private primalKernel primalKernel_integrable from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial
open private primalTailConstant primalTailConstant_pos from QG.Scalar.Measurements.Area.Resolvent.Kernel
open private ordinaryExterior_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaExteriorWeylBudget
open private actual_weyl_continuous actual_inverse_continuous weighted_adjoint_with_half
  from QG.Scalar.Measurements.Area.Resolvent.Transfer
open private dilated_const_sub from QG.Scalar.Measurements.Area.Resolvent.WeylBudget
open private areaOrbit_integral_sub_le areaWeyl_inverse areaOrdinaryWeyl_carried_mul
  from QG.Scalar.Measurements.Area.Resolvent.AreaWeylTrialColumns
open private areaWeightedOrbit_integrable from QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral
open private generated_adjoint_mem from QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualWindow
open private mem_generated_of_mem from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

private theorem physical_inverse_continuous (w : Field x) {L : ℝ} (hL : 0 < L)
    {f : ℝ → Amp} (hf : OrbitBounds c f) (v : x.H.E) :
    Continuous fun r => (w.W (dilate L (f r))).symm v := by
  have hneg (r : ℝ) : -dilate L (f r) = dilate L (-f r) := by
    funext k i
    simp [dilate]
  simp_rw [areaWeyl_inverse w.W (fun ha hb => fixed_mark_weyl w ha hb) (dilate_valid hL (hf.valid _)), hneg]
  exact areaExteriorWeyl_strong_continuous w hL _ (fun r => amplitude_neg (hf.valid r))
    (by simpa only [ampLp_neg (hf.valid _)] using
      (show Continuous (fun r => -ampLp (f r)) from hf.continuous.neg)) v

/-- The actual-field lower Weyl integral, with the literal reciprocal time cutoff. -/
def physicalPrimalOrbitZ (w : Field x) (g : Amp) (f : ℝ → Amp) (hf : OrbitBounds c f)
    (L : ℝ) (hL : 0 < L) (s : ℝ) : Op x.H :=
  (1/2 : ℂ) • unitaryOp (w.W (dilate L g)) +
    areaWeightedOrbit (fun r => w.W (dilate L (f r)))
      (fun v => (areaExteriorWeyl_strong_continuous w hL f hf.valid hf.continuous v).aestronglyMeasurable)
      (primalKernel s L⁻¹) (primalKernel_integrable s (inv_pos.mpr hL))

/-- The physical primal trial includes the adjoint of the actual displacement. -/
def physicalPrimalOrbitTrial (w : Field x) (g : Amp) (f : ℝ → Amp) (hf : OrbitBounds c f)
    (L : ℝ) (hL : 0 < L) (s : ℝ) : Op x.H :=
  physicalPrimalOrbitZ w g f hf L hL s * (unitaryOp (w.W (dilate L g))).adjoint

/-- The physical dual trial on the negative-reflected exterior orbit. -/
def physicalDualOrbitTrial (w : Field x) (f : ℝ → Amp) (hf : OrbitBounds c f)
    (L : ℝ) (hL : 0 < L) (s : ℝ) : Op x.H :=
  areaScalarWeylTrial w.W (fun r => dilate L (f r))
    (fun v => (areaExteriorWeyl_strong_continuous w hL f hf.valid hf.continuous v).aestronglyMeasurable) s

theorem physicalPrimalOrbitTrial_mem (w : Field x) (B : FlatInverse e H I) (S : Set Species)
    {Y : Profile} (hYS : chosen S Y) (hY : smoothList Y I.range)
    (f : ℝ → Amp) (hf : OrbitBounds c f)
    (L s : ℝ) (hL : 0 < L)
    (hW : ∀ r, unitaryOp (w.W (dilate L (f r))) ∈ intervalAlgebra w B S L) :
    physicalPrimalOrbitTrial w (B.test Y) f hf L hL s ∈ intervalAlgebra w B S L := by
  have hg : unitaryOp (w.W (dilate L (B.test Y))) ∈ intervalAlgebra w B S L :=
    mem_generated_of_mem ⟨Y, hYS, hY, rfl⟩
  have hg' : (unitaryOp (w.W (dilate L (B.test Y)))).adjoint ∈ intervalAlgebra w B S L :=
    generated_adjoint_mem hg
  intro T hT
  exact (((hg T hT).smul_left (1/2 : ℂ)).add_left
    (areaWeightedOrbit_commute _ _ _ _ T (fun r => hW r T hT))).mul_left (hg' T hT)

theorem physicalDualOrbitTrial_mem (w : Field x) (B : FlatInverse e H I) (S : Set Species)
    (f : ℝ → Amp) (hf : OrbitBounds c f)
    (hE : ∀ r Y, chosen S Y → smoothList Y I.range → (pairAmp (f r) (B.test Y)).im = 0)
    (L s : ℝ) (hL : 0 < L) :
    physicalDualOrbitTrial w f hf L hL s ∈ commutant (intervalAlgebra w B S L) := by
  intro T hT
  unfold physicalDualOrbitTrial areaScalarWeylTrial
  apply areaWeightedOrbit_commute
  exact fun r => areaExteriorWeyl_mem_commutant w B S hL (hf.valid r) (hE r) T hT

private theorem unitary_op_norm_le (U : Unitary x.H x.H) : ‖unitaryOp U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖U v‖ ≤ 1 * ‖v‖
  rw [U.norm_map, one_mul]

/-- The physical cutoff primal is bounded logarithmically in the dilation. -/
theorem physicalPrimalOrbitTrial_norm (w : Field x) (g : Amp) (f : ℝ → Amp)
    (hf : OrbitBounds c f) {L : ℝ} (hL : 1 ≤ L) (s : ℝ) :
    ‖physicalPrimalOrbitTrial w g f hf L (zero_lt_one.trans_le hL) s‖ ≤
      (3 + 2*primalTailConstant) * (1 + Real.log L) := by
  let D := w.W (dilate L g)
  let Z := physicalPrimalOrbitZ w g f hf L (zero_lt_one.trans_le hL) s
  have hZ : ‖Z‖ ≤ (1/2 : ℝ) + 2 * (Real.log L + primalTailConstant) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      have h := mul_le_mul_of_nonneg_left (unitary_op_norm_le D) (norm_nonneg (1/2 : ℂ))
      norm_num at h ⊢
      exact h
    · exact (areaWeightedOrbit_norm_le _ _ _ _).trans (primalKernel_mass_le hL s)
  change ‖Z * (unitaryOp D).adjoint‖ ≤ _
  rw [show (unitaryOp D).adjoint = unitaryOp D.symm from D.adjoint_eq_symm]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (unitary_op_norm_le D.symm)).trans
    (hZ.trans ?_))
  nlinarith [Real.log_nonneg hL, primalTailConstant_pos.le,
    mul_nonneg primalTailConstant_pos.le (Real.log_nonneg hL)]

private theorem primal_forward_cancel (D : Unitary x.H x.H) (Z : Op x.H) (v : x.H.E) :
    (Z * (unitaryOp D).adjoint) (D v) = Z v := by
  change Z ((unitaryOp D).adjoint (D v)) = _
  rw [show (unitaryOp D).adjoint = unitaryOp D.symm from D.adjoint_eq_symm]
  exact congrArg Z (D.symm_apply_apply v)

private theorem primal_adjoint_column (D : Unitary x.H x.H) (V : ℝ → Unitary x.H x.H)
    (hV : ∀ v, AEStronglyMeasurable (fun r => V r v) volume)
    (k : ℝ → ℂ) (hk : Integrable k) (v : x.H.E)
    (hInv : AEStronglyMeasurable (fun r => (V r).symm v) volume) :
    (((1/2 : ℂ) • unitaryOp D + areaWeightedOrbit V hV k hk) * (unitaryOp D).adjoint).adjoint v =
      (1/2 : ℂ) • v + ∫ r, conj (k r) • D ((V r).symm v) := by
  have hconj : Integrable (fun r => conj (k r)) :=
    hk.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      (ae_of_all _ fun r => by simp)
  have hInt := areaWeightedOrbit_integrable _ hconj v hInv
  change star (((1/2 : ℂ) • unitaryOp D + areaWeightedOrbit V hV k hk) * star (unitaryOp D)) v = _
  rw [star_mul, star_star]
  change D (((1/2 : ℂ) • unitaryOp D + areaWeightedOrbit V hV k hk).adjoint v) = _
  rw [weighted_adjoint_with_half D V hV k hk v hInv, map_add, map_smul, D.apply_symm_apply]
  change (1/2 : ℂ) • v + (unitaryOp D) (∫ r, conj (k r) • (V r).symm v) = _
  rw [← (unitaryOp D).integral_comp_comm hInt]
  simp only [map_smul]
  rfl

/-- The two unweighted physical primal columns, compared to the precise
ordinary cutoff trial on the same two label families. -/
theorem physicalPrimalOrbitTrial_column_bounds (w : Field x) (U : Unitary x.H x.H)
    (g : Amp) (hg : Amplitude g) (f : ℝ → Amp) (hf : OrbitBounds c f)
    {L : ℝ} (hL : 0 < L) (s : ℝ) {δ ε₁ ε₂ : ℝ}
    (hδ : ‖w.W (dilate L g) x.o - areaOrdinaryWeyl (x := x) U (dilate L g) x.o‖ ≤ δ)
    (hε₁ : (∫ r, ‖primalKernel s L⁻¹ r‖ *
      ‖w.W (dilate L (f r)) x.o - areaOrdinaryWeyl (x := x) U (dilate L (f r)) x.o‖) ≤ ε₁)
    (hε₂ : (∫ r, ‖primalKernel s L⁻¹ r‖ *
      ‖w.W (dilate L (g - f r)) x.o - areaOrdinaryWeyl (x := x) U (dilate L (g - f r)) x.o‖) ≤ ε₂) :
    let v := w.W (dilate L g) x.o
    let v₀ := areaOrdinaryWeyl (x := x) U (dilate L g) x.o
    let X := physicalPrimalOrbitTrial w g f hf L hL s
    let X₀ := ordinaryPrimalOrbitZ U (dilate L g) (fun r => dilate L (f r))
      (fun r => dilate_valid hL (hf.valid r)) (dilated_amp_continuous hL hf.valid hf.continuous) s L⁻¹
        (inv_pos.mpr hL) * (unitaryOp (areaOrdinaryWeyl (x := x) U (dilate L g))).adjoint
    ‖X v - X₀ v₀‖ ≤ δ/2 + ε₁ ∧ ‖X.adjoint x.o - X₀.adjoint x.o‖ ≤ ε₂ := by
  intro v v₀ X X₀
  let D := w.W (dilate L g)
  let D₀ := areaOrdinaryWeyl (x := x) U (dilate L g)
  let a (r : ℝ) := dilate L (f r)
  let W (r : ℝ) := w.W (a r)
  let W₀ (r : ℝ) := areaOrdinaryWeyl (x := x) U (a r)
  let k := primalKernel s L⁻¹
  have hk : Integrable k := primalKernel_integrable s (inv_pos.mpr hL)
  have ha (r : ℝ) : Amplitude (a r) := dilate_valid hL (hf.valid r)
  have hac : Continuous (fun r => ampLp (a r)) := dilated_amp_continuous hL hf.valid hf.continuous
  have hW (v : x.H.E) : AEStronglyMeasurable (fun r => W r v) volume :=
    (areaExteriorWeyl_strong_continuous w hL f hf.valid hf.continuous v).aestronglyMeasurable
  have hW₀ (v : x.H.E) : AEStronglyMeasurable (fun r => W₀ r v) volume :=
    (actual_weyl_continuous U a ha hac v).aestronglyMeasurable
  have hI : AEStronglyMeasurable (fun r => (W r).symm x.o) volume :=
    (physical_inverse_continuous w hL hf x.o).aestronglyMeasurable
  have hI₀ : AEStronglyMeasurable (fun r => (W₀ r).symm x.o) volume :=
    (actual_inverse_continuous U a ha hac x.o).aestronglyMeasurable
  let Z := (1/2 : ℂ) • unitaryOp D + areaWeightedOrbit W hW k hk
  let Z₀ := (1/2 : ℂ) • unitaryOp D₀ + areaWeightedOrbit W₀ hW₀ k hk
  have hX : X v = Z x.o := primal_forward_cancel D Z x.o
  have hX₀ : X₀ v₀ = Z₀ x.o := primal_forward_cancel D₀ Z₀ x.o
  constructor
  · have hb := areaWeylTrial_column_error w U a k hk hW hW₀
    rw [hX, hX₀]
    change ‖((1/2 : ℂ) • v + areaWeightedOrbit W hW k hk x.o) -
      ((1/2 : ℂ) • v₀ + areaWeightedOrbit W₀ hW₀ k hk x.o)‖ ≤ _
    rw [add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hb.trans hε₁))
    rw [norm_smul]
    have h := mul_le_mul_of_nonneg_left hδ (norm_nonneg (1/2 : ℂ))
    norm_num at h ⊢
    linarith
  · have hX' : X.adjoint x.o =
        (1/2 : ℂ) • x.o + ∫ r, conj (k r) • D ((W r).symm x.o) :=
      primal_adjoint_column D W hW k hk x.o hI
    have hX₀' : X₀.adjoint x.o =
        (1/2 : ℂ) • x.o + ∫ r, conj (k r) • D₀ ((W₀ r).symm x.o) :=
      primal_adjoint_column D₀ W₀ hW₀ k hk x.o hI₀
    have hconj : Integrable (fun r => conj (k r)) :=
      hk.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
        (ae_of_all _ fun r => by simp)
    have hb := areaOrbit_integral_sub_le (fun r => (W r).symm.trans D)
      (fun r => (W₀ r).symm.trans D₀) _ hconj x.o x.o
      (D.continuous.comp_aestronglyMeasurable hI) (D₀.continuous.comp_aestronglyMeasurable hI₀)
    have he (r : ℝ) : ‖D ((W r).symm x.o) - D₀ ((W₀ r).symm x.o)‖ =
        ‖w.W (dilate L (g - f r)) x.o - areaOrdinaryWeyl (x := x) U (dilate L (g - f r)) x.o‖ := by
      change ‖w.W (dilate L g) ((w.W (a r)).symm x.o) -
        areaOrdinaryWeyl (x := x) U (dilate L g) ((areaOrdinaryWeyl (x := x) U (a r)).symm x.o)‖ = _
      rw [areaWeyl_inverse w.W (fun hf hg => fixed_mark_weyl w hf hg) (ha r),
        areaWeyl_inverse (areaOrdinaryWeyl (x := x) U) (fun hf hg => areaOrdinaryWeyl_carried_mul U hf hg) (ha r),
        areaWeyl_two_column_error w U (dilate_valid hL hg) (amplitude_neg (ha r)),
        dilated_const_sub, add_comm (-dilate L (f r))]
    rw [hX', hX₀', add_sub_add_left_eq_sub]
    simp only [LinearIsometryEquiv.trans_apply, Complex.norm_conj, he] at hb
    exact hb.trans hε₂

end QG.Scalar.Measurements.Area.Resolvent
