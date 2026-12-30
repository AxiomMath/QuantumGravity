import QG.Scalar.Measurements.Area.Modular.AreaWickColumnCubic
import QG.Scalar.Measurements.Area.Modular.AreaWickComovingJointGraph
import QG.Scalar.Laboratory.Paths.PathLoadAdditive
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Canonical.Faces

/-! Physical interval displacements in the comoving cut and their joint half graph. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open scoped Topology ENNReal

namespace QG.Scalar.Measurements.Area.Physical

open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

def column (w : Field x) (B : FlatInverse e H I) (L : ℝ) (Y : Profile) : x.H.E :=
  (x.J.symm.trans (x.F.scaling L).symm) (intervalRead w B L Y x.o)

theorem fock_eq (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b) : x.F = S.fock c.hbar := by
  unfold Realized.F
  rw [hBoundary]
  rfl

theorem column_eq (w : Field x) (B : FlatInverse e H I)
    {L : ℝ} {Y : Profile} (hL : 0 < L) (hY : smoothList Y I.range)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b) :
    column w B L Y = (S.scaling L).symm (a.W S b (dilate L (B.test Y)) S.vac) := by
  have hVac : x.J x.F.o = x.o := by
    rw [← show x.o = x.F.o from x.Q.vacuum]
    exact fieldMap_preserves_vacuum hAssigned
  have hF := fock_eq a S b hBoundary
  change (x.F.scaling L).symm (x.J.symm (w.W (dilate L (B.test Y)) x.o)) = _
  have hf : Amplitude (B.test Y) := (B.finite Y hY).1
  rw [← hVac, field_action x a S b hBoundary w (dilate_valid hL hf),
    x.J.symm_apply_apply, hF]
  rfl

theorem column_sub_displacement (w : Field x) (B : FlatInverse e H I)
    {L : ℝ} {Y : Profile} (hL : 0 < L) (hY : smoothList Y I.range)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b) :
    column w B L Y - S.displacement (B.test Y) S.vac =
      QG.Scalar.Laboratory.areaComovingWeylDefect a S b L (B.test Y) := by
  have hf : Amplitude (B.test Y) := (B.finite Y hY).1
  have hOrd : (S.scaling L).symm (S.displacement (dilate L (B.test Y)) S.vac) =
      S.displacement (B.test Y) S.vac := by
    conv_lhs => rw [← S.scaling_vac hL, ← S.scaling_displacement hL hf]
    exact (S.scaling L).symm_apply_apply _
  rw [column_eq w B hL hY hAssigned a S b hBoundary, QG.Scalar.Laboratory.areaComovingWeylDefect,
    map_sub, hOrd]

private theorem x_two_of_energy {f : Amp} (hf : Amplitude f) (hEnergy : X 2 (toEnergy c f)) :
    X 2 f := by
  let small (k : Space3) := if ‖k‖ ≤ 1 then bracket k ^ 2 else 0
  let large (k : Space3) := if ‖k‖ ≤ 1 then 0 else (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have hSmall : Measurable small := by
    dsimp [small]
    exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (by unfold bracket; fun_prop) measurable_const
  have hLarge : Measurable large := by
    dsimp [large]
    exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const (by fun_prop)
  have hC : 0 < Real.sqrt c.hbar := Real.sqrt_pos.2 c.quantum
  have hSplit : xWeight 2 f =
      weightedAmp f small + weightedAmp (xWeight 2 (toEnergy c f)) large := by
    funext k
    by_cases hk : ‖k‖ ≤ 1
    · simp [small, large, hk, weightedAmp, xWeight]
    · have hp : 0 < Real.sqrt (c.hbar * ‖k‖) :=
        Real.sqrt_pos.2 (mul_pos c.quantum (lt_trans zero_lt_one (lt_of_not_ge hk)))
      change bracket k ^ 2 • f k =
        small k • f k + large k • (bracket k ^ 2 • (Real.sqrt (c.hbar * ‖k‖) • f k))
      simp only [small, large, hk, ↓reduceIte, zero_smul, zero_add, smul_smul]
      congr 1
      field_simp
  have hWeighted {g : Amp} (hg : Amplitude g) {r : Space3 → ℝ}
      (hr : Measurable r) (C : ℝ) (hC : ∀ k, |r k| ≤ C) : Amplitude (weightedAmp g r) := by
    refine ⟨fun i => ((hg.1 i).const_smul C).mono
      (hr.aestronglyMeasurable.smul (hg.1 i).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_), ?_⟩
    · change ‖r k • g k i‖ ≤ ‖C • g k i‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hC k).trans (le_abs_self _)) (norm_nonneg _)
    · exact hg.2.mono fun k hk => screen_smul ((r k : ℝ) : ℂ) hk
  rw [X, hSplit]
  apply amplitude_add
  · apply hWeighted hf hSmall 2
    intro k
    by_cases hk : ‖k‖ ≤ 1
    · simp only [small, hk, ↓reduceIte, bracket,
        Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖ ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ 1 + ‖k‖ ^ 2)]
      nlinarith [norm_nonneg k]
    · simp [small, hk]
  · apply hWeighted hEnergy hLarge (Real.sqrt c.hbar)⁻¹
    intro k
    by_cases hk : ‖k‖ ≤ 1
    · simp [large, hk, hC.le]
    · simp only [large, hk, ↓reduceIte]
      rw [abs_of_nonneg (by positivity)]
      exact inv_anti₀ hC (Real.sqrt_le_sqrt
        (le_mul_of_one_le_right c.quantum.le (lt_of_not_ge hk).le))

theorem column_defect_jointHalf (w : Field x) (B : FlatInverse e H I)
    {Y : Profile} (hY : B.Admitted Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b) :
    ∃ C > (0 : ℝ), ∀ L ≥ 1,
      (S.jointEnergy 1 1).graphBound (1/2)
        (column w B L Y - S.displacement (B.test Y) S.vac)
        (C * (Real.sqrt ((1 + Real.log L)^5) / L)) := by
  have hf := (B.finite Y hY.1).1
  have hX := x_two_of_energy hf (hY.2 2)
  obtain ⟨C, hC, hRate⟩ := QG.Scalar.Laboratory.areaWick_comoving_column_momentum_rate a S b
    (normAmp (xWeight 2 (B.test Y))) (by unfold normAmp; positivity)
  refine ⟨C, hC, fun L hL => ?_⟩
  rw [column_sub_displacement w B (zero_lt_one.trans_le hL) hY.1 hAssigned a S b hBoundary]
  exact hRate hL hf hX le_rfl

end QG.Scalar.Measurements.Area.Physical
