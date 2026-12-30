import QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualKernel
import QG.Scalar.Measurements.Area.Resolvent.AreaWeylTrialColumns
import QG.Scalar.Measurements.Area.Resolvent.AreaResolventWindow

/-! Transfer the two weighted Weyl errors to the central resolvent integral. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Recognition QG.Witness QG.Boson QG.Canonical.Null
open scoped ENNReal

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : QG.ScalarModel.Null.Band} {H : QG.ScalarModel.Null.Harmonics}

/-- Upper trial used with either the physical Weyl family or the ordinary
comparison on the same carrier. -/
def areaScalarWeylTrial (W : Amp → Unitary x.H x.H) (f : ℝ → Amp)
    (hW : ∀ u : x.H.E, AEStronglyMeasurable (fun t => W (f t) u) volume) (s : ℝ) :
    Op x.H :=
  areaWeightedOrbit (fun t => W (f t)) hW
    (areaScalarDualKernel s) (areaScalarDualKernel_integrable s)

private theorem areaScalarDual_weighted_error (d : ℝ → ℝ) (s : ℝ) :
    (∫ t, ‖areaScalarDualKernel s t‖ * d t) =
      Real.sqrt s * ∫ t, ‖areaScalarDualKernel 1 t‖ * d t := by
  rw [← integral_const_mul]
  congr 1
  funext t
  rw [areaScalarDualKernel_norm, areaScalarDualKernel_norm, Real.sqrt_one, one_mul, mul_assoc]

/-- A single error budget with the absolute kernel at parameter one
controls both columns for every positive resolvent parameter. The adjoint
column is bounded after the weight required by the quadratic trial. -/
theorem areaScalarDual_column_bounds (w : Field x) (U : Unitary x.H x.H) (f : ℝ → Amp) (g : Amp)
    (hf : ∀ t, Amplitude (f t)) (hg : Amplitude g) {s δ ε : ℝ} (hs : 0 < s)
    (hW : ∀ u : x.H.E, AEStronglyMeasurable (fun t => w.W (f t) u) volume)
    (hD : ∀ u : x.H.E, AEStronglyMeasurable (fun t => areaOrdinaryWeyl (x := x) U (f t) u) volume)
    (hWa : AEStronglyMeasurable (fun t => (w.W (f t)).symm (w.W g x.o)) volume)
    (hDa : AEStronglyMeasurable (fun t => (areaOrdinaryWeyl (x := x) U (f t)).symm (areaOrdinaryWeyl (x := x) U g x.o)) volume)
    (hδ : ‖w.W g x.o - areaOrdinaryWeyl (x := x) U g x.o‖ ≤ δ)
    (hε₁ : (∫ t, ‖areaScalarDualKernel 1 t‖ * ‖w.W (f t) x.o - areaOrdinaryWeyl (x := x) U (f t) x.o‖) ≤ ε)
    (hε₂ : (∫ t, ‖areaScalarDualKernel 1 t‖ *
        ‖w.W (-f t + g) x.o - areaOrdinaryWeyl (x := x) U (-f t + g) x.o‖) ≤ ε) :
    let C := areaScalarWeylTrial w.W f hW s
    let Q := areaScalarWeylTrial (areaOrdinaryWeyl (x := x) U) f hD s
    ‖(w.W g x.o - C x.o) - (areaOrdinaryWeyl (x := x) U g x.o - Q x.o)‖ ≤ δ + Real.sqrt s * ε ∧
      ‖((↑(Real.sqrt s)⁻¹ : ℂ) • C.adjoint (w.W g x.o)) -
        ((↑(Real.sqrt s)⁻¹ : ℂ) • Q.adjoint (areaOrdinaryWeyl (x := x) U g x.o))‖ ≤ ε := by
  dsimp only
  have h₁ := areaWeylTrial_column_error w U f _ (areaScalarDualKernel_integrable s) hW hD
  have h₂ := areaWeylTrial_adjoint_column_error w U f _ (areaScalarDualKernel_integrable s)
    hf hg hW hD hWa hDa
  rw [areaScalarDual_weighted_error] at h₁ h₂
  constructor
  · rw [show (w.W g x.o - areaScalarWeylTrial w.W f hW s x.o) -
        (areaOrdinaryWeyl (x := x) U g x.o - areaScalarWeylTrial (areaOrdinaryWeyl (x := x) U) f hD s x.o) =
        (w.W g x.o - areaOrdinaryWeyl (x := x) U g x.o) -
          (areaScalarWeylTrial w.W f hW s x.o - areaScalarWeylTrial (areaOrdinaryWeyl (x := x) U) f hD s x.o) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hδ
      (h₁.trans (mul_le_mul_of_nonneg_left hε₁ (Real.sqrt_nonneg _))))
  · have hpos := Real.sqrt_pos.2 hs
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    apply le_trans (mul_le_mul_of_nonneg_left (h₂.trans
      (mul_le_mul_of_nonneg_left hε₂ hpos.le)) (inv_nonneg.mpr hpos.le))
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Convert local single-Weyl estimates to the two whole-time error
budgets used by the central-window theorem. -/
theorem areaScalarDual_local_weyl_errors (w : Field x) (U : Unitary x.H x.H) (f : ℝ → Amp) (g : Amp)
    (hf : ∀ t, Amplitude (f t)) (hg : Amplitude g) (T : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hW : AEStronglyMeasurable (fun t => w.W (f t) x.o) volume)
    (hD : AEStronglyMeasurable (fun t => areaOrdinaryWeyl (x := x) U (f t) x.o) volume)
    (hWa : AEStronglyMeasurable (fun t => (w.W (f t)).symm (w.W g x.o)) volume)
    (hDa : AEStronglyMeasurable (fun t => (areaOrdinaryWeyl (x := x) U (f t)).symm (areaOrdinaryWeyl (x := x) U g x.o)) volume)
    (h₁ : ∀ t ∈ Ioc (-T) T, ‖w.W (f t) x.o - areaOrdinaryWeyl (x := x) U (f t) x.o‖ ≤ η)
    (h₂ : ∀ t ∈ Ioc (-T) T, ‖w.W (-f t + g) x.o - areaOrdinaryWeyl (x := x) U (-f t + g) x.o‖ ≤ η) :
    let ε := η / 2 + 4 * Real.exp (-(Real.pi * T)) / Real.pi
    (∫ t, ‖areaScalarDualKernel 1 t‖ * ‖w.W (f t) x.o - areaOrdinaryWeyl (x := x) U (f t) x.o‖) ≤ ε ∧
      (∫ t, ‖areaScalarDualKernel 1 t‖ *
        ‖w.W (-f t + g) x.o - areaOrdinaryWeyl (x := x) U (-f t + g) x.o‖) ≤ ε := by
  have ho : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hunit (a : Amp) : 0 ≤ ‖w.W a x.o - areaOrdinaryWeyl (x := x) U a x.o‖ ∧ ‖w.W a x.o - areaOrdinaryWeyl (x := x) U a x.o‖ ≤ 2 := by
    refine ⟨norm_nonneg _, (norm_sub_le _ _).trans_eq ?_⟩
    rw [(w.W a).norm_map, (areaOrdinaryWeyl (x := x) U a).norm_map, ho]
    norm_num
  have hm : AEStronglyMeasurable (fun t => ‖w.W (-f t + g) x.o - areaOrdinaryWeyl (x := x) U (-f t + g) x.o‖) volume := by
    refine (hWa.sub hDa).norm.congr (ae_of_all _ fun t => ?_)
    exact areaWeyl_adjoint_column_error w U (hf t) hg
  exact ⟨areaScalarDualKernel_error_le _ T (hW.sub hD).norm hη (fun t => hunit (f t)) h₁,
    areaScalarDualKernel_error_le _ T hm hη (fun t => hunit (-f t + g)) h₂⟩

private theorem generated_adjoint_mem {K : Hilbert} {M : Algebra K} {X : Op K}
    (hX : X ∈ generated M) : X.adjoint ∈ generated M := by
  intro Y hY
  have hY' : Y.adjoint ∈ commutant (M ∪ (fun Z => Z.adjoint) '' M) := by
    rintro Z (hZ | ⟨Z, hZ, rfl⟩)
    · exact (hY _ (Or.inr ⟨Z, hZ, rfl⟩)).star_left
    · have hc : Commute Y Z.adjoint.adjoint := by
        rw [ContinuousLinearMap.adjoint_adjoint]
        exact hY _ (Or.inl hZ)
      exact hc.star_left
  exact (hX _ hY').star_left

/-- Central-window comparison on the literal physical interval. The
ordinary Tomita columns enter through their unit bounds. The two error
integrals use the same orbit labels as the actual commutant trial. -/
theorem areaScalarDual_window_le (w : Field x) (U : Unitary x.H x.H) (B : FlatInverse e H I)
    (S : Set QG.ScalarModel.Null.Species) {L a b δ ε : ℝ} (hL : 0 < L)
    (ha : 0 < a) (hab : a ≤ b) (hε : 0 ≤ ε)
    (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t)) (g : Amp) (hg : Amplitude g)
    (hExterior : ∀ t Y, QG.ScalarModel.Null.chosen S Y → QG.ScalarModel.Null.smoothList Y I.range →
      (pairAmp (f t) (B.test Y)).im = 0)
    (X : ℝ → Op x.H) (hX : ∀ s ∈ Ioc a b, X s ∈ intervalAlgebra w B S L)
    (hW : ∀ u : x.H.E, AEStronglyMeasurable (fun t => w.W (dilate L (f t)) u) volume)
    (hD : ∀ u : x.H.E, AEStronglyMeasurable (fun t => areaOrdinaryWeyl (x := x) U (dilate L (f t)) u) volume)
    (hWa : AEStronglyMeasurable
      (fun t => (w.W (dilate L (f t))).symm (w.W g x.o)) volume)
    (hDa : AEStronglyMeasurable
      (fun t => (areaOrdinaryWeyl (x := x) U (dilate L (f t))).symm (areaOrdinaryWeyl (x := x) U g x.o)) volume)
    (hδ : ‖w.W g x.o - areaOrdinaryWeyl (x := x) U g x.o‖ ≤ δ)
    (hε₁ : (∫ t, ‖areaScalarDualKernel 1 t‖ *
        ‖w.W (dilate L (f t)) x.o - areaOrdinaryWeyl (x := x) U (dilate L (f t)) x.o‖) ≤ ε)
    (hε₂ : (∫ t, ‖areaScalarDualKernel 1 t‖ *
        ‖w.W (-dilate L (f t) + g) x.o - areaOrdinaryWeyl (x := x) U (-dilate L (f t) + g) x.o‖) ≤ ε) :
    let Q := areaScalarWeylTrial (areaOrdinaryWeyl (x := x) U) (fun t => dilate L (f t)) hD
    let A := fun s => areaOrdinaryWeyl (x := x) U g x.o - Q s x.o
    let D := fun s => (↑(Real.sqrt s)⁻¹ : ℂ) • (Q s).adjoint (areaOrdinaryWeyl (x := x) U g x.o)
    let ρ := δ + (1 + Real.sqrt b) * ε
    (∀ s ∈ Ioc a b, ‖A s‖ ≤ 1) →
    (∀ s ∈ Ioc a b, ‖D s‖ ≤ 1) →
    (∫⁻ s in Ioc a b, ENNReal.ofReal
      ((areaColumnTrial s (w.W g x.o) (w.W g x.o) x.o (X s) - (1+s)⁻¹) / s)) ≤
      (∫⁻ s in Ioc a b, ENNReal.ofReal ((‖A s‖ ^ 2 + ‖D s‖ ^ 2 - (1+s)⁻¹) / s)) +
        ENNReal.ofReal ((4 * ρ + 2 * ρ ^ 2) * Real.log (b / a)) := by
  let C := areaScalarWeylTrial w.W (fun t => dilate L (f t)) hW
  let Q := areaScalarWeylTrial (areaOrdinaryWeyl (x := x) U) (fun t => dilate L (f t)) hD
  let A := fun s : ℝ => areaOrdinaryWeyl (x := x) U g x.o - Q s x.o
  let D := fun s : ℝ => (↑(Real.sqrt s)⁻¹ : ℂ) • (Q s).adjoint (areaOrdinaryWeyl (x := x) U g x.o)
  let ρ := δ + (1 + Real.sqrt b) * ε
  have hδ₀ := (norm_nonneg _).trans hδ
  have hρε : ε ≤ ρ := by
    dsimp [ρ]
    nlinarith [mul_nonneg (Real.sqrt_nonneg b) hε]
  dsimp only
  intro hA hD'
  refine areaColumnTrial_window_le_of_close_dual_columns ha hab (hε.trans hρε)
    (w.W g x.o) x.o A D X C ?_ hA hD' ?_ ?_
  · intro s hs
    obtain ⟨Y, hY, _, hcol⟩ := areaScalarDual_commutant w B S hL s f hf hExterior hW
    have heq : Y = C s := by
      ext u
      exact hcol u
    have hmem : (X s).adjoint ∈ intervalAlgebra w B S L :=
      generated_adjoint_mem (hX s hs)
    have hc : Commute Y (X s).adjoint := hY _ hmem
    rw [← heq]
    exact hc.star_left
  · intro s hs
    have h := (areaScalarDual_column_bounds w U _ g (fun t => dilate_valid hL (hf t))
      hg (ha.trans hs.1) hW hD hWa hDa hδ hε₁ hε₂).1
    refine h.trans ?_
    dsimp [ρ]
    gcongr
    linarith [Real.sqrt_le_sqrt hs.2]
  · intro s hs
    exact (areaScalarDual_column_bounds w U _ g (fun t => dilate_valid hL (hf t))
      hg (ha.trans hs.1) hW hD hWa hDa hδ hε₁ hε₂).2.trans hρε

end QG.Scalar.Laboratory
