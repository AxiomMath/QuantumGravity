import QG.Scalar.Measurements.Area.Synthesis.MeshJets
import QG.Scalar.Measurements.Area.Synthesis.MeshExceptional
import QG.Scalar.Measurements.Area.Synthesis.MeshPrice

/-! The good-event jet estimate and the exceptional fourth moment bound
feed the projected white monomial consumer on the original Segal law. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Measurements.Area.Physical
open QG.Scalar.Geometry.NativeCoherentAnalytic
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

/-- One estimate at a covered good point, retaining the common central
factor of the choice sum until after reconstruction. -/
theorem mesh_jet_reconstruction {η ι : Type} [Fintype η] [Fintype ι]
    (F₀ : ℂ) (m raw ideal : η → ℂ) (p q : ι → ℂ) (E : η → ℝ)
    (hApprox : ∀ j, ‖raw j - Complex.exp F₀ * ideal j‖ ≤ E j)
    (hSum : ∑ j, m j * ideal j = ∏ i, p i)
    {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hp : ∀ i, ‖p i‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ B) (hFit : ∀ i, ‖p i - q i‖ ≤ ε) :
    ‖(∑ j, m j * raw j) - ∏ i, q i‖ ≤
      (∑ j, ‖m j‖ * E j) + (‖Complex.exp F₀ - 1‖ * B^Fintype.card ι +
        (Fintype.card ι : ℝ) * ε * B^Fintype.card ι) := by
  have h := mesh_jet_choice_error F₀ m raw ideal E hApprox
  rw [hSum] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp F₀ * ∏ i, p i) _).trans
    (add_le_add h (mixedDifference_remove_centre F₀ p q hB hε hp hq hFit))

open private whiteLinear_complex_memLp from QG.Scalar.Measurements.Area.Synthesis.WhiteCoherent

theorem whiteMonomialCoordinate_memLp_four {K : Hilbert} (S : Sectors K) (b : WhiteBasis)
    {f : Amp} (hf : Amplitude f) (r : ℝ) (k : ℕ) :
    MemLp (fun x => whiteMonomialCoordinate b f hf r x ^ k) 4 Gaussian.law := by
  have hg (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (whiteMonomialCoordinate b f hf r) p Gaussian.law := by
    have hu := whiteLinear_complex_memLp S b (whiteReal f hf) p hp
    have hv := whiteLinear_complex_memLp S b (whiteImag f hf) p hp
    change MemLp (fun y => -Complex.I * ((whiteLinear b (whiteReal f hf) y : ℂ) +
      Complex.I * whiteLinear b (whiteImag f hf) y) / (r : ℂ)) p Gaussian.law
    simpa only [Pi.add_apply, div_eq_mul_inv] using
      ((hu.add (hv.const_mul Complex.I)).const_mul (-Complex.I)).mul_const (r : ℂ)⁻¹
  by_cases hk : k = 0
  · simpa [hk] using (memLp_const (μ := Gaussian.law) (p := 4) (1 : ℂ))
  have hkt : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
  have hk₀ : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hinf : 4 * (k : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hkt
  apply (memLp_norm_iff ((hg 4 (by norm_num)).aestronglyMeasurable.pow k)).mp
  simpa only [Pi.pow_apply, norm_pow, ENNReal.toReal_natCast, Real.rpow_natCast,
    ENNReal.mul_div_cancel_right hk₀ hkt] using
    (hg (4 * (k : ℝ≥0∞)) hinf).norm_rpow_div (k : ℝ≥0∞)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- On the finite exterior mesh, a per-cell product error and uniform
fourth-moment budgets for the deterministic labels give the exact
commutant monomial conclusion. -/
theorem projected_white_monomial_of_gaussian_mesh {ι η α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype η] [DecidableEq α] (w : Field x) (B : FlatInverse e H I) (species : Set Species)
    (b : WhiteBasis) {Y : Profile} (hY : B.Admitted Y) (L U T D : ℝ) (k : ℕ)
    {N : ℕ} {ρ δ : ℝ} (hδ : 0 < δ) (u : ι → realFrameSpace)
    (J : η → Finset α)
    (Left : (ι → MeshCoordinate N) → η → Op x.H)
    (Vertex : (ι → MeshCoordinate N) → η → Finset α → Op x.H)
    (F : (ι → MeshCoordinate N) → η → Finset α → (ℕ → ℝ) → ℂ)
    (m : (ι → MeshCoordinate N) → η → (ℕ → ℝ) → ℂ)
    (C M₄ E₄ : (ι → MeshCoordinate N) → η → ℝ)
    (support G : Set (ℕ → ℝ)) (hSupport : MeasurableSet support) (hG : MeasurableSet G)
    (hGoodSupport : ∀ᵐ y ∂Gaussian.law, y ∈ G → y ∈ support) {eGood eBad : ℝ}
    (heGood : 0 ≤ eGood) (heBad : 0 ≤ eBad) (he : eGood + eBad ≤ Real.exp (-U^2))
    (hBudget : Real.log (1 + ∑ i, ∑ j, ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j)) ≤ U ^ D) :
    let S := sectors x.F
    let A := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
    let target (y : ℕ → ℝ) := whiteMonomialCoordinate b (projectedAmplitude c hY.1 T)
      (projectedAmplitude_valid c hY.1 T) (max 1 (normAmp (B.test Y))) y ^ k
    let cells := fun i => meshCell N ρ (whiteVariables b u) i ∩ support
    (∀ i j, Left i j ∈ commutant A) →
    (∀ i j V, V ⊆ J j → Vertex i j V ∈ commutant A) →
    (∀ i j V, V ⊆ J j → ‖Vertex i j V‖ ≤ C i j) →
    (∀ i j q, ∀ᵐ y ∂Gaussian.law, S.gaussian b (Left i j q) y = m i j y * S.gaussian b q y) →
    (∀ i j V, V ⊆ J j → ∀ᵐ y ∂Gaussian.law,
      S.gaussian b (Vertex i j V S.vac) y = (cells i).indicator (F i j V) y) →
    (∀ i j, 0 ≤ M₄ i j) →
    (∀ i j, AEStronglyMeasurable (m i j) Gaussian.law) →
    (∀ i j, ∀ᵐ y ∂Gaussian.law, ‖m i j y‖ ≤ M₄ i j) →
    (∀ i j V, V ⊆ J j → MemLp (F i j V) 4 Gaussian.law) →
    (∀ i j V, V ⊆ J j → lpNorm (F i j V) 4 Gaussian.law ≤ E₄ i j) →
    (∀ i, ∀ᵐ y ∂Gaussian.law, y ∈ G → y ∈ cells i →
      ‖target y - ∑ j, m i j y * normalizedDifference δ (J j) (fun V => F i j V y)‖ ≤ eGood) →
    ((lpNorm target 4 Gaussian.law + ∑ i, ∑ j, M₄ i j * ((2 / δ) ^ (J j).card * E₄ i j)) *
      Real.sqrt (Real.sqrt (Gaussian.law.real Gᶜ)) ≤ eBad) →
    ∃ Q : Op x.H, Q ∈ commutant A ∧
      ‖(S.gaussian b).symm (sqRep Gaussian.law target) - Q x.F.o‖ ≤ Real.exp (-U^2) ∧
      Real.log (1 + ‖Q‖) ≤ U ^ D := by
  intro S A target cells hLeft hVertex hC hLeftRead hVertexRead hM₄ hm hmB hF hE₄ hGood hBad
  have hD (i : ι → MeshCoordinate N) : MeasurableSet (cells i) :=
    (meshCell_measurable N ρ (fun k => (measurable_pi_apply k).comp (whiteVariables_measurable b u)) i).inter hSupport
  have hDisjoint : Pairwise (fun i j => Disjoint (cells i) (cells j)) :=
    fun _ _ hij => (meshCell_disjoint N ρ (whiteVariables b u) hij).mono
      Set.inter_subset_left Set.inter_subset_left
  have hCover : ∀ᵐ y ∂Gaussian.law, y ∈ G → ∃ i, y ∈ cells i := by
    filter_upwards [hGoodSupport] with y hy hG'
    obtain ⟨i, hi⟩ := meshCell_cover N ρ (whiteVariables b u) y
    exact ⟨i, hi, hy hG'⟩
  let actual (y : ℕ → ℝ) := ∑ i, (cells i).indicator (fun z => ∑ j, m i j z *
    normalizedDifference δ (J j) (fun V => F i j V z)) y
  obtain ⟨hActual, hMoment⟩ :=
    mesh_column_lpNorm_fourth hδ J cells F m M₄ E₄ hM₄ hD hm hmB hF hE₄
  have hTarget : MemLp target 4 Gaussian.law :=
    whiteMonomialCoordinate_memLp_four S b (projectedAmplitude_valid c hY.1 T) _ k
  apply projected_white_monomial_of_mesh w B species b hY L U T D k hδ J Left Vertex cells F m
    C G hG heGood heBad he hBudget hLeft hVertex hC hLeftRead hVertexRead
  · exact mesh_error_on_good_event cells hDisjoint target
      (fun i y => ∑ j, m i j y * normalizedDifference δ (J j) (fun V => F i j V y)) G eGood
      hCover hGood
  · exact gaussian_exceptional_square_le target actual hTarget hActual Gᶜ hG.compl heBad
      ((mul_le_mul_of_nonneg_right (add_le_add (le_refl (lpNorm target 4 Gaussian.law)) hMoment) (Real.sqrt_nonneg _)).trans hBad)

end QG.Scalar.Measurements.Area.Synthesis
