import QG.Oscillator.MatrixLaw
import QG.Oscillator.BandTrial
import QG.Oscillator.FieldGraphs

/-! The exact finite eigen-equation and uniform gap pass to the full
form realization. All spectra here use the raw origin until subtraction
by the common eigenvalue κ. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n r w h : ℕ} {c B L b₀ κ Δ δ : ℝ} {σ : Fin n → ℂ}
  {T V K : Entries n} {d : Occupation n → ℝ} {f : Occupation n → ℂ}
  {b : HilbertBasis (Occupation n) ℂ H.E} {A : Spectrum H} {v : H.E}

/-- All hypotheses in this record concern only the finite band. -/
structure BandGround (r : ℕ) (V : Entries n) (f : Occupation n → ℂ) (κ Δ : ℝ) : Prop where
  unit : ∑ j ∈ lowBand n r, ‖f j‖^2 = 1
  eigen : ∀ i ∈ lowBand n r, ∑ j ∈ lowBand n r, V i j * f j = (κ:ℂ) * f i
  gap : ∀ u : Occupation n → ℂ,
    κ * (∑ j ∈ lowBand n r, ‖u j‖^2) +
      Δ * ((∑ j ∈ lowBand n r, ‖u j‖^2) - ‖∑ j ∈ lowBand n r, conj (f j) * u j‖^2) ≤
      (finiteMatrixForm (lowBand n r) V u u).re

theorem BandGround.norm (hg : BandGround r V f κ Δ) (b : HilbertBasis (Occupation n) ℂ H.E) :
    ‖bandVector b r f‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [bandVector,basis_sum_norm_sq,hg.unit,one_pow]

theorem BandGround.weaken (hg : BandGround r V f κ Δ) (b : HilbertBasis (Occupation n) ℂ H.E)
    (hle : δ ≤ Δ) : BandGround r V f κ δ := by
  refine ⟨hg.unit,hg.eigen,fun u => le_trans ?_ (hg.gap u)⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right hle
  have hu := norm_inner_le_norm (𝕜 := ℂ) (bandVector b r f) (∑ i ∈ lowBand n r, u i • b i)
  rw [hg.norm b,one_mul,inner_bandVector_sum,Finset.inter_self] at hu
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [basis_sum_norm_sq] at h₂
  exact sub_nonneg.mpr h₂

structure TrueGround (A : Spectrum H) (v : H.E) (κ Δ : ℝ) : Prop where
  positive : 0 < Δ
  unit : ‖v‖ = 1
  eigen : Graph A.operator v (κ • v)
  gap : ∀ x y, Graph A.root x y →
    κ * ‖x‖^2 + Δ * (‖x‖^2 - ‖⟪v,x⟫_ℂ‖^2) ≤ ‖y‖^2
  rawPositive : A.nonnegative

theorem SectionControl.trueGround (hs : SectionControl r w h c B L T (reference b₀ K) d)
    (hA : MatrixLaw b T A) (hb : BandBounds σ r c B b₀ K)
    (hg : BandGround r (reference b₀ K) f κ Δ) (hδ : 0 < δ) (hle : δ ≤ Δ)
    (htop : κ + δ ≤ b₀ * ((r : ℝ)+1)) : TrueGround A (bandVector b r f) κ δ := by
  refine ⟨hδ,hg.norm b,hb.matrix.graph_bandVector b f b₀ κ hg.eigen hA.form.columns hs.exact_on,
    fun x y hxy => gapOfFormCore hA.form ?_ hxy,hA.form.nonnegative⟩
  exact fun s u => (hb.matrix.reference_floor b f (hs.coercive.pos.trans_le hb.slope)
    htop (hg.weaken b hle).gap s u).trans (hs.dominates s u)

theorem reference_high (hA : MatrixLaw b (reference b₀ K) A)
    (hK : BandMatrix σ r K) (κ : ℝ) (j : Occupation n) (hj : r < level j) :
    ∃ e : ℝ, Graph (addSpectrum A (-κ)).operator (b j) (e • b j) := by
  obtain ⟨y,hy,hy'⟩ := hA.form.columns j
  have he : y = (b₀ * level j) • b j := by
    apply b.repr.injective
    apply lp.ext
    funext i
    change b.repr y i = b.repr ((b₀ * level j) • b j) i
    have hk : K i j = 0 := by
      by_contra hn
      exact hj.not_ge (hK.band i j hn).2
    rw [hy',reference,Pi.add_apply,Pi.add_apply,hk,add_zero,← Complex.coe_smul,map_smul,
      b.repr_self,lp.coeFn_smul,Pi.smul_apply,lp.single_apply]
    by_cases h : i = j
    · subst i; simp
    simp [diagEntry_ne _ h,h]
  refine ⟨b₀ * level j + -κ,?_⟩
  rw [add_smul,← he]
  exact (addSpectrumGraph _ _ _ _).mpr hy

namespace TrueGround

theorem operator_gap (hv : TrueGround A v κ Δ) (x y : H.E) (hg : Graph A.operator x y) :
    κ * ‖x‖^2 + Δ * (‖x‖^2 - ‖⟪v,x⟫_ℂ‖^2) ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨z,hz,_⟩ := (rootSquare hv.rawPositive _ _).mp hg
  rw [← rootNormPair hv.rawPositive hz hg]
  exact hv.gap _ _ hz

theorem minimum (hv : TrueGround A v κ Δ) : Minimum A.operator κ (addSpectrum A (-κ)) := by
  have hs (x y : H.E) : Graph (addSpectrum A (-κ)).operator x y ↔
      Graph A.operator x (y + κ • x) := by
    have hh := addSpectrumGraph A (-κ) x (y + κ • x)
    rwa [neg_smul,add_neg_cancel_right] at hh
  have hpos : (addSpectrum A (-κ)).nonnegative := by
    apply (subtractNonnegative A κ).mpr
    intro x y hxy
    have hu := norm_inner_le_norm (𝕜 := ℂ) v x
    rw [hv.unit,one_mul] at hu
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hv.positive.le (sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg _) hu 2)))) (hv.operator_gap x y hxy)
  exact ⟨hpos,lower_of_shift hpos hs,⟨v,norm_ne_zero_iff.mp (by rw [hv.unit]; norm_num),
    (hs _ _).mpr (by rw [zero_add]; exact hv.eigen)⟩,hs⟩

theorem simple (hv : TrueGround A v κ Δ) {x : H.E}
    (h : Graph (addSpectrum A (-κ)).operator x 0) : x = ⟪v,x⟫_ℂ • v := by
  have he := (hv.minimum.shifted x 0).mp h
  rw [zero_add] at he
  exact eigen_eq_projection_of_gap hv.unit hv.positive (fun hg => hv.operator_gap _ _ hg) he

theorem projection (hv : TrueGround A v κ Δ) (x : H.E) :
    (addSpectrum A (-κ)).P {0} x = ⟪v,x⟫_ℂ • v := by
  let E := addSpectrum A (-κ)
  have hv₀ : Graph E.operator v 0 :=
    (hv.minimum.shifted _ _).mpr (by rw [zero_add]; exact hv.eigen)
  have hfix := Recognition.projectGround E v hv₀
  have hh := (Recognition.fromSpectral E).flip (measurableSet_singleton (0:ℝ)) v x
  change ⟪E.P {0} v,x⟫_ℂ = ⟪v,E.P {0} x⟫_ℂ at hh
  rw [hfix] at hh
  exact (hv.simple (Recognition.groundProject E x)).trans (congrArg (· • v) hh.symm)

theorem oriented_eq (hv : TrueGround A v κ Δ) {hbar : ℝ} (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc n) :
    oriented hh U (addSpectrum A (-κ)) hv.minimum.attained v = v := by
  have hfix := Recognition.projectGround (addSpectrum A (-κ)) v
    ((hv.minimum.shifted _ _).mpr (by rw [zero_add]; exact hv.eigen))
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv.unit]; norm_num)
  rw [oriented_of_ne _ _ _ _ _ (by rwa [hfix]),hfix,NormedSpace.normalize,hv.unit,
    inv_one,one_smul]

end TrueGround

theorem fitted_core_trial {hbar : ℝ} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}
    {M : PhasePoly n} (he : RealEven σ M)
    (hA : MatrixLaw (occupationBasis hh U) (weylEntry hh U M) A)
    (hg : TrueGround A (bandVector (occupationBasis hh U) r f) κ Δ) :
    ∃ q : SymbolPoly n, Geometry.symbol q = M ∧ (∀ a ∈ q, a.2.length ≤ M.totalDegree) ∧
      OnCore A.operator U hbar (fun l x => Represents U x (quantize hbar q l)) ∧
      CoreTrial hh U q (bandPoly hh U r f) κ Δ := by
  obtain ⟨q,hq,hdeg⟩ := symbol_list_of_conjSymbol_eq M he.real
  subst M
  exact ⟨q,rfl,hdeg,onCore_of_columns hA.form.columns hA.core,
    coreTrial_of_columns hA.form.columns r f hg.positive hg.unit hg.eigen hg.operator_gap⟩

end QG.Oscillator
