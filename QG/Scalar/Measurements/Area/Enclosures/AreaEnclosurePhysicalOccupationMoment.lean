import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureOccupationForm
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureEnlargedMoment

/-! Tensorization of the physical positive modular-moment comparison. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Spectral
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

variable {K : Hilbert} {hbar : ℝ} {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1200000

/-- The maximal one-particle square root for the positive spectral moment. -/
def positiveMomentRoot (S : Spectrum areaEnclosureScreenHilbert) :
    PartialOp areaEnclosureScreenHilbert :=
  S.mult (fun k => (Real.sqrt (max 0 k) : ℂ))

private theorem positiveMomentRoot_graphSum
    (S : Spectrum areaEnclosureScreenHilbert) (a b : ι → dialScreen) (d : ι → ℂ)
    (h : ∀ i, Graph (positiveMomentRoot S) (a i) (b i)) :
    Graph (positiveMomentRoot S) (∑ i, d i • a i) (∑ i, d i • b i) := by
  let V := (positiveMomentRoot S).graph
  have hsum : (∑ i, d i • (a i,b i)) ∈ V :=
    V.sum_mem (fun i _ => V.smul_mem _ (graphMem.mp (h i)))
  apply graphMem.mpr
  change (∑ i, d i • a i,∑ i, d i • b i) ∈ V
  convert hsum using 1
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst]
  · simp only [Prod.snd_sum, Prod.smul_snd]

private theorem oneParticle_root_norm_domination
    (A P : Spectrum areaEnclosureScreenHilbert) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h : ∀ v : dialScreen, areaEnclosurePositiveMoment A v ≤ ENNReal.ofReal C *
      (ENNReal.ofReal R * ENNReal.ofReal (‖v‖ ^ 2) + areaEnclosurePositiveMoment P v))
    {v b p : dialScreen} (hb : Graph (positiveMomentRoot A) v b)
    (hp : Graph (positiveMomentRoot P) v p) :
    ‖b‖ ^ 2 ≤ C * (R * ‖v‖ ^ 2 + ‖p‖ ^ 2) := by
  have hv := h v
  rw [(areaEnclosurePositiveMoment_form A v).2 b hb,
    (areaEnclosurePositiveMoment_form P v).2 p hp,
    ← ENNReal.ofReal_mul hR,
    ← ENNReal.ofReal_add (mul_nonneg hR (sq_nonneg _)) (sq_nonneg _),
    ← ENNReal.ofReal_mul hC] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv

/-- A first-moment bound on all one-particle vectors yields the finite
mixed occupation comparison on the maximal per-leg form domain of the
momentum. The corresponding modular root columns exist on this domain. -/
theorem coherentOccupation_positiveMoment_comparison
    (F : Fock K hbar) (A P : Spectrum areaEnclosureScreenHilbert)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hMoment : ∀ v : dialScreen, areaEnclosurePositiveMoment A v ≤ ENNReal.ofReal C *
      (ENNReal.ofReal R * ENNReal.ofReal (‖v‖ ^ 2) + areaEnclosurePositiveMoment P v))
    (a p : ι → dialScreen) (hp : ∀ i, Graph (positiveMomentRoot P) (a i) (p i)) :
    ∃ b : ι → dialScreen,
      (∀ i, Graph (positiveMomentRoot A) (a i) (b i)) ∧
      ∀ (n : ℕ) (d : ι → ℂ), coherentOccupationForm n a b d ≤ C *
        (R * (n : ℝ) * ‖∑ i, d i • screenExpOccupation F n (a i)‖ ^ 2 +
          coherentOccupationForm n a p d) := by
  have hfin (i : ι) : areaEnclosurePositiveMoment A (a i) < ⊤ := by
    refine (hMoment (a i)).trans_lt ?_
    rw [(areaEnclosurePositiveMoment_form P (a i)).2 (p i) (hp i)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
        ENNReal.ofReal_lt_top⟩)
  have hb (i : ι) : ∃ b, Graph (positiveMomentRoot A) (a i) b :=
    graphExists.mp ((areaEnclosurePositiveMoment_form A (a i)).1.mpr (hfin i))
  choose b hb using hb
  refine ⟨b,hb,fun n d => coherentOccupationForm_domination F n a b p C R ?_ d⟩
  intro e
  exact oneParticle_root_norm_domination A P hC hR hMoment
    (positiveMomentRoot_graphSum A a b e hb) (positiveMomentRoot_graphSum P a p e hp)

section Physical

variable {c₀ : Constants} {x : Realized c₀} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The physical modular-moment comparison tensorizes with its original
constant uniform in the enlargement radius, sector, finite families,
and their complex coefficients. -/
theorem physical_enlarged_mixed_occupation_moment
    (B : FlatInverse e H I) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ (1 : ℝ), ∀ KR : Spectrum areaEnclosureScreenHilbert,
      TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) →
      ∀ {ι : Type*} [Fintype ι] (a p : ι → dialScreen),
        (∀ i, Graph (positiveMomentRoot areaEnclosureScreenMomentum) (a i) (p i)) →
        ∃ b : ι → dialScreen, (∀ i, Graph (positiveMomentRoot KR) (a i) (b i)) ∧
          ∀ (n : ℕ) (d : ι → ℂ), coherentOccupationForm n a b d ≤ C *
            (R * (n : ℝ) * ‖∑ i, d i • screenExpOccupation x.F n (a i)‖ ^ 2 +
              coherentOccupationForm n a p d) := by
  obtain ⟨C,hC,hMoment⟩ := physical_enlarged_positiveMoment B t
  refine ⟨C,hC,fun R hR KR hKR _ _ a p hp => ?_⟩
  exact coherentOccupation_positiveMoment_comparison x.F KR areaEnclosureScreenMomentum
    hC (zero_le_one.trans hR) (hMoment R hR KR hKR) a p hp

end Physical

end QG.Scalar.Laboratory.Enlargement
