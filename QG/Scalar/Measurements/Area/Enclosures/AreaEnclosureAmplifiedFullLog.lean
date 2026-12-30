import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLogTruncation
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRadialOccupationForm

/-! Full-carrier logarithmic comparison on the physical momentum graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors)
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

variable {K : Hilbert} {hbar : ℝ}

/-- The sector premise supplied by the one-particle form comparison, on
arbitrary mixed inputs with a physical momentum root. -/
def AmplifiedMixedComparison (F : Fock K hbar) (W : Spectrum K) (C R : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a p : ι → dialScreen),
    (∀ i, Graph (positiveMomentRoot areaEnclosureScreenMomentum) (a i) (p i)) →
    ∀ (n : ℕ) (d : ι → ℂ),
      ∃ r : K.E, Graph (amplifiedAdditiveRoot W n)
        (∑ i, d i • screenExpOccupation F n (a i)) r ∧
        ‖r‖ ^ 2 ≤ C * (R * (n : ℝ) * ‖∑ i, d i • screenExpOccupation F n (a i)‖ ^ 2 +
          coherentOccupationForm n a p d)

set_option maxHeartbeats 1600000 in
private theorem amplifiedLogCut_coherent_bound (F : Fock K hbar)
    (A : PartialOp areaEnclosureScreenHilbert) (W : Spectrum K)
    (hGraph : coherentWeightGraph F A = (W.operator.graph : Set (K.E × K.E)))
    {C R : ℝ} (hR : 1 ≤ R) (hCompare : AmplifiedMixedComparison F W C R)
    {ι : Type} [Fintype ι] (a p : ι → dialScreen) (d : ι → ℂ)
    (hp : ∀ i, Graph (positiveMomentRoot areaEnclosureScreenMomentum) (a i) (p i))
    (m : ℕ) {y : K.E}
    (hy : Graph ((enclosureBudgetSpectrum F R).power (1/2)) (∑ i, d i • screenExp F (a i)) y) :
    let v := ∑ i, d i • screenExp F (a i)
    ‖W.bounded (amplifiedLogCut m) v‖ ^ 2 ≤ Real.log 2 * ‖v‖ ^ 2 +
      (Real.log 3 + C / 2) * (‖y‖ ^ 2 - ‖v‖ ^ 2) := by
  classical
  intro v
  let z := W.bounded (amplifiedLogCut m) v
  let q := enclosureOccupation F
  have h₁ : 0 ≤ R := zero_le_one.trans hR
  have hs₁ (n : ℕ) : q n v = ∑ i, d i • screenExpOccupation F n (a i) := by
    simp only [v, map_sum, map_smul]
    rfl
  have hs₂ (n : ℕ) : q n z = W.bounded (amplifiedLogCut m) (q n v) :=
    (amplifiedOccupation_bounded_commutes F A W hGraph n (amplifiedLogCut_continuous m)
      (amplifiedLogCut_bb m) v).symm
  have ht (n : ℕ) : ‖q n z‖ ^ 2 ≤ Real.log 2 * ‖q n v‖ ^ 2 +
      (Real.log 3 + C / 2) * (‖q n y‖ ^ 2 - ‖q n v‖ ^ 2) := by
    obtain ⟨r, hr, hrb⟩ := hCompare a p hp n d
    obtain ⟨s, hs, hsn⟩ := amplifiedOccupation_additiveForm F areaEnclosureScreenMomentum
      (radialAmplifiedSpectrum F) (radialAmplifiedSpectrum_nonnegative F) (radialAmplifiedGraph F)
      n a p hp d
    rw [← hs₁ n] at hr hrb hs
    rw [← hsn] at hrb
    have hBudget := enclosureBudget_occupation_norm F h₁ n hy hs
    have hAbsorb : (n : ℝ) * Real.log 3 * ‖q n v‖ ^ 2 ≤
        Real.log 3 * ((n : ℝ) * R * ‖q n v‖ ^ 2 + ‖s‖ ^ 2) := by
      have hn : (n : ℝ) ≤ (n : ℝ) * R := by
        simpa using mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)
      have hh := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖q n v‖)
      have hlog := mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_right (sq_nonneg ‖s‖)))
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
      simpa only [mul_assoc, mul_left_comm (Real.log 3)] using hlog
    rw [hs₂ n]
    have hc := amplifiedLogCut_occupation_bound W n m hr
    change ‖q n y‖ ^ 2 = (1 + (n : ℝ) * R) * ‖q n v‖ ^ 2 + ‖s‖ ^ 2 at hBudget
    rw [hBudget]
    nlinarith only [hc, hrb, hAbsorb]
  have hV := ordinary_occupation_norm_hasSum F v
  have hY := ordinary_occupation_norm_hasSum F y
  have hZ := ordinary_occupation_norm_hasSum F z
  have hSum := (hV.mul_left (Real.log 2)).add ((hY.sub hV).mul_left (Real.log 3 + C / 2))
  change ‖z‖ ^ 2 ≤ _
  rw [← hZ.tsum_eq, ← hSum.tsum_eq]
  exact hZ.summable.tsum_le_tsum ht hSum.summable

private theorem annularSpan_coherent (F : Fock K hbar) {v : K.E}
    (hv : v ∈ (sectors F).annularSpan 1) :
    ∃ (ι : Type) (_ : Fintype ι) (a p : ι → dialScreen) (d : ι → ℂ),
      (∀ i, Graph (positiveMomentRoot areaEnclosureScreenMomentum) (a i) (p i)) ∧
        v = ∑ i, d i • screenExp F (a i) := by
  classical
  let Z := {z : Label // BoundedLabel 1 z}
  let f (z : Z) : K.E := (sectors F).expVec (amplitude 1 z.val)
  have hs : v ∈ Submodule.span ℂ (range f) := by
    have he : range f = (fun z => (sectors F).expVec (amplitude 1 z)) '' {z | BoundedLabel 1 z} := by
      ext u
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.val, z.property, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z,hz⟩, rfl⟩
    rw [he]
    exact hv
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  choose a p hExp hp using fun i : c.support => enclosure_annular_label F i.val.property
  refine ⟨c.support, inferInstance, a, p, fun i => c i.val, hp, ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hExp i]

set_option maxHeartbeats 1600000 in
/-- The maximal positive logarithm is bounded on the original full physical
momentum form domain, with the same amplified spectrum and sector constant. -/
theorem amplifiedFullLog_comparison (F : Fock K hbar)
    (A : PartialOp areaEnclosureScreenHilbert) (W : Spectrum K)
    (hGraph : coherentWeightGraph F A = (W.operator.graph : Set (K.E × K.E)))
    {C R : ℝ} (hR : 1 ≤ R) (hCompare : AmplifiedMixedComparison F W C R)
    {v y : K.E} (hy : Graph ((enclosureBudgetSpectrum F R).power (1/2)) v y) :
    ∃ z : K.E, Graph (amplifiedPositiveLogRoot W) v z ∧
      ‖z‖ ^ 2 ≤ Real.log 2 * ‖v‖ ^ 2 + (Real.log 3 + C / 2) * (‖y‖ ^ 2 - ‖v‖ ^ 2) := by
  let D := (enclosureBudgetSpectrum F R).power (1/2)
  let L (v y : K.E) := Real.log 2 * ‖v‖ ^ 2 + (Real.log 3 + C / 2) * (‖y‖ ^ 2 - ‖v‖ ^ 2)
  let Q : Set (K.E × K.E) := {p | Graph D p.1 p.2 ∧ p.1 ∈ (sectors F).annularSpan 1}
  have hcore := (sectors F).joint_power_core (h := 1) (s := R) (p := 1/2)
    zero_lt_one (zero_le_one.trans hR) (by norm_num)
  have hv : (v,y) ∈ closure Q := by
    rw [Metric.mem_closure_iff]
    obtain ⟨hd, hy'⟩ := hy
    intro ε hε
    obtain ⟨w, hw, hdist⟩ := hcore.2 ⟨v,hd⟩ ε hε
    refine ⟨((w : K.E),D w), ⟨⟨w.property,rfl⟩,hw⟩, ?_⟩
    change ‖v - (w : K.E)‖ ^ 2 + ‖D ⟨v,hd⟩ - D w‖ ^ 2 < ε ^ 2 at hdist
    rw [hy'] at hdist
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨(sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hdist),
      (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
        ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hdist)⟩
  have hb (m : ℕ) : ‖W.bounded (amplifiedLogCut m) v‖ ^ 2 ≤ L v y := by
    let E : Set (K.E × K.E) := {p | ‖W.bounded (amplifiedLogCut m) p.1‖ ^ 2 ≤ L p.1 p.2}
    have hE : IsClosed E := by
      apply isClosed_le
      · exact (((W.bounded (amplifiedLogCut m)).continuous.comp continuous_fst).norm).pow 2
      · dsimp [L]
        fun_prop
    apply (closure_minimal (t := E) ?_ hE) hv
    rintro ⟨u,w⟩ ⟨hu, hSpan⟩
    obtain ⟨ι, hf, a, p, d, hp, rfl⟩ := annularSpan_coherent F hSpan
    exact amplifiedLogCut_coherent_bound F A W hGraph hR hCompare a p d hp m hu
  have hL : 0 ≤ L v y := (sq_nonneg _).trans (hb 0)
  obtain ⟨z, hz, hn⟩ := graphOfCutBound (S := W) (l := atTop)
    amplifiedPositiveLogRoot_measurable (fun m => (amplifiedLogCut_bb m).1)
    (ae_of_all _ amplifiedLogCut_tendsto) (C := Real.sqrt (L v y))
    (Frequently.of_forall fun m => ⟨_, graphBounded W (amplifiedLogCut_bb m) v,
      (Real.le_sqrt (norm_nonneg _) hL).mpr (hb m)⟩)
  exact ⟨z, hz, (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hL)⟩

section Physical

variable {c₀ : Constants} {x : Realized c₀} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The physical comparison is uniform in the cutoff radius and in all
original Fock columns on the maximal momentum form domain. -/
theorem physical_enlarged_amplifiedFullLog_bound (B : FlatInverse e H I) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ (1 : ℝ), ∀ KR : Spectrum areaEnclosureScreenHilbert,
      TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) →
      ∀ (W : Spectrum x.H), W.nonnegative →
        coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) =
          (W.operator.graph : Set (x.H.E × x.H.E)) →
        ∀ {v y : x.H.E}, Graph ((enclosureBudgetSpectrum x.F R).power (1/2)) v y →
          ∃ z : x.H.E, Graph (amplifiedPositiveLogRoot W) v z ∧
            ‖z‖ ^ 2 ≤ Real.log 2 * ‖v‖ ^ 2 + (Real.log 3 + C / 2) * (‖y‖ ^ 2 - ‖v‖ ^ 2) := by
  obtain ⟨C,hC,hBound⟩ := physical_enlarged_amplifiedAdditiveForm_bound B t
  exact ⟨C, hC, fun R hR KR hKR W hW hWGraph _ _ hy =>
    amplifiedFullLog_comparison x.F _ W hWGraph hR
      (hBound R hR KR hKR W hW hWGraph.le) hy⟩

end Physical
end QG.Scalar.Laboratory.Enlargement
