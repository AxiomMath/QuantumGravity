import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierKernel
import QG.Scalar.Geometry.Normalization.PriorGaussianProduct
import QG.Scalar.Geometry.Normalization.PriorGaussianOccupationLaws
import QG.Witness.SpectralStock

/-! The Gaussian Weyl average as a bounded function of the actual total number. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal Topology Classical

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition

variable {m n : ℕ} {p : Prior} {S : Tangent} {H : Hilbert} {ħ : ℝ}

theorem integrable_carrierGaussian {m : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : PhaseLabel m => Real.exp (-a * carrierRadius z)) := by
  simp only [carrierRadius, Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (μ := fun _ : PhaseIndex m => volume)
    (fun _ => integrable_exp_neg_mul_sq ha)

theorem integrable_gaussianWeylWeight :
    Integrable (gaussianWeylWeight (m := m)) := by
  change Integrable (fun z : PhaseLabel m => Real.exp (-carrierRadius z))
  simpa only [neg_mul, one_mul] using integrable_carrierGaussian (m := m) zero_lt_one

private def fockSectors (F : Fock H ħ) : Sectors H := ⟨F.wave,F.valid,F.inner,F.full⟩

private theorem fock_expVec_eq (F : Fock H ħ) {f : Amp} (hf : Amplitude f) :
    F.expVec f = (fockSectors F).expVec f := by
  apply (fockSectors F).ext
  intro j
  exact (F.exponential f hf j).trans ((fockSectors F).exponential hf j).symm

private theorem fock_weyl_eq (F : Fock H ħ) {f : Amp} (hf : Amplitude f) :
    F.D f = (fockSectors F).displacement f := by
  apply unitaryOnTotal (fockSectors F).total
  rintro ⟨g,hg⟩
  change F.D f ((fockSectors F).expVec g) = (fockSectors F).displacement f ((fockSectors F).expVec g)
  rw [(fockSectors F).ordinary hf hg, ← fock_expVec_eq F hg, F.ordinary _ _ hf hg,
    fock_expVec_eq F (amplitude_add hf hg)]
  rfl

private theorem fock_expVec_congr (F : Fock H ħ) {f g : Amp} (hf : Amplitude f)
    (hg : Amplitude g) (he : ampLp f = ampLp g) : F.expVec f = F.expVec g := by
  rw [fock_expVec_eq F hf, fock_expVec_eq F hg]
  apply (fockSectors F).expVec_congr hf hg
  exact (frameRep_ampLp hf).symm.trans (he.symm ▸ frameRep_ampLp hg)

set_option maxHeartbeats 1000000 in
theorem carrierWeyl_column_continuous (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) (t : ℝ) (v : H.E) :
    Continuous (fun z : PhaseLabel m => F.D (ampLabel D b (t • z)) v) := by
  let P := fun z : PhaseLabel m => ampLabel D b (t • z)
  have hpar : Continuous (fun z : PhaseLabel m => t • z) := (continuous_id : Continuous (id : PhaseLabel m → PhaseLabel m)).const_smul t
  have hLab : Continuous (fun z : PhaseLabel m => ampLp (P z)) := (ampLabel_continuous D b).comp hpar
  have hEq : (fun z : PhaseLabel m => F.D (P z) v) =
      (fun z : PhaseLabel m => (fockSectors F).displacement (P z) v) := by
    funext z
    rw [fock_weyl_eq F (ampLabel_valid D b (t • z))]
  change Continuous (fun z : PhaseLabel m => F.D (P z) v)
  rw [hEq, continuous_iff_continuousAt]
  intro z
  exact (fockSectors F).displacement_tendsto (u := P) (l := 𝓝 z)
    (fun w => ampLabel_valid D b (t • w)) (ampLabel_valid D b (t • z))
    (show Tendsto (fun w => ampLp (P w)) (𝓝 z) (𝓝 (ampLp (P z))) from hLab.continuousAt) v

theorem gaussianWeylWeight_continuous : Continuous (gaussianWeylWeight (m := m)) := by
  unfold gaussianWeylWeight carrierRadius
  fun_prop

private theorem gaussianWeyl_column_integrable (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) (t : ℝ) (v : H.E) :
    Integrable (fun z : PhaseLabel m => (gaussianWeylWeight z : ℂ) • F.D (ampLabel D b (t • z)) v) := by
  apply (integrable_gaussianWeylWeight.const_mul ‖v‖).mono'
  · exact (Complex.continuous_ofReal.comp gaussianWeylWeight_continuous).smul
        (carrierWeyl_column_continuous F D b t v) |>.aestronglyMeasurable
  · exact ae_of_all _ fun z => by
      rw [norm_smul, Complex.norm_real, (F.D _).norm_map,
        Real.norm_of_nonneg (show 0 ≤ gaussianWeylWeight _ from Real.exp_nonneg _), mul_comm]

private def gaussianWeylAverage (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) (t : ℝ) : Op H :=
  let T : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∫ z : PhaseLabel m, (gaussianWeylWeight z : ℂ) • F.D (ampLabel D b (t • z)) v
      map_add' := by
        intro v w
        simp_rw [map_add, smul_add]
        exact integral_add (gaussianWeyl_column_integrable F D b t v)
          (gaussianWeyl_column_integrable F D b t w)
      map_smul' := by
        intro c v
        change (∫ z : PhaseLabel m, _ • F.D (ampLabel D b (t • z)) (c • v)) = _
        simp_rw [map_smul, smul_comm (gaussianWeylWeight _ : ℂ) c]
        exact integral_smul _ _ }
  T.mkContinuous (∫ z : PhaseLabel m, gaussianWeylWeight z) fun v => by
    change ‖∫ z : PhaseLabel m, (gaussianWeylWeight z : ℂ) • F.D (ampLabel D b (t • z)) v‖ ≤ _
    apply (norm_integral_le_integral_norm _).trans_eq
    simp_rw [norm_smul, Complex.norm_real, (F.D _).norm_map,
      Real.norm_of_nonneg (show 0 ≤ gaussianWeylWeight _ from Real.exp_nonneg _)]
    exact integral_mul_const _ _

def dampOccupation (r : ℝ) (e : ℝ) : ℂ := (r ^ max 0 e : ℝ)

theorem dampOccupation_bounded {r : ℝ} (hr : 0 < r) (h₁ : r ≤ 1) :
    IsBoundedBorel (dampOccupation r) := by
  refine ⟨(Complex.continuous_ofReal.comp ((Real.continuous_const_rpow hr.ne').comp
    (continuous_const.max continuous_id))).measurable, 1, fun e => ?_⟩
  rw [dampOccupation, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  exact Real.rpow_le_one hr.le h₁ (le_max_left _ _)

private theorem fock_number_bounded_wave (F : Fock H ħ) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) (j : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, F.wave j (F.number.bounded f v) k = f (j : ℝ) • F.wave j v k := by
  let A := fockSectors F
  let q (i : WaveIndex) (_ : Shell i.1) : ℝ := i.1
  have hq (i : WaveIndex) : Measurable (q i) := measurable_const
  have hp (G : Set ℝ) (hG : MeasurableSet G) (w : H.E) (i : WaveIndex) :
      ∀ᵐ k ∂waveMeasure i,
        A.coordinate i (F.number.P G w) k = if q i k ∈ G then A.coordinate i w k else 0 := by
    filter_upwards [F.count G hG i.1 w, A.coordinate_ae i (F.number.P G w), A.coordinate_ae i w]
      with k hk hu hv
    rw [hu]
    by_cases h : q i k ∈ G
    · rw [ite_eq_left h, hv]
      rw [ite_eq_left (show (i.1 : ℝ) ∈ G from h)] at hk
      exact congrFun hk i.2
    · rw [ite_eq_right h]
      rw [ite_eq_right (show (i.1 : ℝ) ∉ G from h)] at hk
      exact congrFun hk i.2
  refine (ae_all_iff.2 fun i : Spins j => ?_).mono fun k hk => funext hk
  filter_upwards [QG.Spectral.sectorBounded A.coordinate_sum hq hp hf v ⟨j, i⟩,
    A.coordinate_ae ⟨j, i⟩ (F.number.bounded f v), A.coordinate_ae ⟨j, i⟩ v] with k hk hu hv
  exact hu.symm.trans (hk.trans (congrArg (f (j : ℝ) * ·) hv))

private theorem dampOccupation_coherent (F : Fock H ħ) {r : ℝ} (hr : 0 < r) (h₁ : r ≤ 1)
    {f : Amp} (hf : Amplitude f) :
    F.number.bounded (dampOccupation r) (F.expVec f) = F.expVec ((r : ℂ) • f) := by
  apply (fockSectors F).ext
  intro j
  filter_upwards [fock_number_bounded_wave F (dampOccupation_bounded hr h₁) j (F.expVec f),
    F.exponential f hf j, F.exponential _ (amplitude_smul (r : ℂ) hf) j] with k h₃ h₄ h₅
  change F.wave j (F.number.bounded (dampOccupation r) (F.expVec f)) k = F.wave j (F.expVec ((r : ℂ) • f)) k
  rw [h₃, h₄, h₅, exponential_scale]
  simp only [dampOccupation, max_eq_right (Nat.cast_nonneg j), Real.rpow_natCast, Complex.ofReal_pow]
  rfl

theorem gaussianWeylRate_pos {t : ℝ} (ht : t ^ 2 ≤ 1) : 0 < gaussianWeylRate t := by
  unfold gaussianWeylRate
  have hB : 0 < 1 + t ^ 2 / 2 := by positivity
  apply sub_pos.mpr
  rw [div_lt_iff₀ hB]
  nlinarith

theorem gaussianWeylRate_le_one (t : ℝ) : gaussianWeylRate t ≤ 1 := by
  unfold gaussianWeylRate
  exact sub_le_self _ (by positivity)

private theorem ampLabel_in_carrier (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) (z : PhaseLabel m) :
    ampLp (ampLabel D b z) ∈ carrier D := by
  rw [ampLp_ampLabel]
  exact (b.repr.symm _).property

private theorem ampLabel_expVec_in_carrier (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) (z : PhaseLabel m) :
    F.expVec (ampLabel D b z) ∈ fockCarrier F (carrier D) :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨_, ampLabel_valid D b z, ampLabel_in_carrier D b z, rfl⟩)

private theorem carrier_kills_of_coherent (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : H.E →L[ℂ] E)
    (hT : ∀ z, T (F.expVec (ampLabel D b z)) = 0) :
    fockCarrier F (carrier D) ≤ T.ker := by
  apply Submodule.topologicalClosure_minimal _ _ T.isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,hfC,rfl⟩
  let z := realLabel (b.repr ⟨ampLp f,hfC⟩)
  have he : ampLp (ampLabel D b z) = ampLp f := by
    dsimp only [z]
    rw [ampLp_ampLabel, complexLabel_realLabel, b.repr.symm_apply_apply]
  rw [← fock_expVec_congr F (ampLabel_valid D b z) hf he]
  exact hT z

theorem gaussianWeylAverage_entry (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) {t : ℝ} (ht : t ^ 2 ≤ 1)
    (u v : H.E) (hu : u ∈ fockCarrier F (carrier D)) (hv : v ∈ fockCarrier F (carrier D)) :
    (∫ z : PhaseLabel m, (gaussianWeylWeight z : ℂ) *
      ⟪u,F.D (ampLabel D b (t • z)) v⟫_ℂ) =
      ((Real.pi / (1 + t ^ 2 / 2)) ^ m : ℝ) *
        ⟪u,F.number.bounded (dampOccupation (gaussianWeylRate t)) v⟫_ℂ := by
  let c : ℂ := ((Real.pi / (1 + t ^ 2 / 2)) ^ m : ℝ)
  let T := gaussianWeylAverage F D b t - c • F.number.bounded (dampOccupation (gaussianWeylRate t))
  have hA (v w : H.E) : ⟪v,gaussianWeylAverage F D b t w⟫_ℂ =
      ∫ z : PhaseLabel m, (gaussianWeylWeight z : ℂ) * ⟪v,F.D (ampLabel D b (t • z)) w⟫_ℂ := by
    change ((innerSL ℂ v).restrictScalars ℝ) (∫ z : PhaseLabel m, (gaussianWeylWeight z : ℂ) • F.D (ampLabel D b (t • z)) w) = _
    rw [← ((innerSL ℂ v).restrictScalars ℝ).integral_comp_comm
      (gaussianWeyl_column_integrable F D b t w)]
    change (∫ z : PhaseLabel m, ⟪v,(gaussianWeylWeight z : ℂ) • F.D (ampLabel D b (t • z)) w⟫_ℂ) = _
    simp only [inner_smul_right]
  have hCoherent (x y : PhaseLabel m) : ⟪F.expVec (ampLabel D b x),T (F.expVec (ampLabel D b y))⟫_ℂ = 0 := by
    rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right,
      sub_eq_zero, hA, carrier_gaussianWeyl_coherent]
    rw [dampOccupation_coherent F (gaussianWeylRate_pos ht) (gaussianWeylRate_le_one _)
      (ampLabel_valid D b y), fock_expVec_eq F (ampLabel_valid D b x),
      fock_expVec_eq F (amplitude_smul _ (ampLabel_valid D b y)), (fockSectors F).coherent_pair
        (ampLabel_valid D b x) (amplitude_smul _ (ampLabel_valid D b y)),
      pair_smul_right]
  have hFirst (y : PhaseLabel m) :
      ⟪u,T (F.expVec (ampLabel D b y))⟫_ℂ = 0 := by
    have hh := carrier_kills_of_coherent F D b (innerSL ℂ (T (F.expVec (ampLabel D b y)))) fun x => by
      rw [innerSL_apply_apply, ← inner_conj_symm, hCoherent, map_zero]
    have hh' := hh hu
    change ⟪T (F.expVec (ampLabel D b y)),u⟫_ℂ = 0 at hh'
    rw [← inner_conj_symm, hh', map_zero]
  have hh := carrier_kills_of_coherent F D b ((innerSL ℂ u).comp T) hFirst hv
  change ⟪u,T v⟫_ℂ = 0 at hh
  simpa only [T, sub_apply, smul_apply, inner_sub_right,
    inner_smul_right, sub_eq_zero, hA, c] using hh

end QG.Scalar.Geometry.PriorGaussian
