import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedAdditiveForm
import QG.Boson.GraphCore

/-! The exact Cartesian momentum form of mixed coherent occupations. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors fock_expVec_eq)
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private componentMap componentMap_ae componentMap_sum from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private screenAmp screenAmp_valid screenExp_continuous from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private amplifiedWeight_log from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedLogLaw

variable {H : Hilbert} {hbar : ℝ}

/-- The physical one-particle spectral multiplier in the original screen components. -/
theorem enclosureMomentum_graph_wave {f : ℝ → ℂ} (hf : Measurable f) (a b : dialScreen) :
    Graph (areaEnclosureScreenMomentum.mult f) a b ↔
      ∀ᵐ k ∂volume, screenAmp b k = f ‖k‖ • screenAmp a k := by
  classical
  let P := areaEnclosureScreenMomentum
  let q (_ : Component) (k : Space3) := ‖k‖
  have hq (i : Component) : Measurable (q i) := continuous_norm.measurable
  have hProj (s : Set ℝ) (hs : MeasurableSet s) (v : dialScreen) (i : Component) :
      ∀ᵐ k ∂volume, componentMap i (P.P s v) k =
        if q i k ∈ s then componentMap i v k else 0 := by
    rw [show P.P s = dialScreenMask (continuous_norm.measurable hs) from areaEnclosureScreenMomentum_mask s hs]
    filter_upwards [componentMap_ae (dialScreenMask (continuous_norm.measurable hs) v) i,
      componentMap_ae v i, dialScreenMask_rep (continuous_norm.measurable hs) v] with k hk hv hm
    rw [hk, hv, hm]
    by_cases h : ‖k‖ ∈ s
    · simp only [q, h, ite_true, indicator_of_mem (show k ∈ (fun x : Space3 => ‖x‖) ⁻¹' s from h)]
    · simp only [q, h, ite_false, indicator_of_notMem (show k ∉ (fun x : Space3 => ‖x‖) ⁻¹' s from h), Pi.zero_apply]
  rw [sectorGraph componentMap_sum hq hProj hf a b]
  constructor
  · intro h
    refine (ae_all_iff.2 fun i : Component => ?_).mono fun k hk => funext hk
    filter_upwards [h i, componentMap_ae a i, componentMap_ae b i] with k hk ha hb
    exact hb.symm.trans (hk.trans (congrArg (f ‖k‖ * ·) ha))
  · intro h i
    filter_upwards [h, componentMap_ae a i, componentMap_ae b i] with k hk ha hb
    exact hb.trans ((congrFun hk i).trans (congrArg (f ‖k‖ * ·) ha.symm))

/-- The positive reference weight on Cartesian shells, with the same amplifier. -/
def radialAmplifiedSpectrum (F : Fock H hbar) : Spectrum H :=
  (marginal ((sectors F).jointEnergy (1/4) (Real.log 3/2)) Real.measurable_exp).spectral

theorem radialAmplifiedSpectrum_nonnegative (F : Fock H hbar) : (radialAmplifiedSpectrum F).nonnegative := by
  ext v
  apply (lawZero _ measurableSet_Iio _).mp
  change Measure.map Real.exp (((sectors F).jointEnergy (1/4) (Real.log 3/2)).law v) (Iio 0) = 0
  rw [Measure.map_apply Real.measurable_exp measurableSet_Iio]
  rw [show Real.exp ⁻¹' Iio 0 = ∅ from eq_empty_iff_forall_notMem.mpr fun r hr =>
    (Real.exp_pos r).not_gt hr, measure_empty]

private theorem radialAmplifiedGraph_wave (F : Fock H hbar) {f : ℝ → ℂ}
    (hf : Measurable f) (v w : H.E) :
    Graph ((radialAmplifiedSpectrum F).mult f) v w ↔ ∀ n, ∀ᵐ k ∂volume,
      F.wave n w k = f (∏ j, amplifiedWeight ‖k j‖) • F.wave n v k := by
  rw [radialAmplifiedSpectrum, marginalGraph _ Real.measurable_exp hf]
  rw [show (sectors F).jointEnergy (1/4) (Real.log 3/2) =
    (shellEnergy (1/4) (Real.log 3/2)).spectral (sectors F) from rfl,
    (shellEnergy (1/4) (Real.log 3/2)).spectral_graph (sectors F) (hf.comp Real.measurable_exp)]
  have h (n : ℕ) (k : Shell n) : Real.exp ((shellEnergy (1/4) (Real.log 3/2)).value n k) =
      ∏ j, amplifiedWeight ‖k j‖ := by
    rw [shellEnergy, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    have hexp : (1/4 : ℝ) * ‖k i‖ + Real.log 3/2 = Real.log (amplifiedWeight ‖k i‖) := by
      rw [amplifiedWeight_log, max_eq_right (norm_nonneg _)]
      ring
    rw [hexp, Real.exp_log (zero_lt_one.trans_le (amplifiedWeight_ge_one _))]
  simp only [Function.comp_apply, h, sectors]

/-- The closed coherent graph for the original one-particle momentum
amplification is included in its literal multiplication graph on the Fock waves. -/
theorem radialAmplifiedGraph (F : Fock H hbar) :
    coherentWeightGraph F (areaEnclosureScreenMomentum.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      ((radialAmplifiedSpectrum F).operator.graph : Set (H.E × H.E)) := by
  apply coherentWeightGraph_le_graph F _ _ (multClosed _ freqMeas)
  intro a b hab
  rw [← amplifiedWeight_eq] at hab
  have h := (enclosureMomentum_graph_wave
    (Complex.continuous_ofReal.measurable.comp amplifiedWeight_measurable) a b).mp hab
  apply (radialAmplifiedGraph_wave F freqMeas _ _).mpr
  intro n
  have hcoord : ∀ᵐ k : Shell n ∂volume, ∀ i : Fin n,
      screenAmp b (k i) = (amplifiedWeight ‖k i‖ : ℝ) • screenAmp a (k i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) i).ae
        (h.mono fun k hk => by simpa only [Complex.coe_smul] using hk)
  filter_upwards [F.exponential (screenAmp b) (screenAmp_valid b) n, F.exponential (screenAmp a) (screenAmp_valid a) n, hcoord]
    with k hb ha hkb
  change F.wave n (F.expVec (screenAmp b)) k = _
  rw [hb, show screenExp F a = F.expVec (screenAmp a) from rfl, ha]
  funext sp
  simp only [freq, Pi.smul_apply, smul_eq_mul, exponentialSector, Pi.smul_apply]
  have hfactor (i : Fin n) : screenAmp b (k i) (sp i) =
      (amplifiedWeight ‖k i‖ : ℂ) * screenAmp a (k i) (sp i) := by
    rw [hkb i, Pi.smul_apply, Complex.real_smul]
  simp only [hfactor, Finset.prod_mul_distrib, Complex.ofReal_prod]
  ring

/-- The physical momentum and number budget on the original Cartesian Fock carrier. -/
def enclosureBudgetSpectrum (F : Fock H hbar) (R : ℝ) : Spectrum H :=
  (sectors F).jointEnergy 1 R

private theorem enclosureBudget_shell (R : ℝ) {n : ℕ} (k : Shell n) :
    (shellEnergy 1 R).value n k = (∑ j, ‖k j‖) + (n : ℝ) * R := by
  simp [shellEnergy, Finset.sum_add_distrib]

/-- The radial additive root on the exact amplified reference spectrum
is the ordinary sum of Cartesian radii on the indicated occupation. -/
theorem radialOccupation_root_budget (F : Fock H hbar) (R : ℝ) (n : ℕ) {v p : H.E}
    (hv : F.number.P ({(n : ℝ)} : Set ℝ) v = v)
    (hp : Graph (amplifiedAdditiveRoot (radialAmplifiedSpectrum F) n) v p) :
    Graph ((enclosureBudgetSpectrum F R).mult (fun e => (Real.sqrt (max 0 (e - (n : ℝ)*R)) : ℂ))) v p := by
  have hM : Measurable (fun e => (Real.sqrt (max 0 (e - (n : ℝ)*R)) : ℂ)) := by fun_prop
  have hc := (radialAmplifiedGraph_wave F (amplifiedAdditiveRoot_symbol_measurable n) v p).mp hp
  apply ((shellEnergy 1 R).spectral_graph (sectors F) hM v p).mpr
  intro m
  have hw := F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m v
  rw [hv] at hw
  by_cases hm : m = n
  · subst m
    filter_upwards [hc n] with k hk
    have hfreq : amplifiedAdditiveFrequency n (∏ j, amplifiedWeight ‖k j‖) = ∑ j, ‖k j‖ := by
      rw [amplifiedAdditiveFrequency_product]
      simp only [max_eq_right (norm_nonneg _)]
    simpa only [sectors, hfreq, enclosureBudget_shell, add_sub_cancel_right,
      max_eq_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)] using hk
  · filter_upwards [hw, hc m] with k hwk hck
    have hzero : F.wave m v k = 0 := by simpa [hm] using hwk
    change F.wave m p k = _ • F.wave m v k
    rw [hzero, smul_zero, hck, hzero, smul_zero]

/-- An original commuting bounded label has a root column for the
one-particle momentum, in the same screen coordinates as `screenExp`. -/
theorem enclosure_annular_label (F : Fock H hbar) {z : Label}
    (hz : BoundedLabel 1 z) :
    ∃ a p : dialScreen, (sectors F).expVec (amplitude 1 z) = screenExp F a ∧
      Graph (positiveMomentRoot areaEnclosureScreenMomentum) a p := by
  have hA : Amplitude (amplitude 1 z) := amplitude_valid zero_lt_one z
  let a := dialScreenPoint (amplitude 1 z) hA
  have hRep : screenAmp a =ᵐ[volume] amplitude 1 z := frameRep_ampLp hA
  have hExp : (sectors F).expVec (amplitude 1 z) = screenExp F a := by
    rw [show screenExp F a = F.expVec (screenAmp a) from rfl, fock_expVec_eq F (screenAmp_valid a)]
    exact (sectors F).expVec_congr hA (screenAmp_valid a) hRep.symm
  obtain ⟨B,hB⟩ := hz.2
  let P := areaEnclosureScreenMomentum
  have hCut : P.P (Iic B) a = a := by
    rw [areaEnclosureScreenMomentum_mask (Iic B) measurableSet_Iic]
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [dialScreenMask_rep (continuous_norm.measurable measurableSet_Iic) a, hRep]
      with k hk ha
    rw [hk]
    by_cases hb : ‖k‖ ≤ B
    · rw [indicator_of_mem (show k ∈ (fun x : Space3 => ‖x‖) ⁻¹' Iic B from hb)]
    · rw [indicator_of_notMem (show k ∉ (fun x : Space3 => ‖x‖) ⁻¹' Iic B from hb)]
      change 0 = screenAmp a k
      rw [ha, hB k (lt_of_not_ge hb)]
  have hLaw := projLaw P (measurableSet_Iic (a := B)) a
  rw [hCut] at hLaw
  have hSupp : ∀ᵐ e ∂P.law a, e ∈ Iic B := hLaw.symm ▸ ae_restrict_mem measurableSet_Iic
  have hMeas : Measurable (fun x : ℝ => (Real.sqrt (max 0 x) : ℂ)) := by fun_prop
  obtain ⟨p,hp,_⟩ := graphOfDomination hMeas measurable_const (graphConst P a 1)
    (Real.sqrt_nonneg (max 0 B)) (hSupp.mono fun e he => by
      simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one, mul_one]
      exact Real.sqrt_le_sqrt (max_le_max le_rfl he))
  exact ⟨a,p,hExp,hp⟩

private theorem enclosure_wave_ext (F : Fock H hbar) {u v : H.E}
    (h : ∀ n, F.wave n u =ᵐ[volume] F.wave n v) : u = v := by
  apply ext_inner_left ℂ
  intro w
  exact (F.inner w u).unique
    ((F.inner w v).congr_fun fun n => sectorInner_congr EventuallyEq.rfl (h n))

private theorem enclosureBudget_occupation_graph (F : Fock H hbar) (R : ℝ) (n : ℕ)
    {v y : H.E} (hy : Graph ((enclosureBudgetSpectrum F R).power (1/2)) v y) :
    Graph ((enclosureBudgetSpectrum F R).power (1/2))
      (F.number.P ({(n : ℝ)} : Set ℝ) v) (F.number.P ({(n : ℝ)} : Set ℝ) y) := by
  let q := F.number.P ({(n : ℝ)} : Set ℝ)
  have h := (shellEnergy 1 R).spectral_graph (sectors F) (powerMeas (1/2)) v y
  apply ((shellEnergy 1 R).spectral_graph (sectors F) (powerMeas (1/2)) (q v) (q y)).mpr
  intro m
  filter_upwards [h.mp hy m, F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m v,
    F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m y] with k hk hv hy'
  change F.wave m (q y) k = _ • F.wave m (q v) k
  rw [hy', hv]
  split_ifs
  · exact hk
  · exact (smul_zero _).symm

private theorem enclosureBudget_occupation_support (F : Fock H hbar) (R : ℝ)
    (n : ℕ) {v : H.E} (hv : F.number.P ({(n : ℝ)} : Set ℝ) v = v) :
    ∀ᵐ e ∂(enclosureBudgetSpectrum F R).law v, (n : ℝ) * R ≤ e := by
  let S := enclosureBudgetSpectrum F R
  have hFix : S.P (Ici ((n : ℝ) * R)) v = v := by
    apply enclosure_wave_ext F
    intro m
    have h := (shellEnergy 1 R).spectral_event (sectors F) (Ici ((n : ℝ) * R)) measurableSet_Ici m v
    change ∀ᵐ k ∂volume, F.wave m (S.P (Ici ((n : ℝ) * R)) v) k =
      if (n : ℝ) * R ≤ (shellEnergy 1 R).value m k then F.wave m v k else 0 at h
    have hc := F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m v
    rw [hv] at hc
    filter_upwards [h, hc] with k hk hck
    by_cases hm : m = n
    · subst m
      have he : (n : ℝ) * R ≤ (shellEnergy 1 R).value n k := by
        rw [enclosureBudget_shell]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      rw [hk, ite_eq_left he]
    · have hz : F.wave m v k = 0 := by simpa [hm] using hck
      rw [hk, hz]
      simp
  have hLaw := projLaw S (measurableSet_Ici (a := (n : ℝ) * R)) v
  rw [hFix] at hLaw
  exact hLaw.symm ▸ ae_restrict_mem measurableSet_Ici

/-- The physical budget on one occupation is the sum of its vacuum and
number costs and its exact radial root norm. -/
theorem enclosureBudget_occupation_norm (F : Fock H hbar) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) {v y p : H.E}
    (hy : Graph ((enclosureBudgetSpectrum F R).power (1/2)) v y)
    (hp : Graph (amplifiedAdditiveRoot (radialAmplifiedSpectrum F) n)
      (F.number.P ({(n : ℝ)} : Set ℝ) v) p) :
    ‖F.number.P ({(n : ℝ)} : Set ℝ) y‖ ^ 2 =
      (1 + (n : ℝ) * R) * ‖F.number.P ({(n : ℝ)} : Set ℝ) v‖ ^ 2 + ‖p‖ ^ 2 := by
  let S := enclosureBudgetSpectrum F R
  let q := F.number.P ({(n : ℝ)} : Set ℝ)
  let u := q v
  let μ := S.law u
  let := S.finite u
  have hFixed : q u = u := by
    change (q * q) v = q v
    dsimp only [q]
    rw [← F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
  have he := enclosureBudget_occupation_support F R n hFixed
  let g : ℝ → ℂ := fun e => (Real.sqrt (max 0 (e - (n : ℝ) * R)) : ℂ)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hp' : Graph (S.mult g) u p := radialOccupation_root_budget F R n hFixed hp
  have hpi : Integrable (fun e => ‖g e‖ ^ 2) μ := (S.domain g hg u).mp hp'.choose
  have hc : Integrable (fun _ : ℝ => 1 + (n : ℝ) * R) μ := integrable_const _
  have hy' := enclosureBudget_occupation_graph F R n hy
  rw [graphNorm S (powerMeas (1/2)) hy', graphNorm S hg hp']
  calc
    _ = ∫ e, (1 + (n : ℝ) * R) + ‖g e‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with e he'
      have hpos : 0 ≤ 1 + e := by
        linarith [mul_nonneg (Nat.cast_nonneg n) hR]
      simp only [powerSymbol, ← Real.sqrt_eq_rpow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos, g,
        max_eq_right (sub_nonneg.mpr he'), Real.sq_sqrt (sub_nonneg.mpr he')]
      ring
    _ = _ := by
      rw [integral_add hc hpi, integral_const, show μ.real Set.univ = ‖u‖ ^ 2 from lawMass S u,
        smul_eq_mul, mul_comm (‖u‖ ^ 2)]

end QG.Scalar.Laboratory.Enlargement
