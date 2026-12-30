import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyFilter

/-! Positive momentum dilation on the original Fock carrier of the filling columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingDilation

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open PressureFillingEnergyFilter (bodyEnergy energyDeviation)
open PressureFillingNeutralSpectral (momentumFrequency)
open PressureFillingNeutralFilter (bodyMomentum)
open private energyDeviation_measurable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyFilter
open private bodyMomentum_measurable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter
open private frequency_measurable actualSectors from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private coordinate coordinate_ae from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

variable {c : Constants} (x : Realized c)

/-- The original unitary increasing all physical momenta by the factor `s`. -/
def momentumDilation (s : ℝ) : Unitary x.H x.H := (x.F.scaling s).symm

private theorem smul_four_measurable (s : ℝ) : Measurable (fun p : Four => s • p) := by
  fun_prop

private theorem scaling_boost {s : ℝ} (hs : 0 < s) (L : Lorentz) (v : x.H.E) :
    x.F.scaling s (x.F.boost L v) = x.F.boost L (x.F.scaling s v) := by
  let U := (x.F.scaling s).toLinearIsometry.toContinuousLinearMap
  let V := (x.F.boost L).toLinearIsometry.toContinuousLinearMap
  have h : U.comp V = V.comp U := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f, hf, rfl⟩
    change x.F.scaling s (x.F.boost L (x.F.expVec f)) =
      x.F.boost L (x.F.scaling s (x.F.expVec f))
    rw [x.F.helicity L f hf, x.F.scalingLaw s hs f hf,
      x.F.helicity L _ (dilate_valid hs hf), x.F.scalingLaw s hs _ (transform_valid L hf),
      transform_dilate L hs]
  exact DFunLike.congr_fun h v

theorem dilation_singlet {s : ℝ} (hs : 0 < s) {v : x.H.E} (hv : RotationSinglet x v) :
    RotationSinglet x (momentumDilation x s v) := by
  intro L hL
  apply (x.F.scaling s).injective
  rw [scaling_boost x hs, momentumDilation, LinearIsometryEquiv.apply_symm_apply, hv L hL]

private abbrev ShellL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

private theorem pullback_mem {n : ℕ} {a : ℝ} (ha : 0 < a) (u : ShellL2 n) :
    MemLp (fun k : Shell n => u (a • k)) 2 volume := by
  apply MemLp.comp_of_map _ (measurable_const_smul a).aemeasurable
  rw [Measure.map_addHaar_smul volume ha.ne']
  exact (Lp.memLp u).smul_measure ENNReal.ofReal_ne_top

private def pullback {n : ℕ} {a : ℝ} (ha : 0 < a) : ShellL2 n →ₗ[ℂ] ShellL2 n where
  toFun u := sqRep volume (fun k : Shell n => u (a • k))
  map_add' u v := by
    rw [← sqAdd (pullback_mem ha u) (pullback_mem ha v)]
    apply Lp.ext
    filter_upwards [sqCoe (pullback_mem ha (u + v)), sqCoe ((pullback_mem ha u).add (pullback_mem ha v)),
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) ha.ne').ae (Lp.coeFn_add u v)]
      with k ha hsum h
    exact ha.trans (h.trans hsum.symm)
  map_smul' z u := by
    change sqRep volume (fun k : Shell n => (z • u) (a • k)) =
      z • sqRep volume (fun k : Shell n => u (a • k))
    rw [← sqSmul z (pullback_mem ha u)]
    apply Lp.ext
    filter_upwards [sqCoe (pullback_mem ha (z • u)), sqCoe ((pullback_mem ha u).const_smul z),
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) ha.ne').ae (Lp.coeFn_smul z u)]
      with k ha hsmul h
    exact ha.trans (h.trans hsmul.symm)

private theorem pullback_bound {n : ℕ} {a : ℝ} (ha : 0 < a) (u : ShellL2 n) :
    ‖pullback ha u‖ ≤ Real.sqrt (a ^ Module.finrank ℝ (Shell n))⁻¹ * ‖u‖ := by
  have he : sqRep volume u = u := Lp.ext (sqCoe (Lp.memLp u))
  have h : ‖pullback ha u‖ ^ 2 = (a ^ Module.finrank ℝ (Shell n))⁻¹ * ‖u‖ ^ 2 := by
    change ‖sqRep volume (fun k : Shell n => u (a • k))‖ ^ 2 = _
    rw [sqNorm (pullback_mem ha u), Measure.integral_comp_smul_of_nonneg volume
      (fun k : Shell n => ‖u k‖ ^ 2) a (hR := ha.le), smul_eq_mul, ← sqNorm (Lp.memLp u), he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [h, mul_pow, Real.sq_sqrt (by positivity)]

private def shellPullback {n : ℕ} {a : ℝ} (ha : 0 < a) : ShellL2 n →L[ℂ] ShellL2 n :=
  (pullback ha).mkContinuous _ (pullback_bound ha)

private def halfDensity (a : ℝ) (n : ℕ) : ℂ :=
  ((a ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ n

private theorem exponential_dilation (a : ℝ) (f : Amp) (n : ℕ) (k : Shell n) (σ : Spins n) :
    exponentialSector (dilate a f) n k σ = halfDensity a n • exponentialSector f n (a • k) σ := by
  simp only [exponentialSector, dilate, Pi.smul_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, halfDensity, smul_eq_mul, mul_div_assoc]

private def dilatedCoordinate {a : ℝ} (ha : 0 < a) (n : ℕ) (σ : Spins n) :
    x.H.E →L[ℂ] ShellL2 n :=
  halfDensity a n • (shellPullback ha).comp (coordinate x.F ⟨n, σ⟩)

private theorem dilatedCoordinate_ae {a : ℝ} (ha : 0 < a) (n : ℕ) (σ : Spins n) (v : x.H.E) :
    dilatedCoordinate x ha n σ v =ᵐ[volume] fun k => halfDensity a n • x.F.wave n v (a • k) σ := by
  let u := coordinate x.F ⟨n, σ⟩ v
  change (halfDensity a n • pullback ha u : ShellL2 n) =ᵐ[volume] _
  have h := (sqCoe (pullback_mem ha u)).trans
    ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) ha.ne').ae
      (coordinate_ae x.F ⟨n, σ⟩ v))
  exact (Lp.coeFn_smul _ _).trans (h.const_smul _)

private theorem scaling_coordinate {a : ℝ} (ha : 0 < a) (n : ℕ) (σ : Spins n) :
    (coordinate x.F ⟨n, σ⟩).comp (x.F.scaling a).toLinearIsometry.toContinuousLinearMap =
      dilatedCoordinate x ha n σ := by
  apply ContinuousLinearMap.ext_on x.F.total
  rintro _ ⟨f, hf, rfl⟩
  change coordinate x.F ⟨n, σ⟩ (x.F.scaling a (x.F.expVec f)) =
    dilatedCoordinate x ha n σ (x.F.expVec f)
  rw [x.F.scalingLaw a ha f hf]
  apply Lp.ext
  filter_upwards [coordinate_ae x.F ⟨n, σ⟩ (x.F.expVec (dilate a f)),
    x.F.exponential (dilate a f) (dilate_valid ha hf) n,
    dilatedCoordinate_ae x ha n σ (x.F.expVec f),
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) ha.ne').ae
      (x.F.exponential f hf n)] with k h₁ h₂ h₃ h₄
  change x.F.wave n (x.F.expVec f) (a • k) = exponentialSector f n (a • k) at h₄
  rw [h₁, h₂, h₃, h₄]
  exact exponential_dilation a f n k σ

private theorem momentumDilation_eq_scaling_inv {s : ℝ} (hs : 0 < s) (v : x.H.E) :
    momentumDilation x s v = x.F.scaling s⁻¹ v := by
  apply (x.F.scaling s).injective
  have h : (x.F.scaling s⁻¹).trans (x.F.scaling s) =
      LinearIsometryEquiv.refl ℂ x.H.E := by
    have hTotal : Total (fun f : ValidAmp => x.F.expVec f) := by
      rw [totalSpan, coherent_range]
      exact x.F.total
    apply unitaryOnTotal hTotal
    rintro ⟨f, hf⟩
    change x.F.scaling s (x.F.scaling s⁻¹ (x.F.expVec f)) = x.F.expVec f
    rw [x.F.scalingLaw s⁻¹ (inv_pos.mpr hs) f hf,
      x.F.scalingLaw s hs _ (dilate_valid (inv_pos.mpr hs) hf), dilate_inverse hs]
  exact ((x.F.scaling s).apply_symm_apply v).trans (DFunLike.congr_fun h v).symm

/-- On every occupation sector the original dilation pulls back all
momenta by `s⁻¹` and applies one Jacobian half-density on each leg. -/
theorem dilation_wave {s : ℝ} (hs : 0 < s) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ : Spins n,
      x.F.wave n (momentumDilation x s v) k σ =
        ((s⁻¹ ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ n • x.F.wave n v (s⁻¹ • k) σ := by
  rw [momentumDilation_eq_scaling_inv x hs v]
  apply ae_all_iff.mpr
  intro σ
  have h := DFunLike.congr_fun (scaling_coordinate x (inv_pos.mpr hs) n σ) v
  exact (coordinate_ae x.F ⟨n, σ⟩ (x.F.scaling s⁻¹ v)).symm.trans
    (h ▸ dilatedCoordinate_ae x (inv_pos.mpr hs) n σ v)

private theorem dilation_transported {s : ℝ} (hs : 0 < s) :
    Transported (marginal x.F.charge (smul_four_measurable s)).spectral x.F.charge
      (momentumDilation x s) := by
  intro B hB v
  change momentumDilation x s (x.F.charge.P ((fun p : Four => s • p) ⁻¹' B) v) =
    x.F.charge.P B (momentumDilation x s v)
  apply (actualSectors x).ext
  intro n
  let a := s⁻¹
  let D := (fun p : Four => s • p) ⁻¹' B
  have hD : MeasurableSet D := hB.preimage (smul_four_measurable s)
  have hscale (k : Shell n) : s • freeTotal c.hbar (a • k) = freeTotal c.hbar k := by
    have hHom : freeTotal c.hbar (a • k) = a • freeTotal c.hbar k := by
      simp only [freeTotal, Finset.smul_sum, Pi.smul_apply, norm_smul,
        Prod.smul_mk, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      · rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
        ring
      · rw [smul_comm]
    rw [hHom, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  filter_upwards [dilation_wave x hs n (x.F.charge.P D v), dilation_wave x hs n v,
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) (inv_ne_zero hs.ne')).ae
      (x.F.particles D hD n v), x.F.particles B hB n (momentumDilation x s v)]
    with k hLeft hRight hPull hCut
  ext j
  change x.F.wave n (momentumDilation x s (x.F.charge.P D v)) k j =
    x.F.wave n (x.F.charge.P B (momentumDilation x s v)) k j
  rw [hLeft j, hPull, hCut]
  have hEvent : freeTotal c.hbar (s⁻¹ • k) ∈ D ↔ freeTotal c.hbar k ∈ B := by
    change s • freeTotal c.hbar (a • k) ∈ B ↔ _
    rw [hscale]
  rw [hEvent]
  split
  · exact (hRight j).symm
  · rw [Pi.zero_apply, smul_zero]

theorem dilation_chargeLaw {s : ℝ} (hs : 0 < s) (v : x.H.E) :
    x.F.charge.law (momentumDilation x s v) = (x.F.charge.law v).map (fun p => s • p) :=
  transportLaw (dilation_transported x hs) v

theorem dilation_charge_graph {s : ℝ} (hs : 0 < s) {f : Four → ℂ} (hf : Measurable f)
    (v w : x.H.E) :
    Graph (x.F.charge.mult (f ∘ fun p : Four => s • p)) v w ↔
      Graph (x.F.charge.mult f) (momentumDilation x s v) (momentumDilation x s w) :=
  (marginalGraph x.F.charge (smul_four_measurable s) hf v w).symm.trans
    (transportGraph (dilation_transported x hs) hf v w)

/-- The centred, scaled energy graph transforms at the same scale as
the physical dilation, with the centre carried to `s * e`. -/
theorem dilation_energy_graph {s : ℝ} (hs : 0 < s) {A e : ℝ} {v w : x.H.E}
    (hw : Graph (x.F.charge.mult (energyDeviation c A e)) v w) :
    Graph (x.F.charge.mult (energyDeviation c A (s * e)))
      (momentumDilation x s v) ((s : ℂ) • momentumDilation x s w) := by
  have hsym : (energyDeviation c A (s * e) ∘ fun p : Four => s • p) =
      (s : ℂ) • energyDeviation c A e := by
    funext p
    simp only [Function.comp_apply, energyDeviation, bodyEnergy, Prod.smul_fst,
      smul_eq_mul, Pi.smul_apply]
    push_cast
    ring
  rw [← map_smul]
  apply (dilation_charge_graph x hs (energyDeviation_measurable c A (s * e)) v _).mp
  rw [hsym]
  exact graphSmul (energyDeviation_measurable c A e) hw (s : ℂ)

/-- Every actual momentum component has the dilated graph output.
The radial filter and its choice of momentum scale are kept fixed. -/
theorem dilation_momentum_graph {s : ℝ} (hs : 0 < s) {A : ℝ} {j : Axis} {v w : x.H.E}
    (hw : Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) v w) :
    Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c)))
      (momentumDilation x s v) ((s : ℂ) • momentumDilation x s w) := by
  let f := bodyMomentum A j ∘ momentumFrequency (c := c)
  have hf : Measurable f := (bodyMomentum_measurable A j).comp frequency_measurable
  have hsym : (f ∘ fun p : Four => s • p) = (s : ℂ) • f := by
    funext p
    simp only [f, Function.comp_apply, bodyMomentum, momentumFrequency, Prod.smul_snd,
      Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [← map_smul]
  apply (dilation_charge_graph x hs hf v _).mp
  rw [hsym]
  exact graphSmul hf hw (s : ℂ)

theorem dilation_read_norm {s : ℝ} (hs : 0 < s) (w : x.H.E) :
    ‖(s : ℂ) • momentumDilation x s w‖ = s * ‖w‖ := by
  rw [norm_smul, (momentumDilation x s).norm_map, Complex.norm_real, Real.norm_of_nonneg hs.le]

/-- Scaling an allowed shell configuration scales its exact support
test on the same occupation and spin indices. -/
theorem dilation_supported {s : ℝ} (hs : 0 < s) {v : x.H.E}
    {P : ∀ n, Shell n → Spins n → Prop} (hv : Supported x v P) :
    Supported x (momentumDilation x s v) (fun n k σ => P n (s⁻¹ • k) σ) := by
  intro n
  filter_upwards [dilation_wave x hs n v,
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) (inv_ne_zero hs.ne')).ae (hv n)]
    with k hw hP σ hne
  exact hP σ (fun hz => hne (by rw [hw σ, hz, smul_zero]))

private theorem bodyFrequency_smul {s : ℝ} (hs : 0 ≤ s) (k : Space3) :
    BH.frequency c (s • k) = s * BH.frequency c k := by
  simp only [BH.frequency, norm_smul, Real.norm_of_nonneg hs]
  ring

/-- An arbitrary allowed profile of body frequencies dilates by the
same factor in every band, including repeated occupation counts. -/
theorem dilation_frequency_supported {s : ℝ} (hs : 0 < s) {v : x.H.E}
    {U : ∀ n, Set (Fin n → ℝ)}
    (hv : Supported x v (fun n k _ => (fun j => BH.frequency c (k j)) ∈ U n)) :
    Supported x (momentumDilation x s v)
      (fun n k _ => (fun j => BH.frequency c (k j)) ∈ (fun p : Fin n → ℝ => s • p) '' U n) := by
  intro n
  filter_upwards [dilation_supported x hs hv n] with k hk σ hσ
  refine ⟨(fun j => BH.frequency c ((s⁻¹ • k) j)), hk σ hσ, ?_⟩
  funext j
  change s * BH.frequency c (s⁻¹ • k j) = BH.frequency c (k j)
  rw [bodyFrequency_smul (inv_nonneg.mpr hs.le), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

end QG.Scalar.Binding.PressureFillingDilation
