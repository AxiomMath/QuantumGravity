import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestRestriction

/-! Glue the two rest velocity cuts in the original hyperboloid measure. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ENNReal ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame QG.Scalar.Binding

open private restVelocityRegion measurableSet_restVelocityRegion
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityRegularCopies
open private velocityCut_rotation velocityCut_neg
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityRegularCopies
open private eLpNorm_two_pow from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {H : Type*} [NormedAddCommGroup H]

private abbrev VelocityCuts (H : Type*) [NormedAddCommGroup H] :=
  PiLp 2 (fun b : Bool => RestVelocityCut b H)

private theorem velocityRegion_false : restVelocityRegion false = (restVelocityRegion true)ᶜ := by
  ext u
  simp [restVelocityRegion]

private def glueVelocityWave (f : VelocityCuts H) : Space3 → H :=
  (restVelocityRegion true).piecewise (f.ofLp true) (f.ofLp false)

private theorem glueVelocity_memLp (f : VelocityCuts H) : MemLp (glueVelocityWave f) 2 velocityMeasure := by
  refine (Lp.memLp (f.ofLp true)).piecewise (measurableSet_restVelocityRegion true).nullMeasurableSet ?_
  simpa only [restVelocityCutMeasure, velocityRegion_false] using Lp.memLp (f.ofLp false)

private def glueVelocityClass (f : VelocityCuts H) : Lp H 2 velocityMeasure :=
  (glueVelocity_memLp f).toLp _

private theorem ae_glueVelocityClass (f : VelocityCuts H) :
    ⇑(glueVelocityClass f) =ᵐ[velocityMeasure] glueVelocityWave f :=
  (glueVelocity_memLp f).coeFn_toLp

private theorem ae_glueVelocityClass_restrict (b : Bool) (f : VelocityCuts H) :
    ⇑(glueVelocityClass f) =ᵐ[restVelocityCutMeasure b] f.ofLp b := by
  filter_upwards [ae_restrict_of_ae (s := restVelocityRegion b) (ae_glueVelocityClass f),
    ae_restrict_mem (measurableSet_restVelocityRegion b)] with u hu hb
  rw [hu]
  cases b
  · change u ∈ restVelocityRegion false at hb
    rw [velocityRegion_false] at hb
    exact piecewise_eq_of_notMem _ _ _ hb
  · exact piecewise_eq_of_mem _ _ _ hb

private theorem ae_velocityCuts {P : Space3 → Prop}
    (h : ∀ b, ∀ᵐ u ∂restVelocityCutMeasure b, P u) : ∀ᵐ u ∂velocityMeasure, P u := by
  have hT := (ae_restrict_iff' (measurableSet_restVelocityRegion true)).mp (h true)
  have hF := (ae_restrict_iff' (measurableSet_restVelocityRegion false)).mp (h false)
  filter_upwards [hT, hF] with u ht hf
  by_cases hu : u ∈ restVelocityRegion true
  · exact ht hu
  · apply hf
    change u ∈ restVelocityRegion false
    rwa [velocityRegion_false]

private theorem glueVelocity_norm (f : VelocityCuts H) : ‖glueVelocityClass f‖ = ‖f‖ := by
  let g := glueVelocityClass f
  let e (b : Bool) := eLpNorm (f.ofLp b) 2 (restVelocityCutMeasure b)
  have h (b : Bool) : (e b) ^ 2 = ∫⁻ u, ‖g u‖ₑ ^ 2 ∂restVelocityCutMeasure b := by
    change eLpNorm (f.ofLp b) 2 (restVelocityCutMeasure b) ^ 2 = _
    rw [eLpNorm_two_pow (Lp.aestronglyMeasurable (f.ofLp b))]
    exact lintegral_congr_ae ((ae_glueVelocityClass_restrict b f).symm.mono
      fun _ he => congrArg (fun w : H => ‖w‖ₑ ^ 2) he)
  have hm : restVelocityCutMeasure true + restVelocityCutMeasure false = velocityMeasure := by
    simp only [restVelocityCutMeasure, velocityRegion_false, Measure.restrict_add_restrict_compl
      (measurableSet_restVelocityRegion true)]
  have hsum : eLpNorm g 2 velocityMeasure ^ 2 = e true ^ 2 + e false ^ 2 := by
    rw [eLpNorm_two_pow (Lp.aestronglyMeasurable g), h true, h false, ← lintegral_add_measure, hm]
  refine (sq_eq_sq₀ (norm_nonneg (glueVelocityClass f)) (norm_nonneg f)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
  simp only [Lp.norm_def, ← ENNReal.toReal_pow]
  change (eLpNorm g 2 velocityMeasure ^ 2).toReal = (e true ^ 2).toReal + (e false ^ 2).toReal
  rw [hsum, ENNReal.toReal_add
    (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top (f.ofLp true))) (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top (f.ofLp false)))]

variable [NormedSpace ℂ H]

private def glueVelocityMap : VelocityCuts H →ₗᵢ[ℂ] Lp H 2 velocityMeasure where
  toFun := glueVelocityClass
  map_add' f g := by
    apply Lp.ext
    apply ae_velocityCuts
    intro b
    filter_upwards [ae_glueVelocityClass_restrict b (f+g), ae_glueVelocityClass_restrict b f,
      ae_glueVelocityClass_restrict b g, ae_restrict_of_ae (s := restVelocityRegion b)
        (Lp.coeFn_add (glueVelocityClass f) (glueVelocityClass g)), Lp.coeFn_add (f.ofLp b) (g.ofLp b)]
      with u hfg hf hg ht hc
    change glueVelocityClass (f+g) u = _
    rw [hfg, ht, Pi.add_apply, hf, hg]
    exact hc
  map_smul' a f := by
    apply Lp.ext
    apply ae_velocityCuts
    intro b
    filter_upwards [ae_glueVelocityClass_restrict b (a • f), ae_glueVelocityClass_restrict b f,
      ae_restrict_of_ae (s := restVelocityRegion b) (Lp.coeFn_smul a (glueVelocityClass f)),
      Lp.coeFn_smul a (f.ofLp b)] with u haf hf ht hc
    change glueVelocityClass (a • f) u = (a • glueVelocityClass f) u
    rw [haf, ht, Pi.smul_apply, hf]
    exact hc
  norm_map' f := glueVelocity_norm f

/-- The velocity cuts sum orthogonally to the literal uncut hyperboloid L² space. -/
def restVelocityCutsEquiv : VelocityCuts H ≃ₗᵢ[ℂ] Lp H 2 velocityMeasure := by
  refine LinearIsometryEquiv.ofSurjective (F := VelocityCuts H) (E₂ := Lp H 2 velocityMeasure)
    glueVelocityMap ?_
  intro f
  have hf (b : Bool) : MemLp (⇑f) 2 (restVelocityCutMeasure b) :=
    (Lp.memLp f).mono_measure Measure.restrict_le_self
  let g : VelocityCuts H := WithLp.toLp 2 (fun b => (hf b).toLp f)
  refine ⟨g, ?_⟩
  apply Lp.ext
  apply ae_velocityCuts
  intro b
  exact (ae_glueVelocityClass_restrict b g).trans ((hf b).coeFn_toLp)

theorem ae_restVelocityCutsEquiv_restrict (b : Bool) (f : VelocityCuts H) :
    ⇑(restVelocityCutsEquiv f) =ᵐ[restVelocityCutMeasure b] f.ofLp b :=
  ae_glueVelocityClass_restrict b f

/-- The active rest comparison onto the original uncut velocity measure with
coefficients in the full physical scalar parity. -/
def physicalTripleVelocityUnitary (odd : Bool) :
    physicalTripleParity odd ≃ₗᵢ[ℂ] Lp (fullRestParity odd) 2 velocityMeasure :=
  (physicalTripleActiveUnitary odd).trans restVelocityCutsEquiv

theorem ae_physicalTripleVelocityUnitary_rotation (odd : Bool) (g : VacancySO3) (f f' : physicalTripleParity odd)
    (hf' : f'.val = restOccupationRotation 1 g f.val) :
    ∀ᵐ u ∂velocityMeasure, physicalTripleVelocityUnitary odd f' u =
      fullRestParityRotation odd g (physicalTripleVelocityUnitary odd f ((tripleMatrixRotation g⁻¹).val u)) := by
  let E := physicalTripleParityEquiv odd
  let F := fullRestActiveUnitary odd (E.symm f)
  let F' := fullRestActiveUnitary odd (E.symm f')
  have h : E.symm f' = tripleRestRotation odd g (E.symm f) := by
    apply E.injective
    apply Subtype.ext
    calc
      (E (E.symm f')).val = f'.val := congrArg Subtype.val (E.apply_symm_apply f')
      _ = restOccupationRotation 1 g f.val := hf'
      _ = restOccupationRotation 1 g (E (E.symm f)).val :=
        congrArg (fun w : physicalTripleParity odd => restOccupationRotation 1 g w.val)
          (E.apply_symm_apply f).symm
      _ = (E (tripleRestRotation odd g (E.symm f))).val :=
        (physicalTripleParityEquiv_rotation odd g (E.symm f)).symm
  have hcut (b : Bool) : F'.ofLp b =
      restVelocityRotation b g (fullRestParityRotation odd g) (F.ofLp b) := by
    have hh := (congrArg (fullRestActiveUnitary odd) h).trans
      (fullRestActiveUnitary_rotation odd g (E.symm f))
    exact congrArg (fun w : FullRestVelocityCuts odd => w.ofLp b) hh
  apply ae_velocityCuts
  intro b
  have hpres := velocityCut_rotation b (tripleMatrixRotation g⁻¹).val
  filter_upwards [ae_restVelocityCutsEquiv_restrict b F',
    hpres.quasiMeasurePreserving.ae (ae_restVelocityCutsEquiv_restrict b F),
    ae_restVelocityRotation b g (fullRestParityRotation odd g) (F.ofLp b)] with u hu hv hr
  change restVelocityCutsEquiv F' u = fullRestParityRotation odd g (restVelocityCutsEquiv F _)
  exact hu.trans ((congrArg (fun w : RestVelocityCut b (fullRestParity odd) => w u) (hcut b)).trans
    (hr.trans (congrArg (fullRestParityRotation odd g) hv.symm)))

theorem ae_physicalTripleVelocityUnitary_mate (odd : Bool) (f f' : physicalTripleParity odd)
    (hf' : f'.val = restOccupationMate 1 f.val) :
    ∀ᵐ u ∂velocityMeasure, physicalTripleVelocityUnitary odd f' u =
      fullRestParityMate odd (physicalTripleVelocityUnitary odd f (-u)) := by
  let E := physicalTripleParityEquiv odd
  let F := fullRestActiveUnitary odd (E.symm f)
  let F' := fullRestActiveUnitary odd (E.symm f')
  have h : E.symm f' = tripleRestMate odd (E.symm f) := by
    apply E.injective
    apply Subtype.ext
    calc
      (E (E.symm f')).val = f'.val := congrArg Subtype.val (E.apply_symm_apply f')
      _ = restOccupationMate 1 f.val := hf'
      _ = restOccupationMate 1 (E (E.symm f)).val :=
        congrArg (fun w : physicalTripleParity odd => restOccupationMate 1 w.val)
          (E.apply_symm_apply f).symm
      _ = (E (tripleRestMate odd (E.symm f))).val :=
        (physicalTripleParityEquiv_mate odd (E.symm f)).symm
  have hcut (b : Bool) : F'.ofLp b =
      restVelocityMate b (fullRestParityMate odd) (fullRestParityMate_involutive odd) (F.ofLp b) := by
    have hh := (congrArg (fullRestActiveUnitary odd) h).trans
      (fullRestActiveUnitary_mate odd (E.symm f))
    exact congrArg (fun w : FullRestVelocityCuts odd => w.ofLp b) hh
  apply ae_velocityCuts
  intro b
  filter_upwards [ae_restVelocityCutsEquiv_restrict b F',
    (velocityCut_neg b).quasiMeasurePreserving.ae (ae_restVelocityCutsEquiv_restrict b F),
    ae_restVelocityMate b (fullRestParityMate odd) (fullRestParityMate_involutive odd) (F.ofLp b)]
    with u hu hv hr
  change restVelocityCutsEquiv F' u = fullRestParityMate odd (restVelocityCutsEquiv F (-u))
  exact hu.trans ((congrArg (fun w : RestVelocityCut b (fullRestParity odd) => w u) (hcut b)).trans
    (hr.trans (congrArg (fullRestParityMate odd) hv.symm)))

end QG.Scalar.Scattering.AnnularFrame
