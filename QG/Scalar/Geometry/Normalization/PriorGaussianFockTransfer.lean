import QG.Scalar.Geometry.Normalization.PriorGaussianProduct
import QG.Scalar.Geometry.Normalization.PriorGaussianVacuumTotal
import QG.Scalar.Geometry.Normalization.PriorGaussianCoordinates
import QG.Boson.Ordinary

/-! Transfer the finite Schrödinger oscillator to the actual Fock carrier
by the Gram matrix of the two ordinary vacuum orbits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Canonical.BH.Calibration Oscillator Boson

variable {m : ℕ} {H : Hilbert} {ħ : ℝ}

/-- Finite Weyl displacement in vacuum units, with position and momentum
coordinates in that order. -/
def oscillatorWeyl (z : Coord m × Coord m) : Osc m ≃ₗᵢ[ℂ] Osc m :=
  weylCoord (1 / 2) z.1 z.2

private def labelSkew (z t : Coord m × Coord m) : ℝ :=
  ⟪z.1,t.2⟫_ℝ - ⟪z.2,t.1⟫_ℝ

private theorem oscillatorWeyl_mul (z t : Coord m × Coord m) (v : Osc m) :
    oscillatorWeyl z (oscillatorWeyl t v) =
      Complex.exp (-Complex.I * (labelSkew z t : ℂ)) • oscillatorWeyl (z + t) v := by
  simpa [oscillatorWeyl, labelSkew, QG.phase] using
    weylCoord_mul (show 0 < (1 / 2 : ℝ) by norm_num) z.1 z.2 t.1 t.2 v

private theorem oscillatorWeyl_symm (z : Coord m × Coord m) :
    (oscillatorWeyl z).symm = oscillatorWeyl (-z) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (oscillatorWeyl z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, oscillatorWeyl_mul, add_neg_cancel]
  have hs : labelSkew z (-z) = 0 := by
    simp [labelSkew, real_inner_comm z.1 z.2]
  rw [hs]
  simp [oscillatorWeyl, weylCoord_zero]

private theorem oscillatorVacuum_gram (z t : Coord m × Coord m) :
    ⟪oscillatorWeyl z oscillatorVacuum,oscillatorWeyl t oscillatorVacuum⟫_ℂ =
      Complex.exp (Complex.I * (labelSkew z t : ℂ) -
        (↑(‖(t - z).1‖ ^ 2 + ‖(t - z).2‖ ^ 2) : ℂ) / 2) := by
  rw [← (oscillatorWeyl z).symm.inner_map_map, (oscillatorWeyl z).symm_apply_apply,
    oscillatorWeyl_symm, oscillatorWeyl_mul, inner_smul_right, add_comm (-z) t, ← sub_eq_add_neg]
  change _ * ⟪oscillatorVacuum,weylCoord (1 / 2) (t-z).1 (t-z).2 oscillatorVacuum⟫_ℂ = _
  rw [oscillatorVacuum_characteristic, ← Complex.exp_add]
  congr 1
  simp only [labelSkew, Prod.fst_neg, Prod.snd_neg, inner_neg_left, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_pow]
  ring

private def physicalSectors (F : Fock H ħ) : Sectors H := ⟨F.wave,F.valid,F.inner,F.full⟩

private theorem physicalExpVec_eq (F : Fock H ħ) {f : Amp} (hf : Amplitude f) :
    F.expVec f = (physicalSectors F).expVec f := by
  apply (physicalSectors F).ext
  intro n
  exact (F.exponential f hf n).trans ((physicalSectors F).exponential hf n).symm

private theorem physicalWeyl_eq (F : Fock H ħ) {f : Amp} (hf : Amplitude f) :
    F.D f = (physicalSectors F).displacement f := by
  apply Recognition.unitaryOnTotal (physicalSectors F).total
  rintro ⟨g,hg⟩
  change F.D f ((physicalSectors F).expVec g) = (physicalSectors F).displacement f ((physicalSectors F).expVec g)
  calc
    _ = F.D f (F.expVec g) := congrArg (F.D f) (physicalExpVec_eq F hg).symm
    _ = shiftCoeff f g • F.expVec (f + g) := F.ordinary f g hf hg
    _ = shiftCoeff f g • (physicalSectors F).expVec (f + g) := by rw [physicalExpVec_eq F (amplitude_add hf hg)]
    _ = _ := ((physicalSectors F).ordinary hf hg).symm

private theorem ampAe_of_ampLp {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ampLp f = ampLp g) : f =ᵐ[volume] g := by
  apply (frameRep_ampLp hf).symm.trans
  rw [h]
  exact frameRep_ampLp hg

private theorem physicalExpVec_congr (F : Fock H ħ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ampLp f = ampLp g) : F.expVec f = F.expVec g := by
  rw [physicalExpVec_eq F hf, physicalExpVec_eq F hg]
  exact (physicalSectors F).expVec_congr hf hg (ampAe_of_ampLp hf hg h)

private theorem physicalWeyl_congr (F : Fock H ħ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ampLp f = ampLp g) : F.D f = F.D g := by
  rw [physicalWeyl_eq F hf, physicalWeyl_eq F hg]
  exact (physicalSectors F).displacement_congr hf hg (ampAe_of_ampLp hf hg h)

private theorem physicalWeyl_mul (F : Fock H ħ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (v : H.E) : F.D f (F.D g v) = ordinaryPhase f g • F.D (f + g) v := by
  rw [physicalWeyl_eq F hf, physicalWeyl_eq F hg, physicalWeyl_eq F (amplitude_add hf hg)]
  exact (physicalSectors F).displacement_mul hf hg v

private theorem physicalWeyl_vacuum (F : Fock H ħ) {f : Amp} (hf : Amplitude f) :
    F.D f F.o = Complex.exp (-pairAmp f f / 2) • F.expVec f := by
  rw [Fock.o, physicalWeyl_eq F hf, physicalExpVec_eq F zero_amplitude, physicalExpVec_eq F hf]
  exact (physicalSectors F).displacement_vac hf

private theorem physicalVacuum_gram (F : Fock H ħ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.D f F.o,F.D g F.o⟫_ℂ =
      Complex.exp (Complex.I * (pairAmp f g).im - (↑(normAmp (g - f) ^ 2) : ℂ) / 2) := by
  let S := physicalSectors F
  rw [Fock.o, physicalExpVec_eq F zero_amplitude, physicalWeyl_eq F hf, physicalWeyl_eq F hg]
  change ⟪S.displacement f (S.expVec 0),S.displacement g (S.expVec 0)⟫_ℂ = _
  rw [← (S.displacement f).symm.inner_map_map, (S.displacement f).symm_apply_apply,
    S.displacement_symm hf, S.displacement_mul (amplitude_neg hf) hg, inner_smul_right,
    add_comm (-f) g, ← sub_eq_add_neg, S.displacement_expect (amplitude_sub hg hf), ordinaryPhase,
    ← Complex.exp_add, pair_norm_sq (amplitude_sub hg hf)]
  rw [show -f = (-1 : ℂ) • f from (neg_one_smul ℂ _).symm, pair_smul_left]
  simp only [map_neg, map_one, neg_one_mul, Complex.neg_im]
  push_cast
  congr 1
  ring

private def physicalColumn (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient) (a : Amp)
    (ha : Amplitude a) (hC : ampLp a ∈ C) : fockCarrier F C :=
  ⟨F.D a F.o, by
    rw [physicalWeyl_vacuum F ha]
    apply Submodule.smul_mem
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    exact ⟨a,ha,hC,rfl⟩⟩

private theorem physicalColumns_total (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient)
    (a : Coord m × Coord m → Amp) (ha : ∀ z, Amplitude (a z)) (hC : ∀ z, ampLp (a z) ∈ C)
    (hSurj : ∀ f, Amplitude f → ampLp f ∈ C → ∃ z, ampLp (a z) = ampLp f) :
    Recognition.Total (fun z => physicalColumn F C (a z) (ha z) (hC z)) := by
  let w := fun z => physicalColumn F C (a z) (ha z) (hC z)
  let K := Submodule.span ℂ (Set.range w)
  have hClosed : IsClosed (fockCarrier F C : Set H.E) := Submodule.isClosed_topologicalClosure _
  let := hClosed.isComplete.completeSpace_coe
  have hbot : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    have hker : fockCarrier F C ≤ (innerSL ℂ (v : H.E)).ker := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨f,hf,hfC,rfl⟩
        obtain ⟨z,hz⟩ := hSurj f hf hfC
        have he := (Submodule.mem_orthogonal _ _).mp hv (w z) (Submodule.subset_span ⟨z,rfl⟩)
        change ⟪F.D (a z) F.o,(v : H.E)⟫_ℂ = 0 at he
        rw [physicalWeyl_vacuum F (ha z), inner_smul_left, physicalExpVec_congr F (ha z) hf hz] at he
        have hc := (mul_eq_zero.mp he).resolve_left (by simp [← Complex.exp_conj])
        change ⟪(v : H.E),F.expVec f⟫_ℂ = 0
        rw [← inner_conj_symm, hc, map_zero]
      · exact (innerSL ℂ (v : H.E)).isClosed_ker
    have h := hker v.property
    change ⟪v,v⟫_ℂ = 0 at h
    exact inner_self_eq_zero.mp h
  rw [Recognition.totalSpan, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  exact congrArg (fun U : Submodule ℂ (fockCarrier F C) => (U : Set (fockCarrier F C)))
    (Submodule.topologicalClosure_eq_top_iff.mpr hbot)

/-- An exact real phase-space parameterization of the active one-particle
space identifies the finite oscillator with the actual closed Fock carrier. -/
private theorem fockTransfer_of_labels (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient)
    (a : Coord m × Coord m → Amp) (ha : ∀ z, Amplitude (a z)) (hC : ∀ z, ampLp (a z) ∈ C)
    (hSurj : ∀ f, Amplitude f → ampLp f ∈ C → ∃ z, ampLp (a z) = ampLp f)
    (hSub : ∀ z t, ampLp (a (z - t)) = ampLp (a z) - ampLp (a t))
    (hSkew : ∀ z t, (pairAmp (a z) (a t)).im = labelSkew z t)
    (hNorm : ∀ z, normAmp (a z) ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :
    ∃ J : Osc m ≃ₗᵢ[ℂ] fockCarrier F C, ∀ z v,
      F.D (a z) (J v : H.E) = (J (oscillatorWeyl z v) : H.E) := by
  let w := fun z => physicalColumn F C (a z) (ha z) (hC z)
  let v := fun z => oscillatorWeyl z (oscillatorVacuum : Osc m)
  have hv : Recognition.Total v := oscillatorVacuum_total
  have hw : Recognition.Total w := physicalColumns_total F C a ha hC hSurj
  have hnormSub (z t : Coord m × Coord m) : normAmp (a t - a z) ^ 2 = ‖(t-z).1‖ ^ 2 + ‖(t-z).2‖ ^ 2 := by
    rw [← ampLp_norm (amplitude_sub (ha t) (ha z)), ampLp_sub (ha t) (ha z), ← hSub t z,
      ampLp_norm (ha (t-z)), hNorm]
  have hGram : Matrix.gram ℂ v = Matrix.gram ℂ w := by
    ext z t
    change ⟪oscillatorWeyl z oscillatorVacuum,oscillatorWeyl t oscillatorVacuum⟫_ℂ =
      ⟪F.D (a z) F.o,F.D (a t) F.o⟫_ℂ
    rw [oscillatorVacuum_gram, physicalVacuum_gram F (ha z) (ha t), hSkew, hnormSub]
  have hClosed : IsClosed (fockCarrier F C : Set H.E) := Submodule.isClosed_topologicalClosure _
  let := hClosed.isComplete.completeSpace_coe
  obtain ⟨J,hJ⟩ := Recognition.totalEquiv hv hw hGram
  refine ⟨J,fun z => ?_⟩
  let JH := (fockCarrier F C).subtypeₗᵢ.comp J.toLinearIsometry
  let T := (unitaryOp (F.D (a z))).comp JH.toContinuousLinearMap
  let U := JH.toContinuousLinearMap.comp (oscillatorWeyl z).toLinearIsometry.toContinuousLinearMap
  have hAdd (t : Coord m × Coord m) : ampLp (a (z + t)) = ampLp (a z + a t) := by
    have h := hSub (z + t) t
    rw [add_sub_cancel_right] at h
    rw [ampLp_add (ha z) (ha t)]
    calc
      _ = ampLp (a (z + t)) - ampLp (a t) + ampLp (a t) := by abel
      _ = _ := by rw [← h]
  have hT : T = U := Recognition.onTotal hv fun t => by
    change F.D (a z) (J (v t) : H.E) = (J (oscillatorWeyl z (v t)) : H.E)
    have hDis := physicalWeyl_congr F (amplitude_add (ha z) (ha t)) (ha (z+t)) (hAdd t).symm
    rw [hJ t]
    change F.D (a z) (F.D (a t) F.o) = (J (oscillatorWeyl z (oscillatorWeyl t oscillatorVacuum)) : H.E)
    rw [physicalWeyl_mul F (ha z) (ha t), hDis, oscillatorWeyl_mul, map_smul]
    change ordinaryPhase (a z) (a t) • F.D (a (z + t)) F.o =
      Complex.exp (-Complex.I * (labelSkew z t : ℂ)) • (J (v (z+t)) : H.E)
    rw [hJ (z+t), ordinaryPhase, hSkew]
    rfl
  exact fun y => DFunLike.congr_fun hT y

/-- The identity on active labels extends to every amplitude by the exact
vacuum coefficient of its orthogonal component. -/
theorem fockTransfer_projected_entry (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient)
    [C.HasOrthogonalProjection] (J : Osc m ≃ₗᵢ[ℂ] fockCarrier F C)
    {a f : Amp} (ha : Amplitude a) (hf : Amplitude f) (z : Coord m × Coord m)
    (hProject : ampLp a = C.starProjection (ampLp f))
    (hIntertwine : ∀ v, F.D a (J v : H.E) = (J (oscillatorWeyl z v) : H.E)) (u v : Osc m) :
    ⟪(J u : H.E),F.D f (J v : H.E)⟫_ℂ =
      Complex.exp (-(normAmp (f - a) ^ 2 / 2 : ℝ) : ℂ) * ⟪u,oscillatorWeyl z v⟫_ℂ := by
  have haC : ampLp a ∈ C := hProject.symm ▸ (C.orthogonalProjectionOnto (ampLp f)).property
  have hv : Amplitude (f - a) := amplitude_sub hf ha
  have hvC : ampLp (f-a) ∈ Cᗮ := by
    rw [ampLp_sub hf ha, hProject]
    exact C.sub_starProjection_mem_orthogonal _
  have hsum : a + (f - a) = f := by abel
  have hCompression := carrierWeyl_add_orthogonal F C ha hv haC hvC
  rw [hsum] at hCompression
  calc
    _ = ⟪J u,carrierWeyl F C f (J v)⟫_ℂ := by
      change _ = ⟪J u,(fockCarrier F C).orthogonalProjectionOnto (F.D f (J v : H.E))⟫_ℂ
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    _ = _ := by
      rw [hCompression, smul_apply, inner_smul_right]
      congr 1
      change ⟪J u,(fockCarrier F C).orthogonalProjectionOnto (F.D a (J v : H.E))⟫_ℂ = _
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hIntertwine]
      exact J.inner_map_map _ _

/-- Interpret a finite phase label as two Euclidean Schrödinger coordinates. -/
def oscillatorLabel (z : PhaseLabel m) : Coord m × Coord m :=
  (WithLp.toLp 2 (fun i => z (.inl i)), WithLp.toLp 2 (fun i => z (.inr i)))

private def phaseOfCoords (z : Coord m × Coord m) : PhaseLabel m :=
  Sum.elim (fun i => z.1 i) (fun i => z.2 i)

private theorem phaseOfCoords_oscillatorLabel (z : PhaseLabel m) : phaseOfCoords (oscillatorLabel z) = z :=
  Sum.elim_comp_inl_inr z

private theorem phaseOfCoords_sub (z t : Coord m × Coord m) :
    phaseOfCoords (z - t) = phaseOfCoords z - phaseOfCoords t := by
  funext i
  cases i <;> rfl

private theorem phaseOfCoords_inner_im (z t : Coord m × Coord m) :
    (⟪complexLabel (phaseOfCoords z),complexLabel (phaseOfCoords t)⟫_ℂ).im = labelSkew z t := by
  rw [labelSkew, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Complex.im_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RCLike.inner_apply', Complex.mul_im, Complex.conj_re, Complex.conj_im,
    complexLabel_apply_re, complexLabel_apply_im, phaseOfCoords, Sum.elim_inl, Sum.elim_inr,
    RCLike.conj_to_real]
  ring

private theorem phaseOfCoords_norm_sq (z : Coord m × Coord m) :
    ‖complexLabel (phaseOfCoords z)‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [complexLabel_norm_sq, dotProduct, Fintype.sum_sum_type,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [phaseOfCoords, Sum.elim_inl, Sum.elim_inr, pow_two]

variable {p : Prior} {n : ℕ} {S : Tangent}

/-- The actual finite Fock carrier carries the ordinary finite Schrödinger
Weyl action when read in an orthonormal basis of the one-particle carrier. -/
theorem finiteCarrier_weylTransfer (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D)) :
    ∃ U : Osc m ≃ₗᵢ[ℂ] fockCarrier F (carrier D),
      (∀ z v, F.D (ampLabel D b z) (U v : H.E) = (U (oscillatorWeyl (oscillatorLabel z) v) : H.E)) ∧
      ∀ f, Amplitude f → ∀ hC : ampLp f ∈ carrier D, ∀ v,
        carrierWeyl F (carrier D) f (U v) =
          U (oscillatorWeyl (oscillatorLabel (realLabel (b.repr ⟨ampLp f,hC⟩))) v) := by
  let a := fun z : Coord m × Coord m => ampLabel D b (phaseOfCoords z)
  have ha (z : Coord m × Coord m) : Amplitude (a z) := ampLabel_valid D b _
  have hC (z : Coord m × Coord m) : ampLp (a z) ∈ carrier D := by
    change ampLp (ampLabel D b (phaseOfCoords z)) ∈ carrier D
    rw [ampLp_ampLabel]
    exact (b.repr.symm _).property
  have hRep (f : Amp) (hfC : ampLp f ∈ carrier D) :
      ampLp (a (oscillatorLabel (realLabel (b.repr ⟨ampLp f,hfC⟩)))) = ampLp f := by
    change ampLp (ampLabel D b (phaseOfCoords (oscillatorLabel _))) = _
    rw [phaseOfCoords_oscillatorLabel, ampLp_ampLabel, complexLabel_realLabel, b.repr.symm_apply_apply]
  have hSub (z t : Coord m × Coord m) : ampLp (a (z-t)) = ampLp (a z) - ampLp (a t) := by
    change ampLp (ampLabel D b (phaseOfCoords (z-t))) =
      ampLp (ampLabel D b (phaseOfCoords z)) - ampLp (ampLabel D b (phaseOfCoords t))
    simp only [ampLp_ampLabel, phaseOfCoords_sub, complexLabel_sub, map_sub, Submodule.coe_sub]
  have hSkew (z t : Coord m × Coord m) : (pairAmp (a z) (a t)).im = labelSkew z t := by
    change (pairAmp (ampLabel D b (phaseOfCoords z)) (ampLabel D b (phaseOfCoords t))).im = _
    rw [ampLabel_inner, phaseOfCoords_inner_im]
  have hNorm (z : Coord m × Coord m) : normAmp (a z) ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [← ampLp_norm (ha z)]
    change ‖ampLp (ampLabel D b (phaseOfCoords z))‖ ^ 2 = _
    rw [ampLp_ampLabel]
    change ‖b.repr.symm (complexLabel (phaseOfCoords z))‖ ^ 2 = _
    rw [b.repr.symm.norm_map, phaseOfCoords_norm_sq]
  obtain ⟨U,hU⟩ := fockTransfer_of_labels F (carrier D) a ha hC
    (fun f _ hfC => ⟨_,hRep f hfC⟩) hSub hSkew hNorm
  refine ⟨U, ?_, ?_⟩
  · intro z v
    simpa only [a, phaseOfCoords_oscillatorLabel] using hU (oscillatorLabel z) v
  · intro f hf hfC v
    let z := oscillatorLabel (realLabel (b.repr ⟨ampLp f,hfC⟩))
    change (fockCarrier F (carrier D)).orthogonalProjectionOnto (F.D f (U v : H.E)) = U (oscillatorWeyl z v)
    rw [physicalWeyl_congr F hf (ha z) (hRep f hfC).symm, hU z v]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

end QG.Scalar.Geometry.PriorGaussian
