import QG.Scalar.Geometry.Normalization.PriorGaussianCarrier
import QG.Scalar.Geometry.Normalization.CalibrationPreparation
import QG.Boson.Coherent

/-! Extend a normal density on the finite-mode Fock carrier by the vacuum
on the orthogonal complement and transport it through physical dilation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel Boson ScalarModel.BH ScalarModel.BH.Composite Canonical.BH.Calibration

variable {H : Hilbert} {ħ : ℝ}

private theorem coherent_entry (F : Fock H ħ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f,F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) := by
  apply (F.inner _ _).unique
  exact (exponential_sum f g).congr_fun fun n =>
    sectorInner_congr (F.exponential f hf n) (F.exponential g hg n)

/-- The active Fock space is the closed span of exponential vectors with
one-particle data in the complex carrier. -/
def fockCarrier (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient) : Submodule ℂ H.E :=
  (Submodule.span ℂ {x | ∃ f : Amp, Amplitude f ∧ ampLp f ∈ C ∧ x = F.expVec f}).topologicalClosure

instance (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient) :
    (fockCarrier F C).HasOrthogonalProjection := by
  have hc : IsClosed (fockCarrier F C : Set H.E) := Submodule.isClosed_topologicalClosure _
  let := hc.isComplete.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The physical displacement tested on the active Fock space. -/
def carrierWeyl (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient) (f : Amp) :
    fockCarrier F C →L[ℂ] fockCarrier F C :=
  (fockCarrier F C).orthogonalProjectionOnto.comp ((unitaryOp (F.D f)).comp (fockCarrier F C).subtypeL)

private theorem carrier_le_ker {F : Fock H ħ} {C : Submodule ℂ RealFrameAmbient}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (T : H.E →L[ℂ] V)
    (h : ∀ f, Amplitude f → ampLp f ∈ C → T (F.expVec f) = 0) : fockCarrier F C ≤ T.ker := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,hfC,rfl⟩
    exact h f hf hfC
  · exact T.isClosed_ker

private theorem pair_of_orthogonal {C : Submodule ℂ RealFrameAmbient} {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) (huC : ampLp u ∈ C) (hvC : ampLp v ∈ Cᗮ) :
    pairAmp u v = 0 ∧ pairAmp v u = 0 := by
  have h := (ampLp_inner hu hv).symm.trans ((Submodule.mem_orthogonal _ _).mp hvC _ huC)
  exact ⟨h,by rw [← pair_conj u v,h,map_zero]⟩

private theorem carrier_coherent_entry (F : Fock H ħ) {C : Submodule ℂ RealFrameAmbient}
    {f u v a b : Amp} (he : f = u + v)
    (hu : Amplitude u) (hv : Amplitude v) (ha : Amplitude a) (hb : Amplitude b)
    (huC : ampLp u ∈ C) (hvC : ampLp v ∈ Cᗮ) (haC : ampLp a ∈ C) (hbC : ampLp b ∈ C) :
    ⟪F.expVec a,F.D f (F.expVec b)⟫_ℂ =
      Complex.exp (-(normAmp v ^ 2 / 2 : ℝ) : ℂ) * ⟪F.expVec a,F.D u (F.expVec b)⟫_ℂ := by
  subst f
  have hUV := pair_of_orthogonal hu hv huC hvC
  have hAV := pair_of_orthogonal ha hv haC hvC
  have hBV := pair_of_orthogonal hb hv hbC hvC
  have hnorm : pairAmp (u + v) (u + v) = pairAmp u u + pairAmp v v := by
    rw [pair_add_left hu hv (amplitude_add hu hv),pair_add_right hu hv hu,pair_add_right hu hv hv,
      hUV.1,hUV.2,add_zero,zero_add]
  have hp : pairAmp (u + v) b = pairAmp u b := by
    rw [pair_add_left hu hv hb,hBV.2,add_zero]
  have hq : pairAmp a ((u + v) + b) = pairAmp a (u + b) := by
    rw [pair_add_right (amplitude_add hu hv) hb ha,pair_add_right hu hv ha,hAV.1,add_zero,
      pair_add_right hu hb ha]
  rw [F.ordinary _ _ (amplitude_add hu hv) hb,F.ordinary _ _ hu hb,
    inner_smul_right,inner_smul_right,coherent_entry F ha (amplitude_add (amplitude_add hu hv) hb),
    coherent_entry F ha (amplitude_add hu hb), hnorm,hp,hq,pair_norm_sq hv,
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The orthogonal complement contributes its exact vacuum characteristic
to each matrix entry of the active density. -/
theorem carrierWeyl_add_orthogonal (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) (huC : ampLp u ∈ C) (hvC : ampLp v ∈ Cᗮ) :
    carrierWeyl F C (u + v) = Complex.exp (-(normAmp v ^ 2 / 2 : ℝ) : ℂ) • carrierWeyl F C u := by
  let z := Complex.exp (-(normAmp v ^ 2 / 2 : ℝ) : ℂ)
  let T := unitaryOp (F.D (u + v)) - z • unitaryOp (F.D u)
  have h₁ (a : Amp) (ha : Amplitude a) (haC : ampLp a ∈ C) :
      fockCarrier F C ≤ ((innerSL ℂ (F.expVec a)).comp T).ker := by
    apply carrier_le_ker
    intro b hb hbC
    change ⟪F.expVec a,F.D (u+v) (F.expVec b) - z • F.D u (F.expVec b)⟫_ℂ = 0
    rw [inner_sub_right,inner_smul_right,carrier_coherent_entry F rfl hu hv ha hb huC hvC haC hbC,sub_self]
  have h₂ (b : fockCarrier F C) : fockCarrier F C ≤ (innerSL ℂ (T b)).ker := by
    apply carrier_le_ker
    intro a ha haC
    change ⟪T b,F.expVec a⟫_ℂ = 0
    rw [← inner_conj_symm]
    have h := h₁ a ha haC b.property
    change ⟪F.expVec a,T b⟫_ℂ = 0 at h
    rw [h,map_zero]
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℂ
  intro a
  change ⟪a,(fockCarrier F C).orthogonalProjectionOnto (F.D (u + v) b)⟫_ℂ =
    ⟪a,z • (fockCarrier F C).orthogonalProjectionOnto (F.D u b)⟫_ℂ
  rw [inner_smul_right,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have h := h₂ b a.property
  change ⟪T b,(a : H.E)⟫_ℂ = 0 at h
  have h' : ⟪(a : H.E),T b⟫_ℂ = 0 := by rw [← inner_conj_symm,h,map_zero]
  change ⟪(a : H.E),F.D (u + v) b - z • F.D u b⟫_ℂ = 0 at h'
  rwa [inner_sub_right,inner_smul_right,sub_eq_zero] at h'

private theorem dilate_add_carrier (L : ℝ) (f g : Amp) :
    dilate L (f + g) = dilate L f + dilate L g := by
  funext k i
  simp only [dilate,Pi.add_apply,mul_add]

private theorem scaledWeyl_eq (F : Fock H ħ) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) :
    pullOp (F.scaling L) (unitaryOp (F.D (dilate L f))) = unitaryOp (F.D f) := by
  let T := pullOp (F.scaling L) (unitaryOp (F.D (dilate L f))) - unitaryOp (F.D f)
  have hGen : Submodule.span ℂ (F.expVec '' {g | Amplitude g}) ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change (F.scaling L).symm (F.D (dilate L f) (F.scaling L (F.expVec g))) - F.D f (F.expVec g) = 0
    rw [sub_eq_zero]
    apply (F.scaling L).injective
    rw [LinearIsometryEquiv.apply_symm_apply,F.scalingLaw L hL g hg,
      F.ordinary _ _ (dilate_valid hL hf) (dilate_valid hL hg),F.ordinary _ _ hf hg,
      map_smul,F.scalingLaw L hL _ (amplitude_add hf hg),dilate_pair hL f f,dilate_pair hL f g,
      dilate_add_carrier]
  have hK := Submodule.topologicalClosure_minimal _ hGen T.isClosed_ker
  apply ContinuousLinearMap.ext
  intro b
  have hb : b ∈ (Submodule.span ℂ (F.expVec '' {g | Amplitude g})).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,F.total.closure_eq]
    exact mem_univ _
  exact sub_eq_zero.mp (hK hb)

/-- Install a density supported on the active carrier in the original
physical Fock space, with one unitary dilation of every vector. -/
def installCarrierDensity (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient)
    (ρ : Density (fockCarrier F C)) (L : ℝ) : State H where
  vec n := F.scaling L (ρ.vec n : H.E)
  trace_one := ρ.trace_one.congr_fun fun n => by
    rw [LinearIsometryEquiv.norm_map]
    rfl

/-- The density installed in the ambient space reads the original
compressed characteristic at the physical dilation. -/
theorem installCarrierDensity_read (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient)
    (ρ : Density (fockCarrier F C)) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    (installCarrierDensity F C ρ L).read (unitaryOp (F.D (dilate L f))) = ρ.read (carrierWeyl F C f) := by
  apply tsum_congr
  intro n
  let b : fockCarrier F C := ρ.vec n
  let U := F.scaling L
  change ⟪U b,F.D (dilate L f) (U b)⟫_ℂ =
    ⟪b,(fockCarrier F C).orthogonalProjectionOnto (F.D f b)⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,← U.symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply]
  exact congrArg (fun v : H.E => ⟪(b : H.E),v⟫_ℂ)
    (congrArg (fun T : Op H => T (b : H.E)) (scaledWeyl_eq F hL hf))

variable {c : Constants} {p : Prior} {n : ℕ} {S : Tangent}

/-- A finite-carrier normal Gaussian realizes the full prior characteristic
on the given physical representation for every positive dilation. -/
theorem install_finite_prior_gaussian {x : Realized c} (D : Difference p n S)
    (ρ : Density (fockCarrier x.F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl x.F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    (installCarrierDensity x.F (carrier D) ρ L).read (unitaryOp (x.F.D (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ) := by
  obtain ⟨u,hu,hU,_,hFactor⟩ := characteristic_factors D hf
  have huA := (DifferenceProof.mem_regular.mp hu).1
  let v := f - u
  have hv : Amplitude v := amplitude_sub hf huA
  have huC : ampLp u ∈ carrier D := hU.symm ▸ ((carrier D).orthogonalProjectionOnto (ampLp f)).property
  have hvC : ampLp v ∈ (carrier D)ᗮ := by
    rw [show ampLp v = ampLp f - ampLp u from ampLp_sub hf huA,hU]
    exact (carrier D).sub_starProjection_mem_orthogonal _
  have hsum : u + v = f := by simp [v,add_sub_cancel]
  have hW : carrierWeyl x.F (carrier D) f =
      Complex.exp (-(normAmp v ^ 2 / 2 : ℝ) : ℂ) • carrierWeyl x.F (carrier D) u :=
    (congrArg (carrierWeyl x.F (carrier D)) hsum.symm).trans
      (carrierWeyl_add_orthogonal _ _ huA hv huC hvC)
  rw [installCarrierDensity_read _ _ ρ hL hf, hFactor, hW]
  change ρ.read (Complex.exp (-(normAmp v ^ 2 / 2 : ℝ) : ℂ) • carrierWeyl x.F (carrier D) u) = _
  rw [← hρ u huA huC,mul_comm]
  unfold Density.read
  simp only [v,smul_apply,inner_smul_right,tsum_mul_left]

/-- The finite carrier is the only normal-density supplier required by the
certified centred preparation. The vacuum factor and dilation are exact. -/
theorem loaded_prepared_of_finiteCarrierGaussian {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    (ρ : Density (fockCarrier x.F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl x.F (carrier D) f) =
        Complex.exp (-(gaussian p n (A.tangent a p.date) f / 2 : ℝ) : ℂ)) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, prepared T D M v R ∧
        ∃ s, recentered D x R s ∧ ∀ i, (T.ρ R).vec i =
          loadOrder w R (A.y a) s (multiplier D M • v)
            ((installCarrierDensity x.F (carrier D) ρ (length c R)).vec i) := by
  apply loaded_prepared_of_centeredGaussian D M v (fun R => installCarrierDensity x.F (carrier D) ρ (length c R))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR f hf
  exact install_finite_prior_gaussian D ρ hρ
    (show 0 < R * c.length from mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))) hf

/-- The finite carrier is the only normal-density supplier required by the
certified centred preparation. The vacuum factor and dilation are exact. -/
theorem prepared_of_finiteCarrierGaussian {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    (ρ : Density (fockCarrier x.F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl x.F (carrier D) f) =
        Complex.exp (-(gaussian p n (A.tangent a p.date) f / 2 : ℝ) : ℂ)) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, prepared T D M v R := by
  obtain ⟨T, hD, hM, hv, hT⟩ := loaded_prepared_of_finiteCarrierGaussian D M v ρ hρ
  exact ⟨T, hD, hM, hv, hT.mono fun _ h => h.1⟩

end QG.Scalar.Geometry.PriorGaussian
