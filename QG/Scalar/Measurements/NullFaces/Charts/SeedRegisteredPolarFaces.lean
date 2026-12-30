import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredJointFace
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredPolarRaw

/-! A common time cap for the original incoming faces of a compact prior. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry
open PilotGrazingAmbient NativePilotAdmission
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The signed common-radius input with an additional certificate on
each realized diamond. -/
def SeedRegisteredRawFamily {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {χ : Test} (hχ : Completion χ)
    (shape τ : ℝ)
    (P : ∀ (_θ : Param) {b : ℝ} {z : Label}, QG.Canonical.Null.Diamond e b z → Prop) : Prop :=
  ∃ k₀ > (0 : ℝ), ∃ ε > 0, ∃ W : Set (Param × ℝ), IsOpen W ∧ ((0,shape),0) ∈ W ∧
    ∃ R σ : (Param × ℝ) × ℝ → ℝ,
      let Wpos := W ∩ {w | 0 < w.1.1}
      ContinuousOn R (W ×ˢ Ioo (-ε) ε) ∧ ContinuousOn σ (W ×ˢ Ioo (-ε) ε) ∧
      ContDiffOn ℝ ∞ R (Wpos ×ˢ Ioo (-ε) ε) ∧ ContDiffOn ℝ ∞ σ (Wpos ×ˢ Ioo (-ε) ε) ∧
      ∀ w ∈ W, 0 < w.2 →
        ∃ D : SeedDiamondRawInputs e (seedLabel c χ w.1) τ w.2,
          (∀ r ∈ Icc 0 D.rim, k₀ ≤ D.fields.k (0,r)) ∧
          P w.1 (D.realize hχ (seedLabel_spec c χ w.1)) ∧
          R (w,0) = w.2 ∧ σ (w,0) = D.rim ∧
          ∀ t ∈ Ioo (-ε) ε, σ (w,t) ∈ D.S ∧ D.q (0,σ (w,t)) = (t,R (w,t)) ∧
            HasDerivAt (fun u => R (w,u))
              (-(seedUpper_speed (singletonPsi e (seedLabel c χ w.1))
                (singletonLapse e (seedLabel c χ w.1))
                (singletonShift e (seedLabel c χ w.1)) (t,R (w,t)))) t

/-- On any compact set of parameters accommodated by the registered joint
raw chart, all realized diamonds have the same signed incoming time cap.
The selected labels coincide with the literal seeds on an open set
containing that compact set. -/
theorem seedRegistered_jointFaces_on_compact_of_raw {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) {τ : ℝ}
    (P : ∀ (_θ : Param) {b : ℝ} {z : Label}, QG.Canonical.Null.Diamond e b z → Prop)
    (hRawFamily : SeedRegisteredRawFamily e hχ shape τ P) :
    ∃ W : Set (Param × ℝ), IsOpen W ∧ ((0,shape),0) ∈ W ∧
      ∀ {b : ℝ}, 0 < b → ∀ {K : Set Param}, IsCompact K → K.Nonempty →
        (∀ θ ∈ K, (θ,b) ∈ W) →
        ∃ T > 0, ∃ B₀ > (0 : ℝ), ∃ V : Set Param, IsOpen V ∧ K ⊆ V ∧
          ∃ (z : Param → Label) (D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ))
            (A : ∀ θ, PilotRadialADM (D θ)) (F : ∀ θ, PilotBondiFace (A θ)),
            (∀ θ, (F θ).time = T) ∧ (∀ θ, (D θ).slab = Ioo (-τ) τ) ∧
            (∀ θ ∈ V, B₀ ≤ (D θ).B) ∧
            (∀ θ ∈ V, z θ = seedLabel c χ θ) ∧
            (∀ θ ∈ V, P θ (D θ)) ∧
            (∀ θ, ∃ S : FacePastSphericalFields (D θ), A θ = facePast_sphericalADM S) ∧
            ContinuousOn (fun a : Param × ℝ => (F a.1).radius a.2) (V ×ˢ ball 0 T) ∧
            ContDiffOn ℝ ∞ (fun a : Param × ℝ => (F a.1).radius a.2)
              ((V ∩ {θ | 0 < θ.1}) ×ˢ ball 0 T) := by
  classical
  obtain ⟨k₀,hk₀,ε,hε,W,hW,hW₀,R,σ,hRC,hσC,hR,_hσ,hRaw⟩ :=
    hRawFamily
  refine ⟨W,hW,hW₀,?_⟩
  intro b hb K hK hNE hKsub
  obtain ⟨θ₀,hθ₀⟩ := hNE
  let slice (θ : Param) := (θ,b)
  let Wb := slice ⁻¹' W
  let J := Ioo (-ε) ε
  let f (a : Param × ℝ) := (slice a.1,a.2)
  have hSlice : ContDiff ℝ ∞ slice := contDiff_id.prodMk contDiff_const
  have hF : ContDiff ℝ ∞ f := (hSlice.comp contDiff_fst).prodMk contDiff_snd
  have hWb : IsOpen Wb := hW.preimage hSlice.continuous
  have hσb : ContinuousOn (σ ∘ f) (Wb ×ˢ J) :=
    hσC.comp hF.continuous.continuousOn (fun _ ha => ha)
  let B := (Wb ×ˢ J) ∩ (σ ∘ f) ⁻¹' Ioi 0
  have hB : IsOpen B := hσb.isOpen_inter_preimage (hWb.prod isOpen_Ioo) isOpen_Ioi
  have h0J : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hε,hε⟩
  have hKB : K ×ˢ ({0} : Set ℝ) ⊆ B := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    change t = 0 at ht
    subst t
    obtain ⟨Q,_,_,_,hσ₀,_⟩ := hRaw (θ,b) (hKsub θ hθ) hb
    refine ⟨⟨hKsub θ hθ,h0J⟩,?_⟩
    change 0 < σ ((θ,b),0)
    rw [hσ₀]
    exact Q.rim_pos
  obtain ⟨V,I,hV,hI,hKV,h0I,hVI⟩ :=
    generalized_tube_lemma hK isCompact_singleton hB hKB
  have h0I' : (0 : ℝ) ∈ I := h0I rfl
  obtain ⟨T,hT,hTI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds h0I')
  have hMap (a : Param × ℝ) (ha : a ∈ V ×ˢ ball 0 T) : a ∈ B :=
    hVI ⟨ha.1,hTI ha.2⟩
  have hVb (θ : Param) (hθ : θ ∈ V) : (θ,b) ∈ W :=
    (hMap (θ,0) ⟨hθ,mem_ball_self hT⟩).1.1
  let mark (θ : Param) := σ ((θ,b),0)
  have hMarkC : ContinuousOn mark V :=
    hσb.comp (continuous_id.prodMk continuous_const).continuousOn (fun θ hθ =>
      (hMap (θ,0) ⟨hθ,mem_ball_self hT⟩).1)
  obtain ⟨θmin,hθmin,hMin⟩ := hK.exists_isMinOn ⟨θ₀,hθ₀⟩ (hMarkC.mono hKV)
  have hMinPos : 0 < mark θmin :=
    (hMap (θmin,0) ⟨hKV hθmin,mem_ball_self hT⟩).2
  let m := mark θmin / 2
  have hm : 0 < m := half_pos hMinPos
  let V' := V ∩ mark ⁻¹' Ioi m
  have hV' : IsOpen V' := hMarkC.isOpen_inter_preimage hV isOpen_Ioi
  have hKV' : K ⊆ V' := fun θ hθ => ⟨hKV hθ,(half_lt_self hMinPos).trans_le (hMin hθ)⟩
  let arg (θ : Param) := if θ ∈ V then θ else θ₀
  have hArg (θ : Param) : arg θ ∈ V := by
    by_cases hθ : θ ∈ V
    · simpa only [arg,ite_eq_left hθ] using hθ
    · simpa only [arg,ite_eq_right hθ] using hKV hθ₀
  let z (θ : Param) := seedLabel c χ (arg θ)
  have hz (θ : Param) : Seed c χ (arg θ) (z θ) := seedLabel_spec c χ (arg θ)
  let Q (θ : Param) : SeedDiamondRawInputs e (z θ) τ b :=
    Classical.choose (hRaw (arg θ,b) (hVb (arg θ) (hArg θ)) hb)
  have hQ (θ : Param) := Classical.choose_spec (hRaw (arg θ,b) (hVb (arg θ) (hArg θ)) hb)
  let D (θ : Param) := (Q θ).realize hχ (hz θ)
  let A (θ : Param) := (Q θ).realizeADM hχ (hz θ)
  have hFaces (θ : Param) (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      let y := ((arg θ,b),t)
      σ y ∈ (Q θ).S ∧ 0 < σ y ∧ (Q θ).q (0,σ y) = (t,R y) ∧
        HasDerivAt (fun u => R ((arg θ,b),u))
          (-(seedUpper_speed (singletonPsi e (z θ)) (singletonLapse e (z θ))
            (singletonShift e (z θ)) (t,R y))) t := by
    have ht' : t ∈ ball (0 : ℝ) T := by
      rwa [Real.ball_eq_Ioo,zero_sub,zero_add]
    have hv := hMap (arg θ,t) ⟨hArg θ,ht'⟩
    obtain ⟨hσS,hGraph,hDeriv⟩ := (hQ θ).2.2.2.2 t hv.1.2
    exact ⟨hσS,hv.2,hGraph,hDeriv⟩
  let F (θ : Param) : PilotBondiFace (A θ) :=
    (Q θ).bondiFace hχ (hz θ) hT (hQ θ).2.2.1 (hQ θ).2.2.2.1 (hFaces θ)
  refine ⟨T,hT,k₀*m,mul_pos hk₀ hm,V',hV',hKV',z,D,A,F,
    fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro θ hθ
    have hMark : m ≤ (Q θ).rim := by
      rw [← (hQ θ).2.2.2.1,show arg θ = θ from ite_eq_left hθ.1]
      exact (show m < mark θ from hθ.2).le
    exact (mul_le_mul_of_nonneg_left hMark hk₀.le).trans
      ((Q θ).realize_affine_lower hχ (hz θ) (hQ θ).1)
  · intro θ hθ
    simp only [z,arg,ite_eq_left hθ.1]
  · intro θ hθ
    change P θ ((Q θ).realize hχ (hz θ))
    have h := (hQ θ).2.1
    change P (arg θ) ((Q θ).realize hχ (hz θ)) at h
    have hPred : @P (arg θ) b (z θ) = @P θ b (z θ) :=
      congrArg (fun p => @P p b (z θ)) (ite_eq_left hθ.1)
    rwa [hPred] at h
  · intro θ
    exact ⟨facePast_sphericalFields_of_seed (D θ) hχ (hz θ),rfl⟩
  · have hCont := hRC.comp hF.continuous.continuousOn
      (fun a ha => (hMap a ⟨ha.1.1,ha.2⟩).1 : MapsTo f (V' ×ˢ ball 0 T) (W ×ˢ J))
    refine hCont.congr ?_
    rintro ⟨θ,t⟩ hθ
    change R ((arg θ,b),t) = R ((θ,b),t)
    rw [show arg θ = θ from ite_eq_left hθ.1.1]
  · have hSmooth := hR.comp hF.contDiffOn
      (fun a ha => ⟨⟨(hMap a ⟨ha.1.1.1,ha.2⟩).1.1,ha.1.2⟩,(hMap a ⟨ha.1.1.1,ha.2⟩).1.2⟩ :
        MapsTo f ((V' ∩ {θ | 0 < θ.1}) ×ˢ ball 0 T) ((W ∩ {w | 0 < w.1.1}) ×ˢ J))
    refine hSmooth.congr ?_
    rintro ⟨θ,t⟩ hθ
    change R ((arg θ,b),t) = R ((θ,b),t)
    rw [show arg θ = θ from ite_eq_left hθ.1.1.1]

theorem seedRegistered_jointPolarFaces_on_compact {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ W : Set (Param × ℝ), IsOpen W ∧ ((0,shape),0) ∈ W ∧
      ∀ {b : ℝ}, 0 < b → ∀ {K : Set Param}, IsCompact K → K.Nonempty →
        (∀ θ ∈ K, (θ,b) ∈ W) →
        ∃ T > 0, ∃ B₀ > (0 : ℝ), ∃ V : Set Param, IsOpen V ∧ K ⊆ V ∧
          ∃ (z : Param → Label) (D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ))
            (A : ∀ θ, PilotRadialADM (D θ)) (F : ∀ θ, PilotBondiFace (A θ)),
            (∀ θ, (F θ).time = T) ∧ (∀ θ, (D θ).slab = Ioo (-τ) τ) ∧
            (∀ θ ∈ V, B₀ ≤ (D θ).B) ∧
            (∀ θ ∈ V, z θ = seedLabel c χ θ) ∧
            (∀ θ ∈ V, FacePolarCertified (D θ)) ∧
            (∀ θ, ∃ S : FacePastSphericalFields (D θ), A θ = facePast_sphericalADM S) ∧
            ContinuousOn (fun a : Param × ℝ => (F a.1).radius a.2) (V ×ˢ ball 0 T) ∧
            ContDiffOn ℝ ∞ (fun a : Param × ℝ => (F a.1).radius a.2)
              ((V ∩ {θ | 0 < θ.1}) ×ˢ ball 0 T) := by
  exact seedRegistered_jointFaces_on_compact_of_raw e hχ shape (fun _ {_} {_} D => FacePolarCertified D)
    (seedRegistered_jointRawPolarInputs e G hFlow hLift hχ shape hτ)

theorem seedRegistered_eventually_jointFaces_of_raw {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) {τ : ℝ}
    (P : ∀ (_θ : Param) {b : ℝ} {z : Label}, QG.Canonical.Null.Diamond e b z → Prop)
    (hRawFamily : SeedRegisteredRawFamily e hχ shape τ P) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∃ T > 0, ∃ B₀ > (0 : ℝ), ∃ V : Set Param, IsOpen V ∧ (0,shape) ∈ V ∧
        ∃ (z : Param → Label) (D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ))
          (A : ∀ θ, PilotRadialADM (D θ)) (F : ∀ θ, PilotBondiFace (A θ)),
          (∀ θ, (F θ).time = T) ∧ (∀ θ, (D θ).slab = Ioo (-τ) τ) ∧
          (∀ θ ∈ V, B₀ ≤ (D θ).B) ∧
          (∀ θ ∈ V, z θ = seedLabel c χ θ) ∧
            (∀ θ ∈ V, P θ (D θ)) ∧
          (∀ θ, ∃ S : FacePastSphericalFields (D θ), A θ = facePast_sphericalADM S) ∧
          ContinuousOn (fun a : Param × ℝ => (F a.1).radius a.2) (V ×ˢ ball 0 T) ∧
          ContDiffOn ℝ ∞ (fun a : Param × ℝ => (F a.1).radius a.2)
            ((V ∩ {θ | 0 < θ.1}) ×ˢ ball 0 T) := by
  obtain ⟨W,hW,hW₀,hFaces⟩ := seedRegistered_jointFaces_on_compact_of_raw e hχ shape P hRawFamily
  have hSlice : Continuous (fun b : ℝ => (((0,shape) : Param),b)) := continuous_const.prodMk continuous_id
  have hEvent : ∀ᶠ b in 𝓝[>] (0 : ℝ), ((0,shape),b) ∈ W :=
    ((hSlice.continuousAt (x := 0)).tendsto.eventually (hW.mem_nhds hW₀)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hEvent] with b hb hw
  obtain ⟨T,hT,B₀,hB₀,V,hV,hKV,h⟩ := hFaces (show 0 < b from hb) isCompact_singleton
    (singleton_nonempty ((0,shape) : Param)) (fun θ hθ => (mem_singleton_iff.mp hθ).symm ▸ hw)
  exact ⟨T,hT,B₀,hB₀,V,hV,hKV rfl,h⟩

theorem seedRegistered_eventually_jointPolarFaces {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∃ T > 0, ∃ B₀ > (0 : ℝ), ∃ V : Set Param, IsOpen V ∧ (0,shape) ∈ V ∧
        ∃ (z : Param → Label) (D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ))
          (A : ∀ θ, PilotRadialADM (D θ)) (F : ∀ θ, PilotBondiFace (A θ)),
          (∀ θ, (F θ).time = T) ∧ (∀ θ, (D θ).slab = Ioo (-τ) τ) ∧
          (∀ θ ∈ V, B₀ ≤ (D θ).B) ∧
          (∀ θ ∈ V, z θ = seedLabel c χ θ) ∧
            (∀ θ ∈ V, FacePolarCertified (D θ)) ∧
          (∀ θ, ∃ S : FacePastSphericalFields (D θ), A θ = facePast_sphericalADM S) ∧
          ContinuousOn (fun a : Param × ℝ => (F a.1).radius a.2) (V ×ˢ ball 0 T) ∧
          ContDiffOn ℝ ∞ (fun a : Param × ℝ => (F a.1).radius a.2)
            ((V ∩ {θ | 0 < θ.1}) ×ˢ ball 0 T) := by
  exact seedRegistered_eventually_jointFaces_of_raw e hχ shape (fun _ {_} {_} D => FacePolarCertified D)
    (seedRegistered_jointRawPolarInputs e G hFlow hLift hχ shape hτ)

end QG.Scalar.Laboratory
