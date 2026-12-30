import QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandEvent
import QG.Scalar.Fields.Returns.Sharp.SharpReturnCompactTail
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondUniform

/-! The interacting closing kick has a single active annulus at fixed
dilation, arbitrary count cutoff with a uniform tail, and a common
continuity modulus for its bounded-count conjugate projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson

private theorem secondAmp_continuous {g : Amp} (hg : Amplitude g) {L : ℝ} (hL : 0 < L)
    (b : ℝ) (hflight : Continuous (fun t : ℝ => ampLp (freeFlight t g))) :
    Continuous (fun t : ℝ => ampLp ((L*b) • dilate L (-freeFlight t g))) := by
  let f (t : ℝ) := (L*b) • dilate L (-freeFlight t g)
  have hf (t : ℝ) : Amplitude (f t) :=
    line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hg))) _
  have hdist (s t : ℝ) : normAmp (f s-f t) = |L*b| * normAmp (freeFlight s g-freeFlight t g) := by
    have he : f s-f t = (-(L*b) : ℂ) • dilate L (freeFlight s g-freeFlight t g) := by
      funext k i
      simp only [f,dilate,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
      ring
    have hv := dilate_valid hL (amplitude_sub (freeFlight_valid s hg) (freeFlight_valid t hg))
    rw [he,← ampLp_norm (amplitude_smul _ hv),ampLp_smul _ hv,norm_smul,norm_neg,
      ← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,ampLp_norm hv]
    simp only [normAmp,dilate_pair hL]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (ampLp_tendsto hf (hf t)).mpr
  simp_rw [hdist]
  simpa only [mul_zero] using ((ampLp_tendsto (fun s => freeFlight_valid s hg)
    (freeFlight_valid t hg)).mp ((hflight.continuousAt (x := t)).tendsto)).const_mul |L*b|

/-- The uniform bounded-count closing test and its localized bra. -/
def SharpReturnAnnularTests {c : Constants} {x : Realized c}
    (S : Sectors x.H) (w : Field x) (z : Label) (L b : ℝ)
    (I : Set ℝ) (V : Set Space3) (hV : MeasurableSet V) (M : ℕ) (μ : ℝ) : Prop :=
  (∀ t ∈ I, ∀ v : x.H.E, ‖v‖ = 1 →
          (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) →
          μ ≤ ‖((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ))
            (x.J.symm (sharpReturnSecond w z L b t (x.J v)))‖) ∧
        (∀ s t : ℝ, ∀ v : x.H.E, ‖v‖ = 1 → v ∈ sharpOffBand S V →
          let P := ((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ))
          let bra (t : ℝ) (u : x.H.E) :=
            (sharpReturnSecond w z L b t).symm (x.J (P (x.J.symm (sharpReturnSecond w z L b t (x.J u)))))
          dist (bra s v) (bra t v) = dist (bra s S.vac) (bra t S.vac)) ∧
        (∀ t (g : Amp), Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
          ∀ v : x.H.E, let U := (x.J.trans (sharpReturnSecond w z L b t)).trans x.J.symm
          U (S.displacement g v) = S.displacement g (U v)) ∧
        (∀ v : x.H.E, Continuous fun t : ℝ => sharpReturnSecond w z L b t v)

set_option maxHeartbeats 1200000 in
private theorem secondPhysical_annularTests
    {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (hz : commutingShift z = 0)
    (hAnn : Annular (amplitude c.hbar z)) (hgN : 0 < normAmp (amplitude c.hbar z))
    (hflight : Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z)))
    {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0)
    {I : Set ℝ} (hI : IsCompact I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0)
    {V : Set Space3} (hV : MeasurableSet V) (hSym : ∀ k, -k ∈ V ↔ k ∈ V)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → amplitude c.hbar z (L • k) = 0)
    (hLocal : ∀ t (e : Amp), Amplitude e → (∀ᵐ k ∂volume, k ∈ V → e k = 0) →
      ∀ u : x.H.E, let U := A.W S B ((L*b) • dilate L (-freeFlight t (amplitude c.hbar z)))
      U (S.displacement e u) = S.displacement e (U u)) :
    ∃ M : ℕ, ∃ μ > (0:ℝ), SharpReturnAnnularTests S w z L b I V hV M μ := by
  let g := amplitude c.hbar z
  let f (t : ℝ) := (L*b) • dilate L (-freeFlight t g)
  let U (t : ℝ) := A.W S B (f t)
  have hg : Amplitude g := hAnn.1
  have hf (t : ℝ) : Amplitude (f t) :=
    line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hg))) _
  have hToPhysical (t : ℝ) (u : x.H.E) :
      sharpReturnSecond w z L b t (x.J u) = x.J (U t u) := field_action x A S B hx w (hf t) u
  have hphysical (t : ℝ) (u : x.H.E) :
      x.J.symm (sharpReturnSecond w z L b t (x.J u)) = U t u := by
    rw [hToPhysical,x.J.symm_apply_apply]
  have hcont (u : x.H.E) : Continuous (fun t : ℝ => U t u) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact A.W_tendsto S B hf (hf t) ((secondAmp_continuous hg hL b hflight).tendsto t) u
  let Packet := {v : x.H.E // ‖v‖ = 1 ∧
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V}
  obtain ⟨μ,hμ,hnv⟩ := sharpReturn_secondPhysical_nonvacuum_uniform A S B hx w z hz hgN
    hflight hL hb hV hSym hgV hI hne hpos
  have hnv' (t : ℝ) (ht : t ∈ I) (v : Packet) :
      μ ≤ ‖U t v.val - (sharpOffBand S V).starProjection (U t v.val)‖ := by
    simpa only [hphysical] using hnv t ht v.val v.property.1 v.property.2
  have hLaw (t : ℝ) (_ht : t ∈ I) (v : Packet) :
       ((sharpBandCount V hV).spectral S).law (U t v.val) =
       ((sharpBandCount V hV).spectral S).law (U t S.vac) :=
    sharpReturn_localKick_bandLaw S hV (U t) (hLocal t) v.property.1
      (sharpOffBand_mem_of_wave S hV v.property.2)
  obtain ⟨M,hM⟩ := sharpReturn_boundedBand_lower_of_compact_law S hV hI
    (fun t => U t S.vac) (hcont S.vac).continuousOn (fun t (v : Packet) => U t v.val) hμ hnv' hLaw
  refine ⟨M, μ/2, half_pos hμ, ?_, ?_, ?_, ?_⟩
  · intro t ht v hvN hv
    rw [hphysical]
    exact hM t ht ⟨v, hvN, hv⟩
  · intro s t v hvN hv P bra
    have hbra (t : ℝ) (u : x.H.E) : bra t u = x.J ((U t).symm (P (U t u))) := by
      apply (sharpReturnSecond w z L b t).injective
      simp only [bra,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply,hToPhysical]
    rw [hbra,hbra,hbra,hbra,x.J.isometry.dist_eq,x.J.isometry.dist_eq]
    exact sharpReturn_localBandBra_dist S hV measurableSet_Ioc (U s) (U t) (hLocal s) (hLocal t) hvN hv

  · intro t g hg hgV v
    change x.J.symm (sharpReturnSecond w z L b t (x.J (S.displacement g v))) =
      S.displacement g (x.J.symm (sharpReturnSecond w z L b t (x.J v)))
    simp only [hphysical]
    exact hLocal t g hg hgV v
  · intro v
    have hv : Continuous (fun t : ℝ => x.J (U t (x.J.symm v))) :=
      x.J.continuous.comp (hcont (x.J.symm v))
    simpa only [← hToPhysical,x.J.apply_symm_apply] using hv

set_option maxHeartbeats 1200000 in
/-- For the actual closing kick, one fixed annulus and one finite count
cutoff give a uniformly positive projected norm over the compact duration
set and every normalized incident packet whose legs miss that annulus.
The bra's norm difference is exactly its difference on the Fock vacuum. -/
theorem sharpReturn_secondPhysical_boundedAnnular_local
    {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (hz : commutingShift z = 0)
    (hAnn : Annular (amplitude c.hbar z)) (hgN : 0 < normAmp (amplitude c.hbar z))
    (hflight : Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z)))
    {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0)
    {I : Set ℝ} (hI : IsCompact I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    ∃ a₀ > (0 : ℝ), ∃ a₁ : ℝ, a₀ ≤ a₁ ∧
      let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ a₁}
      ∃ hV : MeasurableSet V, ∃ M : ℕ, ∃ μ > (0 : ℝ),
        (∀ t ∈ I, ∀ v : x.H.E, ‖v‖ = 1 →
          (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) →
          μ ≤ ‖((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ))
            (x.J.symm (sharpReturnSecond w z L b t (x.J v)))‖) ∧
        (∀ s t : ℝ, ∀ v : x.H.E, ‖v‖ = 1 → v ∈ sharpOffBand S V →
          let P := ((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ))
          let bra (t : ℝ) (u : x.H.E) :=
            (sharpReturnSecond w z L b t).symm (x.J (P (x.J.symm (sharpReturnSecond w z L b t (x.J u)))))
          dist (bra s v) (bra t v) = dist (bra s S.vac) (bra t S.vac)) ∧
        (∀ t (g : Amp), Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
          ∀ v : x.H.E, let U := (x.J.trans (sharpReturnSecond w z L b t)).trans x.J.symm
          U (S.displacement g v) = S.displacement g (U v)) ∧
        (∀ v : x.H.E, Continuous fun t : ℝ => sharpReturnSecond w z L b t v) := by
  let g := amplitude c.hbar z
  let f (t : ℝ) := (L*b) • dilate L (-freeFlight t g)
  let U (t : ℝ) := A.W S B (f t)
  have hg : Amplitude g := hAnn.1
  have hf (t : ℝ) : Amplitude (f t) :=
    line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hg))) _
  obtain ⟨r,R,hr,hR,hzero⟩ := hAnn.2.2
  obtain ⟨ε,hε,hcomm⟩ := sharpReturn_shearKick_annulus_commutes A S B (div_pos hr hL)
  let a₀ := min ε (r/L)
  let a₁ := max (2 / (2 : ℝ)^A.cut.first) (R/L)
  let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ a₁}
  have hV : MeasurableSet V := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have hSym (k : Space3) : -k ∈ V ↔ k ∈ V := by simp [V]
  have hContains (k : Space3) (hk : ε ≤ ‖k‖ ∧ ‖k‖ ≤ 2 / (2 : ℝ)^A.cut.first) : k ∈ V :=
    ⟨(min_le_left _ _).trans hk.1,hk.2.trans (le_max_left _ _)⟩
  have hscale (k : Space3) : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
  have hgV (k : Space3) (hk : k ∉ V) : g (L • k) = 0 := by
    apply hzero
    intro hh
    rw [hscale] at hh
    have hlo : r/L ≤ ‖k‖ := (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hh.1)
    have hhi : ‖k‖ ≤ R/L := (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hh.2)
    exact hk ⟨(min_le_right _ _).trans hlo,hhi.trans (le_max_right _ _)⟩
  have hfδ (t : ℝ) : ∀ᵐ k ∂volume, ‖k‖ < r/L → f t k = 0 := by
    apply ae_of_all
    intro k hk
    have hgz : g (L • k) = 0 := by
      apply hzero
      intro hh
      exact hk.not_ge ((div_le_iff₀ hL).mpr (by simpa only [hscale,mul_comm] using hh.1))
    funext i
    simp [f,dilate,freeFlight,congrFun hgz i]
  have hfV (t : ℝ) : ∀ᵐ k ∂volume, k ∉ V → f t k = 0 := by
    apply ae_of_all
    intro k hk
    funext i
    simp [f,dilate,freeFlight,congrFun (hgV k hk) i]
  have hLocal (t : ℝ) (e : Amp) (he : Amplitude e) (heV : ∀ᵐ k ∂volume, k ∈ V → e k = 0)
      (u : x.H.E) : U t (S.displacement e u) = S.displacement e (U t u) :=
    hcomm hSym hContains (hf t) he (hfδ t) (hfV t) heV u
  obtain ⟨M,μ,hμ,hTests⟩ := secondPhysical_annularTests A S B hx w z hz hAnn hgN
    hflight hL hb hI hne hpos hV hSym (ae_of_all _ hgV) hLocal
  exact ⟨a₀, lt_min hε (div_pos hr hL), a₁,
    (min_le_right _ _).trans (((div_le_div_iff_of_pos_right hL).mpr hR.le).trans (le_max_right _ _)),
    hV,M,μ,hμ,hTests⟩

/-- Choose the TT label sufficiently soft once. At every dilation
L ≥ 1 the actual closing test then uses an annulus of physical frequencies
at most one, with positive lower radius and a finite count cutoff. -/
theorem sharpReturn_secondPhysical_boundedSoftAnnular
    {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) :
    ∃ e > (0:ℝ), ∀ (w : Field x) (z : Label),
      commutingShift z = 0 → Annular (amplitude c.hbar z) →
      0 < normAmp (amplitude c.hbar z) →
      (∀ k, e ≤ ‖k‖ → amplitude c.hbar z k = 0) →
      (Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z))) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {b : ℝ}, b ≠ 0 →
      ∀ {I : Set ℝ}, IsCompact I → I.Nonempty → I ⊆ Ioi 0 →
      ∃ a₀ > (0:ℝ),
        let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ 1/c.length}
        (∀ k ∈ V, frequency c k ∈ Icc (c.length*a₀) 1) ∧
        ∃ hV : MeasurableSet V, ∃ M : ℕ, ∃ μ > (0:ℝ),
          SharpReturnAnnularTests S w z L b I V hV M μ := by
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let η := 1/c.length
  have hη : 0 < η := by positivity
  obtain ⟨e,he,heη,hcomm⟩ := sharpReturn_shearKick_soft_annulus_commutes A S B hη
  refine ⟨e,he,?_⟩
  intro w z hz hAnn hgN hSoft hflight L hL₁ b hb I hI hne hpos
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let g := amplitude c.hbar z
  let f (t : ℝ) := (L*b) • dilate L (-freeFlight t g)
  have hf (t : ℝ) : Amplitude (f t) :=
    line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hAnn.1))) _
  obtain ⟨r,R,hr,_,hzero⟩ := hAnn.2.2
  obtain ⟨ε,hε,hcomm⟩ := hcomm (div_pos hr hL)
  let a₀ := min (min ε (r/L)) η
  let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ η}
  have hV : MeasurableSet V := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have hSym (k : Space3) : -k ∈ V ↔ k ∈ V := by simp [V]
  have hContains (k : Space3) (hk : ε ≤ ‖k‖ ∧ ‖k‖ ≤ η) : k ∈ V :=
    ⟨((min_le_left _ _).trans (min_le_left _ _)).trans hk.1,hk.2⟩
  have hscale (k : Space3) : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
  have hlarge (k : Space3) (hk : e ≤ ‖k‖) : g (L • k) = 0 := by
    apply hSoft
    rw [hscale]
    exact hk.trans (le_mul_of_one_le_left (norm_nonneg _) hL₁)
  have hlow (k : Space3) (hk : ‖k‖ < r/L) : g (L • k) = 0 := by
    apply hzero
    intro hh
    exact hk.not_ge ((div_le_iff₀ hL).mpr (by simpa only [hscale,mul_comm] using hh.1))
  have hgV (k : Space3) (hk : k ∉ V) : g (L • k) = 0 := by
    by_cases h : a₀ ≤ ‖k‖
    · exact hlarge k (heη.trans (lt_of_not_ge fun hh => hk ⟨h,hh⟩).le)
    · exact hlow k ((lt_of_not_ge h).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hfV (t : ℝ) : ∀ᵐ k ∂volume, k ∉ V → f t k = 0 := by
    apply ae_of_all
    intro k hk
    funext i
    simp [f,dilate,freeFlight,congrFun (hgV k hk) i]
  have hfBand (t : ℝ) : ∀ᵐ k ∂volume,
      k ∉ {k : Space3 | r/L ≤ ‖k‖ ∧ ‖k‖ < e} → f t k = 0 := by
    apply ae_of_all
    intro k hk
    have hgk : g (L • k) = 0 := by
      by_cases h : r/L ≤ ‖k‖
      · exact hlarge k (le_of_not_gt fun hh => hk ⟨h,hh⟩)
      · exact hlow k (lt_of_not_ge h)
    funext i
    simp [f,dilate,freeFlight,congrFun hgk i]
  have hLocal (t : ℝ) (q : Amp) (hq : Amplitude q) (hqV : ∀ᵐ k ∂volume, k ∈ V → q k = 0)
      (u : x.H.E) : A.W S B (f t) (S.displacement q u) = S.displacement q (A.W S B (f t) u) :=
    hcomm hSym hContains (hf t) hq (hfBand t) (hfV t) hqV u
  have hFreq (k : Space3) (hk : k ∈ V) : frequency c k ∈ Icc (c.length*a₀) 1 := by
    change c.length*a₀ ≤ c.length*‖k‖ ∧ c.length*‖k‖ ≤ 1
    exact ⟨mul_le_mul_of_nonneg_left hk.1 hc.le,by
      rw [mul_comm]
      exact (le_div_iff₀ hc).mp hk.2⟩
  obtain ⟨M,μ,hμ,hTests⟩ :=
    secondPhysical_annularTests A S B hx w z hz hAnn hgN hflight hL hb hI hne hpos hV hSym
      (ae_of_all _ hgV) hLocal
  exact ⟨a₀,lt_min (lt_min hε (div_pos hr hL)) hη,hFreq,hV,M,μ,hμ,hTests⟩

set_option maxHeartbeats 1200000 in
/-- For the actual closing kick, one fixed annulus and one finite count
cutoff give a uniformly positive projected norm over the compact duration
set and every normalized incident packet whose legs miss that annulus.
The bra's norm difference is exactly its difference on the Fock vacuum. -/
theorem sharpReturn_secondPhysical_boundedAnnular
    {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (hz : commutingShift z = 0)
    (hAnn : Annular (amplitude c.hbar z)) (hgN : 0 < normAmp (amplitude c.hbar z))
    (hflight : Continuous fun t : ℝ => ampLp (freeFlight t (amplitude c.hbar z)))
    {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0)
    {I : Set ℝ} (hI : IsCompact I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    ∃ a₀ > (0 : ℝ), ∃ a₁ : ℝ, a₀ ≤ a₁ ∧
      let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ a₁}
      ∃ hV : MeasurableSet V, ∃ M : ℕ, ∃ μ > (0 : ℝ),
        (∀ t ∈ I, ∀ v : x.H.E, ‖v‖ = 1 →
          (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) →
          μ ≤ ‖((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ))
            (x.J.symm (sharpReturnSecond w z L b t (x.J v)))‖) ∧
        (∀ s t : ℝ, ∀ v : x.H.E, ‖v‖ = 1 → v ∈ sharpOffBand S V →
          let P := ((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ))
          let bra (t : ℝ) (u : x.H.E) :=
            (sharpReturnSecond w z L b t).symm (x.J (P (x.J.symm (sharpReturnSecond w z L b t (x.J u)))))
          dist (bra s v) (bra t v) = dist (bra s S.vac) (bra t S.vac)) := by
  obtain ⟨a₀,ha₀,a₁,ha₁,hV,M,μ,hμ,hnorm,hbra,_,_⟩ :=
    sharpReturn_secondPhysical_boundedAnnular_local A S B hx w z hz hAnn hgN hflight hL hb hI hne hpos
  exact ⟨a₀,ha₀,a₁,ha₁,hV,M,μ,hμ,hnorm,hbra⟩

end QG.Scalar.Fields
