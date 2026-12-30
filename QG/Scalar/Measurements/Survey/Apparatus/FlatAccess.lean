import QG.ScalarModel.Canonical
import QG.Boson.LabelShift
import QG.Boson.LegActions
import QG.Canonical.Faces
import QG.ScalarModel.BlackHoles.Storage
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Fixed-mark access for the canonical scalar and transverse-traceless Cauchy pairs. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace
namespace QG.Scalar.Laboratory
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {H : Hilbert}

/-- Both entries are supported in the same spatial region. -/
def pairSupport (O : Set Space3) (z : Label) : Prop :=
  SliceSupport z.1 O ∧ SliceSupport z.2 O

private theorem test_zero_off {f : Test} {O : Set Space3} {r : Space3}
    (h : tsupport f ⊆ O) (hr : r ∉ O) : f r = 0 := by
  by_contra hn
  exact hr (h (subset_closure (show r ∈ Function.support (f : Space3 → ℝ) from hn)))

private theorem flat_eq_zero_of_disjoint {z w : Slice} {O P : Set Space3}
    (hz : SliceSupport z O) (hw : SliceSupport w P) (hOP : Disjoint O P) : flat z w = 0 := by
  unfold flat
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun r => ?_
  by_cases hr : r ∈ O
  · have hr' : r ∉ P := fun h => Set.disjoint_left.mp hOP hr h
    simp only [test_zero_off hw.1 hr', mul_zero, test_zero_off (hw.2 _ _) hr',
      Finset.sum_const_zero, zero_add, Pi.zero_apply]
  · simp only [test_zero_off hz.1 hr, zero_mul, test_zero_off (hz.2 _ _) hr,
      Finset.sum_const_zero, zero_add, Pi.zero_apply]

/-- Lebesgue Cauchy pairing vanishes for disjoint supports, in both slots. -/
theorem sigma_eq_zero_of_disjoint {z u : Label} {O P : Set Space3}
    (hz : pairSupport O z) (hu : pairSupport P u) (hOP : Disjoint O P) : sigma z u = 0 := by
  rw [sigma, flat_eq_zero_of_disjoint hz.1 hu.2 hOP, flat_eq_zero_of_disjoint hz.2 hu.1 hOP,
    sub_self]

private theorem mem_generated_of_mem {A : Algebra H} {T : Op H} (hT : T ∈ A) :
    T ∈ generated A := fun _ h => (h _ (Or.inl hT)).symm

private theorem generated_mono {A B : Algebra H} (h : A ⊆ B) : generated A ⊆ generated B := by
  intro T hT U hU
  apply hT U
  intro W hW
  rcases hW with hW | ⟨V, hV, rfl⟩
  · exact hU W (Or.inl (h hW))
  · exact hU _ (Or.inr ⟨V, h hV, rfl⟩)

private theorem generated_strong_limit {A : Algebra H} {T : Op H} {Tn : ℕ → Op H}
    (hA : ∀ n, Tn n ∈ generated A)
    (hT : ∀ v, Tendsto (fun n => Tn n v) atTop (𝓝 (T v))) : T ∈ generated A := by
  intro U hU
  unfold Commute SemiconjBy
  ext v
  change T (U v) = U (T v)
  apply tendsto_nhds_unique (hT (U v))
  exact ((U.continuous.tendsto (T v)).comp (hT v)).congr fun n =>
    (DFunLike.congr_fun (hA n U hU).eq v).symm

private theorem adjoint_commute_left (U : Unitary H H) (T : Op H)
    (h : Commute (unitaryOp U) T) : Commute (unitaryOp U).adjoint T := by
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  unfold Commute SemiconjBy
  ext v
  change U.symm (T v) = T (U.symm v)
  apply U.injective
  have he := DFunLike.congr_fun h.eq (U.symm v)
  change U (T (U.symm v)) = T (U (U.symm v)) at he
  simpa only [LinearIsometryEquiv.apply_symm_apply] using he.symm

private theorem commute_star_generators {α β : Type*} (A : α → Unitary H H)
    (B : β → Unitary H H)
    (h : ∀ a b, Commute (unitaryOp (A a)) (unitaryOp (B b))) :
    generated (Set.range fun a => unitaryOp (A a)) ⊆
      commutant (generated (Set.range fun b => unitaryOp (B b))) := by
  intro T hT U hU
  apply Commute.symm
  apply hU T
  rintro _ (⟨b, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
  · apply hT
    rintro _ (⟨a, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact (h a b).symm
    · exact (adjoint_commute_left _ _ (h a b)).symm
  · apply hT
    rintro _ (⟨a, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact adjoint_commute_left _ _ (h a b).symm
    · exact adjoint_commute_left _ _ (adjoint_commute_left _ _ (h a b)).symm

private theorem kick_mul (x : Realized c) (u v : Label) (y : x.H.E) :
    x.kick u (x.kick v y) = phase c.hbar (sigma u v) • x.kick (u + v) y := by
  have h := x.D.S.weyl u v y
  rw [x.C.skew] at h
  exact h

/-- The physical Weyls of two supported canonical pairs commute at the same mark. -/
theorem kick_commute_of_disjoint (x : Realized c) {u v : Label} {O P : Set Space3}
    (hu : pairSupport O u) (hv : pairSupport P v) (hOP : Disjoint O P) :
    Commute (unitaryOp (x.kick u)) (unitaryOp (x.kick v)) := by
  unfold Commute SemiconjBy
  ext y
  change x.kick u (x.kick v y) = x.kick v (x.kick u y)
  rw [kick_mul, kick_mul, sigma_eq_zero_of_disjoint hu hv hOP,
    sigma_eq_zero_of_disjoint hv hu hOP.symm, add_comm u v]

/-- The generated algebra includes both entries of every physical Cauchy pair. -/
theorem supportedLabels_commute (x : Realized c) {O P : Set Space3} (hOP : Disjoint O P) :
    supportedLabels x O ⊆ commutant (supportedLabels x P) := by
  have hr (V : Set Space3) :
      supportedLabels x V =
        generated (Set.range fun z : {z : Label // pairSupport V z} => unitaryOp (x.kick z.1)) := by
    unfold supportedLabels
    congr 1
    ext A
    constructor
    · rintro ⟨z, hq, hp, rfl⟩
      exact ⟨⟨z, hq, hp⟩, rfl⟩
    · rintro ⟨⟨z, hq, hp⟩, rfl⟩
      exact ⟨z, hq, hp, rfl⟩
  rw [hr O, hr P]
  exact commute_star_generators _ _ fun u v => kick_commute_of_disjoint x u.2 v.2 hOP

private theorem zero_sliceSupport (O : Set Space3) : SliceSupport 0 O := by
  simp [SliceSupport]

/-- Both pure Cauchy slots generate the supported-pair algebra.
The Weyl phase for recombining a configuration and a momentum is retained. -/
theorem supportedLabels_eq_slots (x : Realized c) (O : Set Space3) :
    supportedLabels x O = generated {A | ∃ q : Slice, SliceSupport q O ∧
      (A = unitaryOp (x.kick (q, 0)) ∨ A = unitaryOp (x.kick (0, q)))} := by
  let G : Algebra x.H := {A | ∃ q : Slice, SliceSupport q O ∧
    (A = unitaryOp (x.kick (q, 0)) ∨ A = unitaryOp (x.kick (0, q)))}
  apply Set.Subset.antisymm
  · intro T hT U hU
    have hpair (z : Label) (h₁ : SliceSupport z.1 O) (h₂ : SliceSupport z.2 O) :
        Commute (unitaryOp (x.kick z)) U := by
      have hq := (hU _ (Or.inl (show unitaryOp (x.kick (z.1, 0)) ∈ G from ⟨z.1, h₁, Or.inl rfl⟩))).symm
      have hp := (hU _ (Or.inl (show unitaryOp (x.kick (0, z.2)) ∈ G from ⟨z.2, h₂, Or.inr rfl⟩))).symm
      have he : unitaryOp (x.kick (z.1, 0)) * unitaryOp (x.kick (0, z.2)) =
          phase c.hbar (sigma (z.1, 0) (0, z.2)) • unitaryOp (x.kick z) := by
        ext v
        change x.kick (z.1, 0) (x.kick (0, z.2) v) =
          phase c.hbar (sigma (z.1, 0) (0, z.2)) • x.kick z v
        simpa only [Prod.mk_add_mk, add_zero, zero_add, Prod.eta] using kick_mul x (z.1, 0) (0, z.2) v
      have hc := hq.mul_left hp
      rw [he] at hc
      have hphase : phase c.hbar (sigma (z.1, 0) (0, z.2)) ≠ 0 := Complex.exp_ne_zero _
      simpa only [smul_smul, inv_mul_cancel₀ hphase, one_smul] using
        hc.smul_left (phase c.hbar (sigma (z.1, 0) (0, z.2)))⁻¹
    apply hT U
    rintro _ (⟨z, h₁, h₂, rfl⟩ | ⟨_, ⟨z, h₁, h₂, rfl⟩, rfl⟩)
    · exact (hpair z h₁ h₂).symm
    · exact (adjoint_commute_left _ _ (hpair z h₁ h₂)).symm
  · apply generated_mono
    rintro _ ⟨q, hq, rfl | rfl⟩
    · exact ⟨(q, 0), hq, zero_sliceSupport O, rfl⟩
    · exact ⟨(0, q), zero_sliceSupport O, hq, rfl⟩

/-- Generator API at a fixed mark. The physical and ordinary lines use
exactly the amplitude of the two-entry canonical label. -/
theorem canonical_generators (w : Field x) (z : Label) :
    Stone (w.Φ (amplitude c.hbar z)) (fun t => x.kick (t • z)) ∧
    Stone (w.freeΦ (amplitude c.hbar z)) (fun t => x.F.D (t • amplitude c.hbar z)) := by
  refine ⟨?_, w.ordinary _ (amplitude_valid c.quantum z)⟩
  simpa only [← amplitude_smul_label, w.extend] using
    w.physical _ (amplitude_valid c.quantum z)

private theorem amplitude_limit {f : Amp} {u : ℕ → Amp} (hf : Amplitude f)
    (hu : ∀ n, Amplitude (u n)) (h : Tendsto (fun n => ampLp (u n)) atTop (𝓝 (ampLp f))) :
    L2Limit atTop u f :=
  ⟨hf, Eventually.of_forall hu, (ampLp_tendsto hu hf).mp h⟩

/-- The Weyl law of the installed field on the entire admissible amplitude space. -/
theorem fixed_mark_weyl (w : Field x) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (v : x.H.E) : w.W f (w.W g v) = ordinaryPhase f g • w.W (f + g) v := by
  obtain ⟨u, hu⟩ := w.dense f hf
  obtain ⟨z, hz⟩ := w.dense g hg
  let a : ℕ → Amp := amplitude c.hbar ∘ u
  let b : ℕ → Amp := amplitude c.hbar ∘ z
  have ha : ∀ n, Amplitude (a n) := fun n => amplitude_valid c.quantum (u n)
  have hb : ∀ n, Amplitude (b n) := fun n => amplitude_valid c.quantum (z n)
  have ha' := (ampLp_tendsto ha hf).mpr hu.2.2
  have hb' := (ampLp_tendsto hb hg).mpr hz.2.2
  have hab : L2Limit atTop (fun n => a n + b n) (f + g) := by
    apply amplitude_limit (amplitude_add hf hg) (fun n => amplitude_add (ha n) (hb n))
    simpa only [ampLp_add (ha _) (hb _), ampLp_add hf hg] using ha'.add hb'
  have hphase : Tendsto (fun n => ordinaryPhase (a n) (b n)) atTop (𝓝 (ordinaryPhase f g)) := by
    have hp : Continuous fun p : ℂ => Complex.exp (-Complex.I * (p.im : ℂ)) := by fun_prop
    exact (hp.tendsto _).comp (pair_tendsto ha hb hf hg ha' hb')
  have hleft := unitary_tendsto_apply (w.strong _ _ hu) (w.strong _ _ hz v)
  have hright := hphase.smul (w.strong _ _ hab v)
  apply tendsto_nhds_unique hleft (hright.congr fun n => ?_)
  change ordinaryPhase (amplitude c.hbar (u n)) (amplitude c.hbar (z n)) •
      w.W (amplitude c.hbar (u n) + amplitude c.hbar (z n)) v =
    w.W (amplitude c.hbar (u n)) (w.W (amplitude c.hbar (z n)) v)
  rw [phase_label c.quantum, ← amplitude_add_label, w.extend, w.extend, w.extend, kick_mul]

/-- The real symplectic complement gives commuting physical Weyl operators. -/
theorem fixed_mark_commute (w : Field x) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : (pairAmp f g).im = 0) : Commute (unitaryOp (w.W f)) (unitaryOp (w.W g)) := by
  have hs : (pairAmp g f).im = 0 := by rw [← pair_conj, Complex.conj_im, h, neg_zero]
  unfold Commute SemiconjBy
  ext v
  change w.W f (w.W g v) = w.W g (w.W f v)
  simp only [fixed_mark_weyl w hf hg, fixed_mark_weyl w hg hf, ordinaryPhase,
    h, hs, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, add_comm f g]

/-- Take the closure of the observed Weyls in the same physical Hilbert space. -/
def markedAlgebra (w : Field x) (F : Set Amp) : Algebra x.H :=
  generated ((fun f => unitaryOp (w.W f)) '' F)

private theorem markedAlgebra_range (w : Field x) (F : Set Amp) :
    markedAlgebra w F = generated (Set.range fun f : F => unitaryOp (w.W f.1)) := by
  unfold markedAlgebra
  congr 1
  ext A
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, rfl⟩

private theorem supportedLabels_eq_marked (w : Field x) (O : Set Space3) :
    supportedLabels x O = markedAlgebra w (amplitude c.hbar '' {z | pairSupport O z}) := by
  unfold supportedLabels markedAlgebra
  congr 1
  ext A
  constructor
  · rintro ⟨z, hq, hp, rfl⟩
    exact ⟨_, ⟨z, ⟨hq, hp⟩, rfl⟩, congrArg unitaryOp (w.extend z)⟩
  · rintro ⟨_, ⟨z, ⟨hq, hp⟩, rfl⟩, rfl⟩
    exact ⟨z, hq, hp, congrArg unitaryOp (w.extend z)⟩

/-- Strong closure of the marks uses the physical fixed-setting limit supplied by the field. -/
theorem mark_mem_of_limit (w : Field x) {F : Set Amp} {f : Amp} {a : ℕ → Amp}
    (ha : ∀ n, a n ∈ F) (h : L2Limit atTop a f) :
    unitaryOp (w.W f) ∈ markedAlgebra w F := by
  apply generated_strong_limit (A := (fun g => unitaryOp (w.W g)) '' F)
    (Tn := fun n => unitaryOp (w.W (a n))) (fun n => mem_generated_of_mem ⟨a n, ha n, rfl⟩)
  exact w.strong _ _ h

/-- Lebesgue L² approximation by the observation labels gives the first inclusion.
The imaginary one-particle pairing against every exterior pair gives the second. -/
theorem markedAlgebra_sandwich (w : Field x) (F : Set Amp) (O P : Set Space3)
    (hF : ∀ f ∈ F, Amplitude f)
    (hin : ∀ z, pairSupport O z → ∃ a : ℕ → Amp, (∀ n, a n ∈ F) ∧
      L2Limit atTop a (amplitude c.hbar z))
    (hout : ∀ z, pairSupport P z → ∀ f ∈ F, (pairAmp f (amplitude c.hbar z)).im = 0) :
    supportedLabels x O ⊆ markedAlgebra w F ∧
      markedAlgebra w F ⊆ commutant (supportedLabels x P) := by
  constructor
  · intro T hT U hU
    apply hT U
    rintro _ (⟨z, hq, hp, rfl⟩ | ⟨_, ⟨z, hq, hp, rfl⟩, rfl⟩)
    · obtain ⟨a, ha, hlim⟩ := hin z ⟨hq, hp⟩
      have hk : unitaryOp (x.kick z) ∈ markedAlgebra w F := by
        rw [← w.extend]
        exact mark_mem_of_limit w ha hlim
      exact (hk U hU).symm
    · obtain ⟨a, ha, hlim⟩ := hin z ⟨hq, hp⟩
      have hk : unitaryOp (x.kick z) ∈ markedAlgebra w F := by
        rw [← w.extend]
        exact mark_mem_of_limit w ha hlim
      exact (adjoint_commute_left (x.kick z) U (hk U hU)).symm
  · rw [supportedLabels_eq_marked w P, markedAlgebra_range, markedAlgebra_range]
    apply commute_star_generators
    rintro f ⟨_, ⟨z, hz, rfl⟩⟩
    exact fixed_mark_commute w (hF f.1 f.2) (amplitude_valid c.quantum z) (hout z hz f.1 f.2)

/-- Vanishing passes from Ward labels to every completed profile in Lebesgue L². -/
theorem marked_pair_zero_of_limit {a : ℕ → Amp} {f g : Amp}
    (h : L2Limit atTop a f) (ha : ∀ n, Amplitude (a n)) (hg : Amplitude g)
    (hz : ∀ n, (pairAmp (a n) g).im = 0) : (pairAmp f g).im = 0 := by
  have hp := pair_tendsto ha (fun _ => hg) h.1 hg
    ((ampLp_tendsto ha h.1).mpr h.2.2) tendsto_const_nhds
  have ht := (Complex.continuous_im.tendsto (pairAmp f g)).comp hp
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hz n).symm)

/-- A lifted variation vanishing on the support of the Ward test has zero
source pairing, with the exact physical volume and both variation entries. -/
theorem sourcePair_eq_zero_of_vanishing (g : Metric4) (J A : Source)
    (h : ∀ p ∈ locus J, A.1 p = 0 ∧ A.2 p = 0) : sourcePair g J A = 0 := by
  unfold sourcePair
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun p => ?_
  have hz : contract (J.1 p) (A.1 p) + J.2 p * A.2 p = 0 := by
    by_cases hp : p ∈ locus J
    · simp [contract, (h p hp).1, (h p hp).2]
    · have hJ₁ : J.1 p = 0 := by
        by_contra hn
        exact hp (Or.inl (subset_closure (show p ∈ Function.support J.1 from hn)))
      have hJ₂ : J.2 p = 0 := by
        by_contra hn
        exact hp (Or.inr (subset_closure (show p ∈ Function.support J.2 from hn)))
      simp [contract, hJ₁, hJ₂]
  simp only [hz, zero_mul, Pi.zero_apply]

section FlatFace

open QG.Canonical QG.Canonical.Null ScalarModel.Null

variable {e : QG.Canonical.Background x} {b C : ℝ} {Harm : Harmonics}
  {D : QG.Canonical.Null.Diamond e b 0}

/-- The same dilation and flat tangent are used on all observed and dual labels. -/
def flatMarkedAmplitude (S : History → Tangent) (L : ℝ) (f : Amp) : Amp :=
  dilate L ((S [(0, 0)]).direct f)

private theorem flatMarkedAmplitude_valid (S : History → Tangent) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) : Amplitude (flatMarkedAmplitude S L f) := by
  obtain ⟨_, h⟩ := (S [(0, 0)]).continuous.1
  exact dilate_valid hL (h f hf).1

private theorem flatMarkedAmplitude_pair_im (S : History → Tangent) {L : ℝ} (hL : 0 < L)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (pairAmp (flatMarkedAmplitude S L f) (flatMarkedAmplitude S L g)).im = (pairAmp f g).im := by
  unfold flatMarkedAmplitude
  rw [dilate_pair hL, (S [(0, 0)]).symplectic f g hf hg]

/-- The geometric suppliers for the flat equator comparison. The interior
uses a compact Ward switch, the exterior uses the common tangent coordinates
and the vanishing of the actual source pairing, and the density clause covers
the entire completed profile domain at this fixed mark. -/
structure FlatWardData (V : QG.Canonical.Null.Inverse Harm D false C)
    (S : History → Tangent) (B : ℝ) : Prop where
  insideSwitch : ∀ z, pairSupport (Metric.ball 0 (c.length * B)) z →
    ∃ J : Source, QG.Canonical.Null.completeIn D J ∧
      flatMarkedAmplitude S (B*c.length/b) (V.f (V.read J)) =ᵐ[volume] amplitude c.hbar z
  outsideCoordinates : ∀ z, pairSupport {r | c.length * B < ‖r‖} z →
    ∃ u : Label, pairSupport {r | b < ‖r‖} u ∧
      flatMarkedAmplitude S (B*c.length/b) (amplitude c.hbar u) =ᵐ[volume] amplitude c.hbar z
  outsideWard : ∀ u, pairSupport {r | b < ‖r‖} u → ∀ J : Source, QG.Canonical.Null.completeIn D J →
    let t := fun a : ℝ => e.flow (energyData c (0 + a • u))
    let h := fun p => deriv (fun a => metricPath c e.lift (t a) p) 0
    let φ := fun p => deriv (fun a => scalarPath (t a) p) 0
    sourcePair D.g J (h, φ) = 0
  completedDensity : ∀ F, completed D.B F →
    ∃ J : ℕ → Source, (∀ n, QG.Canonical.Null.completeIn D (J n)) ∧
      L2Limit atTop (fun n => flatMarkedAmplitude S (B*c.length/b) (V.f (V.read (J n))))
        (flatMarkedAmplitude S (B*c.length/b) (V.f F))

/-- The fixed-mark inclusions in the certified delivery clause, available before pricing. -/
def FlatAccess (w : Field x) (V : QG.Canonical.Null.Inverse Harm D false C)
    (S : History → Tangent) (B : ℝ) : Prop :=
  let M := QG.Canonical.Null.atMark w V S (B*c.length/b) 0 {F | completed D.B F}
  BH.inside x B ⊆ M ∧ M ⊆ commutant (BH.outside x B)

/-- From the geometric Ward suppliers to the exact operator algebras used by storage. -/
theorem flatAccess_of_ward (w : Field x) (V : QG.Canonical.Null.Inverse Harm D false C)
    (S : History → Tangent) {B : ℝ} (hB : 0 < B) (h : FlatWardData V S B) : FlatAccess w V S B := by
  let L := B*c.length/b
  let F : Set Amp := (fun Y => flatMarkedAmplitude S L (V.f Y)) '' {Y | completed D.B Y}
  have hlength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hL : 0 < L := div_pos (mul_pos hB hlength) D.regular.2.2.2.2.1
  have hvalid (Y : Profile) (hY : completed D.B Y) :
      Amplitude (flatMarkedAmplitude S L (V.f Y)) :=
    flatMarkedAmplitude_valid S hL (V.norm Y hY).1
  have hread (J : Source) (hJ : QG.Canonical.Null.completeIn D J) : completed D.B (V.read J) :=
    (V.trace J hJ).1.1
  have hext (z : Label) (hz : pairSupport {r | c.length * B < ‖r‖} z)
      (J : Source) (hJ : QG.Canonical.Null.completeIn D J) :
      (pairAmp (flatMarkedAmplitude S L (V.f (V.read J))) (amplitude c.hbar z)).im = 0 := by
    obtain ⟨u, hu, he⟩ := h.outsideCoordinates z hz
    have hd := (V.trace J hJ).2.2 u
    have hz' := h.outsideWard u hu J hJ
    have ha : (pairAmp (amplitude c.hbar u) (V.f (V.read J))).im = 0 := by
      have hm : 2 * c.hbar * (pairAmp (amplitude c.hbar u) (V.f (V.read J))).im = 0 :=
        hd.symm.trans hz'
      exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero two_ne_zero c.quantum.ne')
    have hb : (pairAmp (V.f (V.read J)) (amplitude c.hbar u)).im = 0 := by
      rw [← pair_conj, Complex.conj_im, ha, neg_zero]
    rw [← realFrame_pair_congr EventuallyEq.rfl he]
    exact (flatMarkedAmplitude_pair_im S hL (V.norm _ (hread J hJ)).1
      (amplitude_valid c.quantum u)).trans hb
  have hmark : markedAlgebra w F = QG.Canonical.Null.atMark w V S L 0 {Y | completed D.B Y} := by
    unfold markedAlgebra QG.Canonical.Null.atMark F
    rw [Set.image_image]
    rfl
  unfold FlatAccess
  rw [← hmark]
  have hs := markedAlgebra_sandwich w F (Metric.ball 0 (c.length * B))
    {r | c.length * B < ‖r‖}
  refine hs (by rintro _ ⟨Y, hY, rfl⟩; exact hvalid Y hY) ?_ ?_
  · intro z hz
    obtain ⟨J, hJ, he⟩ := h.insideSwitch z hz
    let f := flatMarkedAmplitude S L (V.f (V.read J))
    have hf := hvalid (V.read J) (hread J hJ)
    have hz' := amplitude_valid c.quantum z
    refine ⟨fun _ => f, fun _ => ⟨V.read J, hread J hJ, rfl⟩, amplitude_limit hz' (fun _ => hf) ?_⟩
    rw [ampLp_congr hf hz' he]
    exact tendsto_const_nhds
  · rintro z hz _ ⟨Y, hY, rfl⟩
    obtain ⟨J, hJ, hlim⟩ := h.completedDensity Y hY
    exact marked_pair_zero_of_limit hlim (fun n => hvalid _ (hread _ (hJ n)))
      (amplitude_valid c.quantum z) (fun n => hext z hz (J n) (hJ n))

/-- Restrict the full completed profile space to a closed affine band. -/
def compactFaceBand (D : QG.Canonical.Null.Diamond e b 0) (lo hi : ℝ) : Set Profile :=
  {F | completed D.B F ∧ ∀ j, tsupport (F j) ⊆ Set.Icc lo hi}

/-- The closed band lies in the open face and its marked algebra is contained
in the full marked algebra, including the commutation conclusion for storage. -/
theorem compact_band_access (w : Field x) (V : QG.Canonical.Null.Inverse Harm D false C)
    (S : History → Tangent) {B lo hi : ℝ} (hlo : 0 < lo) (hhi : hi < D.B)
    (h : FlatAccess w V S B) :
    IsCompact (Set.Icc lo hi) ∧ Set.Icc lo hi ⊆ Set.Ioo 0 D.B ∧
      QG.Canonical.Null.atMark w V S (B*c.length/b) 0 (compactFaceBand D lo hi) ⊆ commutant (BH.outside x B) := by
  refine ⟨isCompact_Icc, (fun _ r => ⟨hlo.trans_le r.1, r.2.trans_lt hhi⟩), ?_⟩
  have hsub : compactFaceBand D lo hi ⊆ {F | completed D.B F} := fun _ hF => hF.1
  exact (generated_mono (Set.image_mono hsub)).trans h.2

end FlatFace

private theorem integral_eq_at_right_of_zero {Y : ℝ → ℝ} {r t : ℝ} (hY : Continuous Y)
    (hs : ∀ y ≥ r, Y y = 0) (ht : r ≤ t) :
    (∫ y in (0:ℝ)..t, Y y) = ∫ y in (0:ℝ)..r, Y y := by
  have hi : ∫ y in r..t, Y y = 0 := by
    apply intervalIntegral.integral_zero_ae
    refine Eventually.of_forall fun y hy => hs y ?_
    rw [Set.uIoc_of_le ht] at hy
    exact hy.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hY.intervalIntegrable 0 r)
    (hY.intervalIntegrable r t), hi, add_zero]

/-- The Volterra primitive retains its exact reciprocal tail beyond the band. -/
theorem tensorT_exterior {Y : ℝ → ℝ} {r t : ℝ} (hY : Continuous Y)
    (hs : ∀ y ≥ r, Y y = 0) (ht : r ≤ t) :
    ScalarModel.Null.tensorT Y t = -(2 / t) * ∫ y in (0:ℝ)..r, Y y := by
  rw [ScalarModel.Null.tensorT, hs t ht, integral_eq_at_right_of_zero hY hs ht, zero_sub, neg_mul]

/-- The weighted integral runs to infinity and includes the entire reciprocal tail. -/
theorem tensorT_weighted_integral {Y : ℝ → ℝ} {r t : ℝ} (hY : Continuous Y)
    (hs : ∀ y ≥ r, Y y = 0) (ht : 0 < t) :
    (∫ s in Set.Ioi t, ScalarModel.Null.tensorT Y s / s^2) = -(∫ s in (0:ℝ)..t, Y s) / t^2 := by
  let P := fun s : ℝ => ∫ y in (0:ℝ)..s, Y y
  have hP (s : ℝ) : HasDerivAt P (Y s) s :=
    intervalIntegral.integral_hasDerivAt_right (hY.intervalIntegrable 0 s)
      (hY.stronglyMeasurableAtFilter volume (𝓝 s)) hY.continuousAt
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt (fun a => P a / a^2)
      (ScalarModel.Null.tensorT Y s / s^2) s := by
    convert (hP s).div ((hasDerivAt_id s).pow 2) (pow_ne_zero 2 hs.ne') using 1
    · rfl
    · unfold ScalarModel.Null.tensorT
      simp only [Pi.pow_apply, id_eq, P]
      field_simp [hs.ne']
      ring
  let a := max t r
  have ha : 0 < a := ht.trans_le (le_max_left _ _)
  have hIcc : IntegrableOn (fun s => ScalarModel.Null.tensorT Y s / s^2) (Set.Icc t a) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    have hc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
    have hne : ∀ s ∈ Set.Icc t a, s ≠ 0 := fun s hs => (ht.trans_le hs.1).ne'
    unfold ScalarModel.Null.tensorT
    exact (hY.continuousOn.sub ((continuousOn_const.div continuousOn_id hne).mul
      hc.continuousOn)).div (continuousOn_id.pow 2) (fun s hs => pow_ne_zero 2 (hne s hs))
  have hIoi : IntegrableOn (fun s => ScalarModel.Null.tensorT Y s / s^2) (Set.Ioi a) := by
    let M := -(2 : ℝ) * P r
    have hpow : IntegrableOn (fun s : ℝ => M * s ^ (-3 : ℝ)) (Set.Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) ha).const_mul M
    refine hpow.congr_fun (fun s hs' => ?_) measurableSet_Ioi
    have hs₀ : 0 < s := ha.trans hs'
    change M * s ^ (-3 : ℝ) = ScalarModel.Null.tensorT Y s / s^2
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs₀.le, Real.rpow_natCast,
      tensorT_exterior hY hs ((le_max_right t r).trans hs'.le)]
    dsimp [M, P]
    field_simp [hs₀.ne']
  have hi : IntegrableOn (fun s => ScalarModel.Null.tensorT Y s / s^2) (Set.Ioi t) := by
    apply (hIcc.union hIoi).mono_set
    intro s hs
    by_cases hsa : s ≤ a
    · exact Or.inl ⟨hs.le, hsa⟩
    · exact Or.inr (lt_of_not_ge hsa)
  have hLim : Tendsto (fun s => P s / s^2) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (P r)
    simp only [zero_pow two_ne_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop r] with s hsr
    change P r * s⁻¹ ^ 2 = P s / s^2
    rw [show P s = P r from integral_eq_at_right_of_zero hY hs hsr, div_eq_mul_inv, inv_pow]
  simpa only [zero_sub, neg_div] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun s hs => hD s (ht.trans_le hs)) hi hLim

/-- Both tensor multiplets recover the strain with the full exterior integral.
The scalar multiplet uses the identity. -/
theorem strain_transformShape (Y : ScalarModel.Null.Profile) {r t : ℝ} (ht : 0 < t)
    (hy : ∀ j, Continuous (Y j)) (hs : ∀ j y, r ≤ y → Y j y = 0) (j : ScalarModel.Null.ModeIndex) :
    ScalarModel.Null.strain (ScalarModel.Null.transformShape Y) j t = Y j t := by
  by_cases h : j.type = .scalar
  · simp [ScalarModel.Null.strain, ScalarModel.Null.transformShape, h]
  · simp only [ScalarModel.Null.strain, ScalarModel.Null.transformShape, ite_eq_right h]
    rw [tensorT_weighted_integral (hy j) (hs j) ht, ScalarModel.Null.tensorT]
    field_simp [ht.ne']
    ring

/-- A compact interior shape band is recovered through the full primitive. -/
theorem strain_transformShape_of_band {Y : ScalarModel.Null.Profile} {lo hi t : ℝ}
    (hY : ScalarModel.Null.smoothList Y (Set.Ioo lo hi)) (ht : 0 < t) (j : ScalarModel.Null.ModeIndex) :
    ScalarModel.Null.strain (ScalarModel.Null.transformShape Y) j t = Y j t := by
  obtain ⟨K, _, hK, hs⟩ := hY.1
  apply strain_transformShape Y ht (fun i => (hY.2.1 i 0).continuous) (r := hi) _ j
  intro i y hy
  by_contra hn
  have he := hK (hs i (subset_closure (show y ∈ Function.support (Y i) from hn)))
  exact (not_lt_of_ge hy) he.2

end QG.Scalar.Laboratory
