import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedDepths
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction

/-! Separate the actual placed waves by reading their coloured shapes in
the ordered samples of occupied symmetric Fock sectors. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalAdmittedColours

open PhysicalPolygonRead (IsOccupied OrderedEq OrderedCoordinates orderedWave ordered_sampling
  chart_factor_pos chart_push_ae chart_pull_ae orderedMomentumEq_of_rows)
open private ae_eq_prod_of_slices splitCoordinates splitCoordinates_qmp insert_splitCoordinates
  occupied_orderedCover from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction

variable {c : Constants} {x : Realized c} {s : ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

private def OrderedProductsZero (u v : x.H.E) : Prop :=
  ∀ odd, ∀ᵐ p ∂(momenta odd).restrict (A.momenta '' A.domain odd),
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
      orderedWave odd n u p k σ τ * orderedWave odd n v p k σ τ = 0

private theorem orderedProduct_on_shell {u v : x.H.E} (h : OrderedProductsZero (A := A) u v)
    (odd : Bool) (n : ℕ) : ∀ᵐ k : Shell (16 + scalarCount odd + n) ∂volume,
    (splitCoordinates c odd n k).1 ∈ A.momenta '' A.domain odd →
    ∀ (σ : Spins n) (τ : Fin 16 → Axis × Axis),
      x.F.wave _ u k (insertSpins odd τ σ) * x.F.wave _ v k (insertSpins odd τ σ) = 0 := by
  let : SFinite (momenta odd) := by
    cases odd
    · change SFinite ((volume : Measure (Shell 16)).prod (Measure.dirac (0 : Space3)))
      infer_instance
    · change SFinite ((volume : Measure (Shell 16)).prod (volume : Measure Space3))
      infer_instance
  let t := A.momenta '' A.domain odd
  let m := (momenta odd).restrict t
  have prod (σ : Spins n) (τ : Fin 16 → Axis × Axis) :
      ∀ᵐ p : CarrierMomenta × Shell n ∂m.prod volume,
        orderedWave odd n u p.1 p.2 σ τ * orderedWave odd n v p.1 p.2 σ τ = 0 := by
    have sample := ordered_sampling c odd n t
    apply ae_eq_prod_of_slices
    · exact (((x.F.valid _ u).1 (insertSpins odd τ σ)).aemeasurable.comp_quasiMeasurePreserving
        sample).mul (((x.F.valid _ v).1 (insertSpins odd τ σ)).aemeasurable.comp_quasiMeasurePreserving sample)
    · exact aemeasurable_const
    · exact (h odd).mono fun p hp => (hp n).mono fun k hk => hk σ τ
  have all : ∀ᵐ p : CarrierMomenta × Shell n ∂m.prod volume, ∀ σ τ,
      orderedWave odd n u p.1 p.2 σ τ * orderedWave odd n v p.1 p.2 σ τ = 0 :=
    ae_all_iff.mpr fun σ => ae_all_iff.mpr fun τ => prod σ τ
  change ∀ᵐ _ ∂((momenta odd).restrict t).prod volume, _ at all
  rw [Measure.restrict_prod_eq_prod_univ] at all
  have full := (ae_restrict_iff' ((A.measurable odd).1.prod MeasurableSet.univ)).mp all
  filter_upwards [(splitCoordinates_qmp c odd n).ae full] with k hk hm σ τ
  simpa only [orderedWave, insert_splitCoordinates] using
    hk (show splitCoordinates c odd n k ∈ t ×ˢ (univ : Set (Shell n)) from ⟨hm, trivial⟩) σ τ

private theorem waveProductsZero {u v : x.H.E} (hu : IsOccupied A u)
    (h : OrderedProductsZero (A := A) u v) (N : ℕ) :
    ∀ᵐ k : Shell N ∂volume, ∀ σ, x.F.wave N u k σ = 0 ∨ x.F.wave N v k σ = 0 := by
  have sample : ∀ᵐ k : Shell N ∂volume,
      ∀ (odd : Bool) (n : ℕ) (hN : 16 + scalarCount odd + n = N) (π : Equiv.Perm (Fin N)),
        (splitCoordinates c odd n ((k ∘ π) ∘ Fin.cast hN)).1 ∈ A.momenta '' A.domain odd →
        ∀ (σ : Spins n) (τ : Fin 16 → Axis × Axis),
          x.F.wave _ u ((k ∘ π) ∘ Fin.cast hN) (insertSpins odd τ σ) *
            x.F.wave _ v ((k ∘ π) ∘ Fin.cast hN) (insertSpins odd τ σ) = 0 := by
    apply ae_all_iff.mpr
    intro odd
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro hN
    subst N
    apply ae_all_iff.mpr
    intro π
    exact (Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (orderedProduct_on_shell h odd n)
  have symm (w : x.H.E) :
      ∀ᵐ k : Shell N ∂volume, ∀ (π : Equiv.Perm (Fin N)) σ,
        x.F.wave N w (k ∘ π) (σ ∘ π) = x.F.wave N w k σ :=
    ae_all_iff.mpr fun π => (x.F.valid N w).2.1 π
  filter_upwards [hu N, sample, symm u, symm v] with k hk hw hsu hsv
  intro σ
  by_cases hz : x.F.wave N u k σ = 0
  · exact Or.inl hz
  · obtain ⟨odd, n, hN, π, hm, j, τ, hspin⟩ := occupied_orderedCover A (hk σ hz)
    subst N
    change σ ∘ π = insertSpins odd τ j at hspin
    have result := hw odd n rfl π hm j τ
    change x.F.wave _ u (k ∘ π) (insertSpins odd τ j) *
      x.F.wave _ v (k ∘ π) (insertSpins odd τ j) = 0 at result
    rw [← hspin, hsu π σ, hsv π σ] at result
    exact Or.inr ((mul_eq_zero.mp result).resolve_left hz)

/-- Ordered pointwise separation implies orthogonality of the actual
occupied symmetric waves. The physical norm uses all particle sectors. -/
theorem inner_eq_zero_of_ordered_rows {u v : x.H.E} (hu : IsOccupied A u)
    (h : ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        orderedWave odd n u (A.momenta a) k σ τ * orderedWave odd n v (A.momenta a) k σ τ = 0) :
    ⟪u, v⟫_ℂ = 0 := by
  have hm : OrderedProductsZero (A := A) u v := by
    intro odd
    have hp' := chart_push_ae A (h odd)
    filter_upwards [hp', ae_restrict_mem (A.measurable odd).1] with p hp hpMem
    have hr : A.momenta (A.read odd p) = p := A.rightInverse odd hpMem
    simpa only [hr] using hp
  apply (x.F.inner u v).unique
  suffices hz : ∀ n, sectorInner (x.F.wave n u) (x.F.wave n v) = 0 by
    simpa only [hz] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  intro n
  unfold sectorInner
  apply integral_eq_zero_of_ae
  filter_upwards [waveProductsZero hu hm n] with k hk
  apply Finset.sum_eq_zero
  intro σ _
  rcases hk σ with hu | hv
  · simp [hu]
  · simp [hv]

/-- The zero on a colour-disjoint row gives a zero of the unweighted
ordered Fock coefficient, since the genuine half-density is positive. -/
theorem placed_inner_eq_zero {f g : ℝ → Shape41 → ℂ} {F G : Mat3 × Space3 → x.H.E}
    {u v : x.H.E} (hu : EmissionSpace.Placed x A f F u) (hv : EmissionSpace.Placed x A g G v)
    (h : ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → f a.energy a.shape = 0 ∨ g a.energy a.shape = 0) :
    ⟪u, v⟫_ℂ = 0 := by
  apply inner_eq_zero_of_ordered_rows hu.1
  intro odd
  filter_upwards [hu.2 odd, hv.2 odd, h odd] with a ha hb hz hd
  intro n
  filter_upwards [ha hd n, hb hd n] with k hk hl σ τ
  have nonzero := (chart_factor_pos (c := c) A hd n).ne'
  specialize hk σ τ
  specialize hl σ τ
  unfold orderedWave
  rcases hz hd with hzero | hzero
  · rw [hzero, zero_mul, smul_zero] at hk
    rw [(smul_eq_zero.mp hk).resolve_left nonzero, zero_mul]
  · rw [hzero, zero_mul, smul_zero] at hl
    rw [(smul_eq_zero.mp hl).resolve_left nonzero, mul_zero]

private theorem baseEnergyShape_qmp (odd : Bool) :
    Measure.QuasiMeasurePreserving (fun a : Row => (a.energy, a.shape)) (rows μ odd) (volume.prod volume) := by
  let : SFinite (scalarMeasure odd) := by cases odd <;> unfold scalarMeasure <;> simp <;> infer_instance
  have hζ := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Shape41)) (ν := scalarMeasure odd)
  have hp := QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume : Measure ℝ)).quasiMeasurePreserving hζ
  exact hp.comp (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)

variable {b : Radius} {p : Packed s} {price : Body.Calibration b} {initial : ℕ} {τ C : ℝ}
  {d : Mesh s} {M : Shapes A p} {IZ : Iso x.H x.H} (D : EmissionSpace.Copies price initial τ C d M IZ)

/-- The radial profile expansion with a joint exceptional set in
energy and shape. These are the two coordinates read by the row map. -/
def JointRadialRead (k : ℕ) (z : ScalarModel.BH.IdleLaw.Slot) (f : ℝ → Shape41 → ℂ) : Prop :=
  ∃ forward reverse : PartnerFrame.Signs × Fin p.n → ℂ,
    ∀ᵐ q : ℝ × Shape41 ∂(volume.prod volume),
      f q.1 q.2 = ∑ i, forward i * EmissionSpace.signed (D.shapes k) d z i.1 i.2 false q.1 q.2 +
        ∑ i, reverse i * EmissionSpace.signed (D.shapes k) d z i.1 i.2 true q.1 q.2

theorem colour_zero {k : ℕ} {z : ScalarModel.BH.IdleLaw.Slot} {f : ℝ → Shape41 → ℂ} (h : JointRadialRead D k z f) :
    ∀ odd, ∀ᵐ a ∂rows μ odd, a.shape ∉ D.colours k → f a.energy a.shape = 0 := by
  obtain ⟨fwd, rev, h⟩ := h
  intro odd
  filter_upwards [(baseEnergyShape_qmp (μ := μ) odd).ae h] with a ha hnot
  have zero (i : PartnerFrame.Signs × Fin p.n) (r : Bool) :
      EmissionSpace.signed (D.shapes k) d z i.1 i.2 r a.energy a.shape = 0 :=
    not_ne_iff.mp fun hn => hnot (D.support k z i.1 i.2 r a.energy a.shape hn)
  simp only [ha, zero, mul_zero, Finset.sum_const_zero, add_zero]

/-- Different depths of the same copy family are physically orthogonal
when the two literal tensor reads carry their joint radial expansions. -/
theorem cross_depth {k l : ℕ} (hkl : k ≠ l) {z z' : ScalarModel.BH.IdleLaw.Slot} {f g : ℝ → Shape41 → ℂ}
    {F G : Mat3 × Space3 → x.H.E} {u v : x.H.E}
    (hu : EmissionSpace.Placed x A f F u) (hv : EmissionSpace.Placed x A g G v)
    (hf : JointRadialRead D k z f) (hg : JointRadialRead D l z' g) : ⟪u, v⟫_ℂ = 0 := by
  apply placed_inner_eq_zero hu hv
  intro odd
  filter_upwards [colour_zero D hf odd, colour_zero D hg odd] with a ha hb _
  by_cases hm : a.shape ∈ D.colours k
  · exact Or.inr (hb fun hn => Set.disjoint_left.mp (D.disjoint hkl) hm hn)
  · exact Or.inl (ha hm)

private theorem row_ae_of_slices {Q : Row → Prop} (odd : Bool)
    (hQ : MeasurableSet {a | Q a})
    (h : ∀ᵐ (g : Mat3) ∂μ, ∀ᵐ (p : Space3) ∂volume, ∀ᵐ (e : ℝ) ∂volume,
      ∀ᵐ (y : Shape41) ∂volume, ∀ᵐ z ∂scalarMeasure odd, Q (g,p,e,y,z)) :
    ∀ᵐ a ∂rows μ odd, Q a := by
  let : SFinite (scalarMeasure odd) := by cases odd <;> unfold scalarMeasure <;> simp <;> infer_instance
  apply (Measure.ae_prod_iff_ae_ae hQ).mpr
  filter_upwards [h] with g hg
  have mg := measurable_prodMk_left hQ (x := g)
  apply (Measure.ae_prod_iff_ae_ae mg).mpr
  filter_upwards [hg] with p hp
  have mp := measurable_prodMk_left mg (x := p)
  apply (Measure.ae_prod_iff_ae_ae mp).mpr
  filter_upwards [hp] with e he
  apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left mp (x := e))).mpr
  exact he

private theorem row_ae_of_radial_slices {Q : Row → Prop} {R : ℝ → Shape41 → Prop} (odd : Bool)
    (hQ : MeasurableSet {a | Q a})
    (hR : ∀ᵐ e ∂volume, ∀ᵐ y ∂volume, R e y)
    (h : ∀ᵐ a ∂rows μ odd, R a.energy a.shape → Q a) :
    ∀ᵐ a ∂rows μ odd, Q a := by
  let : SFinite (scalarMeasure odd) := by cases odd <;> unfold scalarMeasure <;> simp <;> infer_instance
  apply row_ae_of_slices odd hQ
  have ha := Measure.ae_ae_of_ae_prod h
  filter_upwards [ha] with g hg
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with p hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp, hR] with e he hr
  filter_upwards [Measure.ae_ae_of_ae_prod he, hr] with y hy hyr
  exact hy.mono fun z hz => hz hyr

/-!
The radial range gives successive almost-everywhere statements in energy and
shape. Ordered waves have measurable representatives, so one can apply those
statements to equality of the physical coefficients without assuming joint
measurability of an arbitrary representative of the radial profile.
-/
private theorem orderedEq_of_radial_slices (C : OrderedCoordinates (c := c) (x := x) A)
    {R : ℝ → Shape41 → Prop} {u v : x.H.E} (hR : ∀ᵐ e ∂volume, ∀ᵐ y ∂volume, R e y)
    (h : ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → R a.energy a.shape →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        orderedWave odd n u (A.momenta a) k σ τ = orderedWave odd n v (A.momenta a) k σ τ) :
    OrderedEq A u v := by
  intro odd
  have fixed (n : ℕ) (σ : Spins n) (τ : Fin 16 → Axis × Axis) :
      ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → ∀ᵐ k : Shell n ∂volume,
        orderedWave odd n u (A.momenta a) k σ τ = orderedWave odd n v (A.momenta a) k σ τ := by
    let t := A.momenta '' A.domain odd
    let m := (momenta odd).restrict t
    let w : CarrierMomenta × Shell n → ℂ := fun q =>
      orderedWave odd n u q.1 q.2 σ τ - orderedWave odd n v q.1 q.2 σ τ
    have hm : AEMeasurable w (m.prod volume) :=
      (((x.F.valid _ u).1 (insertSpins odd τ σ)).aemeasurable.comp_quasiMeasurePreserving
        (ordered_sampling c odd n t)).sub
      (((x.F.valid _ v).1 (insertSpins odd τ σ)).aemeasurable.comp_quasiMeasurePreserving
        (ordered_sampling c odd n t))
    let W (a : Row × Shell n) := hm.mk w (A.momenta a.1, a.2)
    have hW : Measurable W := hm.measurable_mk.comp
      (((A.measurable odd).2.2.comp measurable_fst).prodMk measurable_snd)
    have hrep : ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → ∀ᵐ k : Shell n ∂volume,
        w (A.momenta a,k) = W (a,k) :=
      chart_pull_ae A (C.jacobianMeasurable odd) (Measure.ae_ae_of_ae_prod hm.ae_eq_mk)
    have hzero : MeasurableSet {a : Row | a ∈ A.domain odd → ∀ᵐ k : Shell n ∂volume, W (a,k) = 0} := by
      have hz : MeasurableSet {q : Row × Shell n | W q ≠ 0} :=
        (measurableSet_eq_fun hW measurable_const).compl
      have heq : {a : Row | a ∈ A.domain odd → ∀ᵐ k : Shell n ∂volume, W (a,k) = 0} =
          (A.domain odd)ᶜ ∪ {a | (volume : Measure (Shell n)) (Prod.mk a ⁻¹' {q | W q ≠ 0}) = 0} := by
        ext a
        change (a ∈ A.domain odd → ∀ᵐ k : Shell n ∂volume, W (a,k) = 0) ↔
          a ∉ A.domain odd ∨ (volume : Measure (Shell n)) (Prod.mk a ⁻¹' {q | W q ≠ 0}) = 0
        rw [ae_iff]
        exact imp_iff_not_or
      rw [heq]
      exact (A.measurableDomain odd).compl.union
        (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := (volume : Measure (Shell n))) hz)
          measurable_const)
    have hz := row_ae_of_radial_slices odd hzero hR (by
      filter_upwards [h odd, hrep] with a ha hb hr hd
      filter_upwards [ha hd hr n, hb hd] with k hk hrep
      exact hrep.symm.trans (sub_eq_zero.mpr (hk σ τ)))
    filter_upwards [hz, hrep] with a ha hb hd
    filter_upwards [ha hd, hb hd] with k hk hrep
    exact sub_eq_zero.mp (hrep.trans hk)
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun σ => ae_all_iff.mpr fun τ => fixed n σ τ]
    with a ha hd n
  exact ae_all_iff.mpr fun σ => ae_all_iff.mpr fun τ => ha n σ τ hd

open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

private theorem placed_sum (C : OrderedCoordinates (c := c) (x := x) A) {ι : Type}
    (I : Finset ι) (w : ι → ℂ) {f : ι → ℝ → Shape41 → ℂ} {F : Mat3 × Space3 → x.H.E}
    {v : ι → x.H.E} (h : ∀ i ∈ I, EmissionSpace.Placed x A (f i) F (v i)) :
    EmissionSpace.Placed x A (fun e y => ∑ i ∈ I, w i * f i e y) F (∑ i ∈ I, w i • v i) := by
  have hs (n : ℕ) : ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (∑ i ∈ I, w i • v i) k σ = ∑ i ∈ I, w i * x.F.wave n (v i) k σ := by
    filter_upwards [QG.Scalar.Fields.wave_sum (sectors x) I (fun i => w i • v i) n,
      (Finset.eventually_all I).mpr fun i _ => (sectors x).wave_smul n (w i) (v i)] with k hk hw σ
    change x.F.wave n _ k = _ at hk
    rw [hk]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => congrFun (hw i hi) σ
  constructor
  · intro n
    filter_upwards [hs n, (Finset.eventually_all I).mpr fun i hi => (h i hi).1 n]
      with k hk hu σ hne
    rw [hk] at hne
    obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hu i hi σ (right_ne_zero_of_mul hterm)
  · intro odd
    have hl (n : ℕ) : ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        orderedWave odd n (∑ i ∈ I, w i • v i) (A.momenta a) k σ τ =
          ∑ i ∈ I, w i * orderedWave odd n (v i) (A.momenta a) k σ τ := by
      have hprod := (ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
        (hs (16 + scalarCount odd + n))
      exact chart_pull_ae A (C.jacobianMeasurable odd)
        ((Measure.ae_ae_of_ae_prod hprod).mono fun p hp => hp.mono fun k hk σ τ => hk (insertSpins odd τ σ))
    filter_upwards [(Finset.eventually_all I).mpr fun i hi => (h i hi).2 odd, ae_all_iff.mpr hl]
      with a ha hb hd n
    filter_upwards [(Finset.eventually_all I).mpr fun i hi => ha i hi hd n, hb n hd]
      with k hk hw σ τ
    change A.factor c odd n a • orderedWave odd n (∑ i ∈ I, w i • v i) (A.momenta a) k σ τ = _
    rw [hw σ τ, Finset.smul_sum, Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := hk i hi σ τ
    change A.factor c odd n a • orderedWave odd n (v i) (A.momenta a) k σ τ = _ at hi'
    calc
      _ = w i • (A.factor c odd n a • orderedWave odd n (v i) (A.momenta a) k σ τ) :=
        smul_comm _ _ _
      _ = _ := by rw [hi']; simp only [smul_eq_mul, Complex.real_smul]; ring

private theorem placed_eq_of_radial_slices (C : OrderedCoordinates (c := c) (x := x) A)
    {f g : ℝ → Shape41 → ℂ} {F : Mat3 × Space3 → x.H.E} {u v : x.H.E}
    (hu : EmissionSpace.Placed x A f F u) (hv : EmissionSpace.Placed x A g F v)
    (h : ∀ᵐ e ∂volume, ∀ᵐ y ∂volume, f e y = g e y) : u = v := by
  apply C.determines u v hu.1 hv.1
  apply orderedMomentumEq_of_rows
  apply orderedEq_of_radial_slices C h
  intro odd
  filter_upwards [hu.2 odd, hv.2 odd] with a ha hb hd hr n
  filter_upwards [ha hd n, hb hd n] with k hk hl σ τ
  apply (smul_right_injective (M := ℂ) (chart_factor_pos (c := c) A hd n).ne')
  dsimp only [orderedWave]
  rw [hk σ τ, hl σ τ, hr]

private theorem placed_unique (C : OrderedCoordinates (c := c) (x := x) A)
    {f : ℝ → Shape41 → ℂ} {F : Mat3 × Space3 → x.H.E} {u v : x.H.E}
    (hu : EmissionSpace.Placed x A f F u) (hv : EmissionSpace.Placed x A f F v) : u = v :=
  placed_eq_of_radial_slices C hu hv (Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl)

section Copy

omit D in
private abbrev SignedIndex (p : Packed s) := PartnerFrame.Signs × Fin p.n

/-- The placed elementary signed slots with every allowed residual field. -/
def elementary (k : ℕ) : Set x.H.E :=
  {v | ∃ F, EmissionSpace.Residual x price s μ initial d.partner τ C F ∧
    ∃ (z : ScalarModel.BH.IdleLaw.Slot) (i : SignedIndex p) (rev : Bool),
      EmissionSpace.Placed x A (EmissionSpace.signed (D.shapes k) d z i.1 i.2 rev) F v}

private theorem elementary_mem_generators (k : ℕ) : elementary D k ⊆ D.generators k := by
  rintro u ⟨F, hF, z, i, rev, hu⟩
  refine ⟨F, hF, z, _, ?_, hu⟩
  let coeff (j : SignedIndex p) : ℂ := if j = i then 1 else 0
  have single (w : SignedIndex p → ℂ) : ∑ j, coeff j * w j = w i := by
    rw [Finset.sum_eq_single i]
    · simp [coeff]
    · intro j _ hj
      simp [coeff, hj]
    · simp
  cases rev
  · refine ⟨coeff, 0, Eventually.of_forall fun e => Eventually.of_forall fun y => ?_⟩
    simpa [EmissionSpace.signed] using (single (fun j => EmissionRadial.slotWave (D.shapes k) d z j.1 j.2 e y)).symm
  · refine ⟨0, coeff, Eventually.of_forall fun e => Eventually.of_forall fun y => ?_⟩
    simpa [EmissionSpace.signed] using (single (fun j => A.timeReverse
      (EmissionRadial.slotWave (D.shapes k) d z j.1 j.2 e) y)).symm

private theorem generator_expansion (chart : OrderedCoordinates (c := c) (x := x) A)
    {k : ℕ} {u : x.H.E} (hu : u ∈ D.generators k) :
    u ∈ Submodule.span ℂ (elementary D k) ∧
      ∃ z f F, JointRadialRead D k z f ∧ EmissionSpace.Placed x A f F u := by
  obtain ⟨F, hF, z, f, ⟨fwd, rev, hf⟩, hp⟩ := hu
  let I := SignedIndex p ⊕ SignedIndex p
  let w : I → ℂ := Sum.elim fwd rev
  let K : I → ℝ → Shape41 → ℂ := Sum.elim
    (fun i => EmissionSpace.signed (D.shapes k) d z i.1 i.2 false)
    (fun i => EmissionSpace.signed (D.shapes k) d z i.1 i.2 true)
  have exists_term (i : I) : ∃ v, EmissionSpace.Placed x A (K i) F v := by
    cases i with
    | inl i => exact D.complete F hF k z i.1 i.2 false
    | inr i => exact D.complete F hF k z i.1 i.2 true
  choose v hv using exists_term
  let u' := ∑ i, w i • v i
  let g (e : ℝ) (y : Shape41) := ∑ i, w i * K i e y
  have g_eq (e : ℝ) (y : Shape41) : g e y =
      (∑ i, fwd i * EmissionSpace.signed (D.shapes k) d z i.1 i.2 false e y) +
        ∑ i, rev i * EmissionSpace.signed (D.shapes k) d z i.1 i.2 true e y := by
    change (∑ i : SignedIndex p ⊕ SignedIndex p, w i * K i e y) = _
    rw [Fintype.sum_sum_type]
    rfl
  have placed : EmissionSpace.Placed x A g F u' := placed_sum chart Finset.univ w (fun i _ => hv i)
  have equal : u = u' := placed_eq_of_radial_slices chart hp placed (by
    filter_upwards [hf] with e he
    filter_upwards [he] with y hy
    simpa only [g_eq, EmissionSpace.signed, Bool.false_eq_true, ite_false, ite_true] using hy)
  rw [equal]
  refine ⟨?_, z, g, F, ⟨fwd, rev, Eventually.of_forall fun q => g_eq q.1 q.2⟩, placed⟩
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  cases i with
  | inl i => exact ⟨F, hF, z, i, false, hv (Sum.inl i)⟩
  | inr i => exact ⟨F, hF, z, i, true, hv (Sum.inr i)⟩

/-- The original generator span is already the span of genuine signed slots.
The allowed residual field is unchanged in each term of the expansion. -/
theorem span_eq_elementary (chart : OrderedCoordinates (c := c) (x := x) A) (k : ℕ) :
    Submodule.span ℂ (D.generators k) = Submodule.span ℂ (elementary D k) :=
  le_antisymm (Submodule.span_le.mpr fun _ hu => (generator_expansion D chart hu).1)
    (Submodule.span_mono (elementary_mem_generators D k))

/-- The very same readable shift exhausts the next elementary slot set. -/
theorem elementary_image (chart : OrderedCoordinates (c := c) (x := x) A) (k : ℕ) :
    IZ '' elementary D k = elementary D (k + 1) := by
  ext u
  constructor
  · rintro ⟨v, ⟨F, hF, z, i, rev, hv⟩, rfl⟩
    exact ⟨F, hF, z, i, rev, D.step F hF k z i.1 i.2 rev v hv⟩
  · rintro ⟨F, hF, z, i, rev, hu⟩
    obtain ⟨v, hv⟩ := D.complete F hF k z i.1 i.2 rev
    exact ⟨v, ⟨F, hF, z, i, rev, hv⟩,
      placed_unique chart (D.step F hF k z i.1 i.2 rev v hv) hu⟩

/-- All the actual generators of two depths of one copy family are orthogonal. -/
theorem generators_cross_depth (chart : OrderedCoordinates (c := c) (x := x) A)
    {k l : ℕ} (hkl : k ≠ l) {u v : x.H.E} (hu : u ∈ D.generators k) (hv : v ∈ D.generators l) :
    ⟪u,v⟫_ℂ = 0 := by
  obtain ⟨_, z, f, F, hf, hp⟩ := generator_expansion D chart hu
  obtain ⟨_, z', g, G, hg, hq⟩ := generator_expansion D chart hv
  exact cross_depth D hkl hp hq hf hg

end Copy

section Dyads

open QG.Canonical.BH.IdleLaw (Live Table Feed)
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted

variable {fac : Factors x} {field : Field x} {J : ℝ} {bar : Barrier}
  {B : QG.Canonical.BH.System field fac J bar} {price : Body.Calibration b}
  {T : Table B} {feed : ∀ q : Live B, Feed price (T.atKey q)}
  (copies : ∀ q : Live B, EmissionSpace.Copies price (T.atKey q).initial
    (feed q).bodies.τ (feed q).bodies.C (T.atKey q).d (T.atKey q).polygonShapes IZ)
  (chart : ∀ q : Live B, OrderedCoordinates (c := c) (x := x) (T.atKey q).polygonChart)

private def dyadElementary (k j : ℕ) : Set x.H.E :=
  {u | ∃ q : Live B, q.val.1 = j ∧ u ∈ elementary (copies q) k}

include chart

private theorem dyad_span (k j : ℕ) :
    Submodule.span ℂ (PhysicalAdmittedDepths.generators copies k j) =
      Submodule.span ℂ (dyadElementary copies k j) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨q, hq, hu⟩
    have hsubset : elementary (copies q) k ⊆ dyadElementary copies k j :=
      fun _ hv => ⟨q, hq, hv⟩
    apply Submodule.span_mono hsubset
    rw [← span_eq_elementary (copies q) (chart q) k]
    exact Submodule.subset_span hu
  · apply Submodule.span_mono
    rintro u ⟨q, hq, hu⟩
    exact ⟨q, hq, elementary_mem_generators (copies q) k hu⟩

private theorem dyad_image (k j : ℕ) :
    IZ '' dyadElementary copies k j = dyadElementary copies (k + 1) j := by
  ext u
  constructor
  · rintro ⟨v, ⟨q, hq, hv⟩, rfl⟩
    have hmem : IZ v ∈ IZ '' elementary (copies q) k := ⟨v, hv, rfl⟩
    rw [elementary_image (copies q) (chart q) k] at hmem
    exact ⟨q, hq, hmem⟩
  · rintro ⟨q, hq, hu⟩
    rw [← elementary_image (copies q) (chart q) k] at hu
    obtain ⟨v, hv, he⟩ := hu
    exact ⟨v, ⟨q, hq, hv⟩, he⟩

/-- The supplied readable copy shifts transport each entire admitted closed span. -/
theorem transport : PhysicalAdmittedDepths.Transport copies := by
  apply PhysicalAdmittedDepths.transport_of_spans
  intro k j
  change Submodule.span ℂ (IZ.toLinearMap '' PhysicalAdmittedDepths.generators copies k j) = _
  rw [← Submodule.map_span IZ.toLinearMap, dyad_span copies chart k j, Submodule.map_span]
  change Submodule.span ℂ (IZ '' dyadElementary copies k j) = _
  rw [dyad_image copies chart k j, dyad_span copies chart (k + 1) j]

/-- The remaining cross-key test is on actual elementary slots at the two
physical charts. Linearity extends it to the original generator sets. -/
theorem apart_of_cross_key
    (other : ∀ (q q' : Live B), q ≠ q' → ∀ k l : ℕ, (k,q.val.1) ≠ (l,q'.val.1) →
      ∀ u ∈ elementary (copies q) k, ∀ v ∈ elementary (copies q') l, ⟪u,v⟫_ℂ = 0) :
    PhysicalAdmittedDepths.Apart copies := by
  rintro ⟨k,j⟩ ⟨l,j'⟩ hkl u ⟨q,rfl,hu⟩ v ⟨q',rfl,hv⟩
  by_cases h : q = q'
  · subst q'
    apply generators_cross_depth (copies q) (chart q) _ hu hv
    intro he
    exact hkl (congrArg (fun n : ℕ => (n, q.val.1)) (show k = l from he))
  · have hu' : u ∈ closure (Submodule.span ℂ (elementary (copies q) k) : Set x.H.E) :=
      subset_closure (generator_expansion (copies q) (chart q) hu).1
    have hv' : v ∈ closure (Submodule.span ℂ (elementary (copies q') l) : Set x.H.E) :=
      subset_closure (generator_expansion (copies q') (chart q') hv).1
    apply closure_span_pairing_left hu'
    intro u' hmem
    rw [inner_eq_zero_symm]
    exact closure_span_pairing_left hv' fun v' hmem' => inner_eq_zero_symm.mpr
      (other q q' h k l hkl u' hmem v' hmem')

end Dyads

section MateShapes

private theorem mate_sum_left {ι : Type*} (I : Finset ι) (f : ι → Shape41 → ℂ) (g : Shape41 → ℂ)
    (h : ∀ i ∈ I, A.mateOrthogonal (f i) g) :
    A.mateOrthogonal (fun y => ∑ i ∈ I, f i y) g := by
  unfold Chart.mateOrthogonal
  simp only [map_sum, Finset.sum_mul]
  have hi := fun i hmem => (h i hmem).1
  exact ⟨integrable_finsetSum I hi, by
    rw [integral_finsetSum I hi]
    exact Finset.sum_eq_zero fun i hmem => (h i hmem).2⟩

private theorem mate_sum_right {ι : Type*} (I : Finset ι) (f : Shape41 → ℂ) (g : ι → Shape41 → ℂ)
    (h : ∀ i ∈ I, A.mateOrthogonal f (g i)) :
    A.mateOrthogonal f (fun y => ∑ i ∈ I, g i y) := by
  unfold Chart.mateOrthogonal
  simp only [Chart.timeReverse, map_sum, Finset.mul_sum]
  have hi (i : ι) (hmem : i ∈ I) :
      Integrable (fun y => conj (f y) * conj (g i (A.mirror y))) volume := (h i hmem).1
  exact ⟨integrable_finsetSum I hi, by
    rw [integral_finsetSum I hi]
    exact Finset.sum_eq_zero fun i hmem => (h i hmem).2⟩

private theorem mate_scale {f g : Shape41 → ℂ} (h : A.mateOrthogonal f g) (a b : ℂ) :
    A.mateOrthogonal (fun y => a * f y) (fun y => b * g y) := by
  have he : (fun y => conj (a * f y) * A.timeReverse (fun t => b * g t) y) =
      fun y => (conj a * conj b) * (conj (f y) * A.timeReverse g y) := by
    funext y
    simp only [Chart.timeReverse, map_mul]
    ring
  unfold Chart.mateOrthogonal
  rw [he]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2, mul_zero]⟩

private theorem live_arm (M : Shapes A p) {a e j l y} (h : M.live a e j l y ≠ 0) : A.armAt y = .live a :=
  ((M.liveLaw a e j l).2.2.2.1 y (subset_tsupport _ h)).1

private theorem spent_arm (M : Shapes A p) {a e t y} (h : M.spent a e t y ≠ 0) : A.armAt y = .spent a t :=
  ((M.spentLaw a e t).2.2.2 y (subset_tsupport _ h)).1

private theorem live_reflected_arm (M : Shapes A p) {a e j l y}
    (h : M.live a e j l (A.mirror y) ≠ 0) : A.armAt y = .live a := by
  apply live_arm M (e := flipSpatial e) (j := j) (l := l)
  simpa only [A.reflection y] using ((M.liveMirror a e j l (A.mirror y)).trans_ne h)

private theorem spent_reflected_arm (M : Shapes A p) {a e t y}
    (h : M.spent a e t (A.mirror y) ≠ 0) : A.armAt y = .spent a t := by
  apply spent_arm M (e := flipSpatial e)
  simpa only [A.reflection y] using ((M.spentMirror a e t (A.mirror y)).trans_ne h)

private theorem mate_of_arms {f g : Shape41 → ℂ} {l r : PolygonView.Arm} (apart : l ≠ r)
    (hf : ∀ {y}, f y ≠ 0 → A.armAt y = l)
    (hg : ∀ {y}, g (A.mirror y) ≠ 0 → A.armAt y = r) : A.mateOrthogonal f g := by
  have hz (y : Shape41) : conj (f y) * A.timeReverse g y = 0 := by
    by_cases h : f y = 0
    · simp [h]
    · have hzero : g (A.mirror y) = 0 := not_ne_iff.mp fun hn => apart ((hf h).symm.trans (hg hn))
      simp [Chart.timeReverse, hzero]
  unfold Chart.mateOrthogonal
  simp only [hz, integral_zero, and_true]
  exact integrable_zero _ _ _

private theorem live_live_mate (M : Shapes A p) (a a' e e' j l j' l') :
    A.mateOrthogonal (M.live a e j l) (M.live a' e' j' l') := by
  by_cases h : a = a'
  · subst a'
    exact M.liveMateOrthogonal a e e' j l j' l'
  · exact mate_of_arms (fun he => h (PolygonView.Arm.live.inj he)) (live_arm M) (live_reflected_arm M)

private theorem spent_spent_mate (M : Shapes A p) (a a' e e' t t') :
    A.mateOrthogonal (M.spent a e t) (M.spent a' e' t') := by
  by_cases h : a = a'
  · subst a'
    exact M.spentMateOrthogonal a e e' t t'
  · exact mate_of_arms (fun he => h (PolygonView.Arm.spent.inj he).1) (spent_arm M) (spent_reflected_arm M)

/-- The exact live and spent forward envelopes pair to zero with reflected
envelopes at fixed energies, including separate live bins and spent dates. -/
theorem slot_mate_orthogonal (M : Shapes A p) (d : Mesh s) (z z' : ScalarModel.BH.IdleLaw.Slot)
    (e e' : PartnerFrame.Signs) (j j' : Fin p.n) (ζ ζ' : ℝ) :
    A.mateOrthogonal (EmissionRadial.slotWave M d z e j ζ) (EmissionRadial.slotWave M d z' e' j' ζ') := by
  change A.mateOrthogonal (fun y => EmissionRadial.slotWave M d z e j ζ y)
    (fun y => EmissionRadial.slotWave M d z' e' j' ζ' y)
  cases z <;> cases z' <;> simp only [EmissionRadial.slotWave, Shapes.liveWave]
  · apply mate_sum_left
    intro a _
    apply mate_sum_left
    intro b _
    apply mate_sum_right
    intro a' _
    apply mate_sum_right
    intro b' _
    exact mate_scale (live_live_mate M _ _ e e' a b a' b') _ _
  · apply mate_sum_left
    intro a _
    apply mate_sum_left
    intro b _
    exact mate_scale (mate_of_arms (fun he => PolygonView.Arm.noConfusion he) (live_arm M) (spent_reflected_arm M)) _ _
  · apply mate_sum_right
    intro a _
    apply mate_sum_right
    intro b _
    exact mate_scale (mate_of_arms (fun he => PolygonView.Arm.noConfusion he) (spent_arm M) (live_reflected_arm M)) _ _
  · exact mate_scale (spent_spent_mate M _ _ e e' _ _) _ _

end MateShapes

end QG.Scalar.Microscopic.PhysicalAdmittedColours
