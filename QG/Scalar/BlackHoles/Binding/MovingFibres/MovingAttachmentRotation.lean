import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalAttachment
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphScreens

/-! Rest rotations of the physical moving-cell graph and its generators. -/

noncomputable section

set_option maxHeartbeats 1800000

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.MovingAttachmentRotation

open MovingFieldGenerators MovingFillingFamilies MovingFieldBridge
open QG.Canonical.BindingRanges (shape)
open BindingSourceRotation (spinWeight spinMix)
open private measurable_sigmaBranch ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private spatial_coord from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private vacancyShape_isometry from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-- A Pauli lift of a proper physical spatial isometry. -/
def properLift (R : VacancyRotation) : Rotation := by
  let g := Classical.choose (MovingSpinCover.cover_surjective (vacancySpatialRotationMatrix R))
  have hg : MovingSpinCover.cover g = vacancySpatialRotationMatrix R :=
    Classical.choose_spec (MovingSpinCover.cover_surjective (vacancySpatialRotationMatrix R))
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp g.property
  refine ⟨g.val, Matrix.mem_unitaryGroup_iff'.mp hU, hdet, R.val, fun k => ?_⟩
  have hk : WithLp.toLp 2 ((MovingSpinCover.spatial g).val.mulVec k.ofLp) = R.val k := by
    ext i
    change ((MovingSpinCover.cover g).val.mulVec k.ofLp) i = R.val k i
    rw [hg, ← BindingInternalRotation.spatial_rotationMatrix R, spatial_coord]
    rfl
  rw [← hk]
  exact MovingSpinCover.spatial_pauliMomentum g k

theorem properLift_momentum (R : VacancyRotation) : (properLift R).momentum = R.val := rfl

/-- The lift of the physical rest Lorentz transformation, with the same
orientation as the physical momentum action. -/
abbrev restLift (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) : Rotation :=
  properLift (vacancyLorentzRotation A hA)

/-- Only the momenta are moved. The spin mix acts separately on reads. -/
def occupationRotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (e : Occupation) : Occupation :=
  ⟨e.1, vacancyShellIsometry R e.1 e.2.1, e.2.2⟩

/-- Select a spin string at the same occupation and momenta. -/
def withSpin (e : Occupation) (σ : Spins e.1) : Occupation :=
  ⟨e.1, e.2.1, σ⟩

theorem occupationRotate_preserving (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (occupationRotate R) occupationMeasure occupationMeasure := by
  have hs (n : ℕ) : MeasurePreserving (Prod.map (vacancyShellIsometry R n) id)
      ((volume : Measure (Shell n)).prod (Measure.count : Measure (Spins n)))
      ((volume : Measure (Shell n)).prod (Measure.count : Measure (Spins n))) :=
    (vacancyShellIsometry_measurePreserving R n).prod (MeasurePreserving.id _)
  have hm : Measurable (occupationRotate R) := by
    intro A hA
    change MeasurableSet[⨅ k, MeasurableSpace.map (Sigma.mk k) inferInstance]
      (occupationRotate R ⁻¹' A)
    rw [MeasurableSpace.measurableSet_iInf]
    intro n
    exact ((measurable_sigmaBranch n).comp (hs n).measurable) hA
  refine ⟨hm, ?_⟩
  rw [occupationMeasure, Measure.map_sum hm.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_map hm (measurable_sigmaBranch n)]
  exact (Measure.map_map (measurable_sigmaBranch n) (hs n).measurable).symm.trans
    (congrArg (Measure.map (Sigma.mk (β := fun l => Shell l × Spins l) n)) (hs n).map_eq)

theorem occupation_read_rotate {c : Constants} (x : Realized c) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (t : x.H.E) :
    let R := (vacancyLorentzRotation A hA).val
    ∀ᵐ e ∂occupationMeasure,
      OccupationRead.read x (x.F.boost A t) (occupationRotate R e) =
        spinMix R (fun σ => OccupationRead.read x t (withSpin e σ)) e.2.2 := by
  let R := (vacancyLorentzRotation A hA).val
  apply ae_occupation_iff.mpr
  intro i
  have hb := (vacancyShellIsometry_measurePreserving R i.1).quasiMeasurePreserving.ae
    (ae_occupation_iff.mp (OccupationRead.read_ae x (x.F.boost A t)) i)
  have hw := (vacancyShellIsometry_measurePreserving R i.1).quasiMeasurePreserving.ae
    (BindingSourceRotation.wave_boost_rest x.F A hA i.1 t)
  have ht : ∀ᵐ k ∂(volume : Measure (Shell i.1)), ∀ σ : Spins i.1,
      OccupationRead.read x t ⟨i.1, k, σ⟩ = x.F.wave i.1 t k σ :=
    ae_all_iff.mpr fun σ => ae_occupation_iff.mp (OccupationRead.read_ae x t) ⟨i.1, σ⟩
  filter_upwards [hb, hw, ht] with k hk hwk htk
  have hi : vacancyShellIsometry R.symm i.1 (vacancyShellIsometry R i.1 k) = k := by
    funext j
    simp
  change OccupationRead.read x (x.F.boost A t) ⟨i.1, vacancyShellIsometry R i.1 k, i.2⟩ =
    spinMix R (fun σ => OccupationRead.read x t ⟨i.1, k, σ⟩) i.2
  change OccupationRead.read x (x.F.boost A t) ⟨i.1, vacancyShellIsometry R i.1 k, i.2⟩ =
    x.F.wave i.1 (x.F.boost A t) (vacancyShellIsometry R i.1 k) i.2 at hk
  rw [hk, hwk i.2, hi, show (fun σ => OccupationRead.read x t ⟨i.1, k, σ⟩) =
    x.F.wave i.1 t k from funext htk]

/-- Rotate the travelling, hard and filling momenta by the same isometry. -/
def orderedRotate (a : Cell) (R : Space3 ≃ₗᵢ[ℝ] Space3) : Ordered a → Ordered a :=
  Prod.map (occupationRotate R)
    (Prod.map (vacancyShellIsometry R a.hardCount) (occupationRotate R))

theorem orderedRotate_preserving (a : Cell) (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (orderedRotate a R) (shellMeasure a) (shellMeasure a) :=
  (occupationRotate_preserving R).prod
    ((vacancyShellIsometry_measurePreserving R a.hardCount).prod (occupationRotate_preserving R))

/-- Simultaneous rotation of centre momentum and all the shell momenta. -/
def graphRotate (a : Cell) (R : Space3 ≃ₗᵢ[ℝ] Space3) : Base × Ordered a → Base × Ordered a :=
  Prod.map (vacancyIsometryTotals R) (orderedRotate a R)

theorem physical_rotate (c : Constants) (a : Cell) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (e : Ordered a) :
    physical c a (orderedRotate a R e) = graphRotate a R (physical c a e) := by
  rcases e with ⟨t, k, ⟨l, f, σ⟩⟩
  have hk := vacancyTotals_isometry c R k
  have hf := congrArg Prod.snd (vacancyTotals_isometry c R f)
  change Body.momentum c (vacancyShellIsometry R l f) = R (Body.momentum c f) at hf
  refine Prod.ext ?_ ?_
  swap
  · rfl
  change (Body.energy c (vacancyShellIsometry R a.hardCount k),
    Body.momentum c (vacancyShellIsometry R a.hardCount k) +
      Body.momentum c (vacancyShellIsometry R l f)) =
    (Body.energy c k, R (Body.momentum c k + Body.momentum c f))
  rw [hf, map_add]
  have henergy : Body.energy c (vacancyShellIsometry R a.hardCount k) = Body.energy c k :=
    congrArg (fun z : Base => z.1) hk
  exact Prod.ext henergy (congrArg (fun z : Base => z.2 + R (Body.momentum c f)) hk)

theorem fibreDomain_rotate (a : Cell) (first : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Base) :
    a.fibreDomain first (vacancyIsometryTotals R z).1 (vacancyIsometryTotals R z).2 ↔
      a.fibreDomain first z.1 z.2 := by
  simp only [Cell.fibreDomain, vacancyIsometryTotals, LinearIsometryEquiv.norm_map]

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

local notation "B" => bridge (first := first) x F a hN hmargin

theorem graphRotate_preserving (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (graphRotate a.val R) (B).graphMeasure (B).graphMeasure := by
  have hm : Measurable (graphRotate a.val R) :=
    (vacancyIsometryTotals_measurePreserving R).measurable.prodMap
      (orderedRotate_preserving a.val R).measurable
  refine ⟨hm, ?_⟩
  rw [← (B).physicalLaw.map_eq, Measure.map_map hm (B).physicalLaw.measurable]
  have h : graphRotate a.val R ∘ physical c a.val = physical c a.val ∘ orderedRotate a.val R :=
    funext fun e => (physical_rotate c a.val R e).symm
  rw [h]
  exact (((B).physicalLaw.comp (orderedRotate_preserving a.val R)).map_eq).trans
    (B).physicalLaw.map_eq.symm

private theorem fill_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (l i : ℕ) (q : Shell l) (σ : Spins l) :
    MovingMarkerFilling.fill F c a l i (vacancyShellIsometry R l q) σ =
      MovingMarkerFilling.fill F c a l i q σ := by
  by_cases hl : l = MovingFilling.size a.val
  · subst l
    by_cases hi : i < N (rowCell a)
    · let j : Fin (N (rowCell a)) := ⟨i, hi⟩
      change MovingMarkerFilling.fill F c a (MovingFilling.size a.val) j
        (vacancyShellIsometry R _ q) σ =
        MovingMarkerFilling.fill F c a (MovingFilling.size a.val) j q σ
      simp only [MovingMarkerFilling.fill_at_size]
      exact MovingMarkerFilling.orthogonal (c := c) (V := F.bin a j) R q σ
    · simp [MovingMarkerFilling.fill, hi]
  · simp [MovingMarkerFilling.fill, hl]

/-- A magnetic update leaves the digit, shape quotient and spin type fixed. -/
def withMagnetic {D : ℕ} (i : MovingComplement.Index D) (l : Fin (2 * i.1.2.2.1 + 1)) :
    MovingComplement.Index D :=
  ⟨(i.1.1, i.1.2.1, i.1.2.2.1, l), i.2.1, l.isLt⟩

/-- The negative cell uses the conjugate of the even symmetric-power matrix. -/
def signedSpinEntry (a : Cell) (g : Rotation) (J m l : ℕ) : ℂ :=
  if a.positive then spinEntry g J m l else conj (spinEntry g J m l)

private theorem generator_ordered_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (t : x.H.E) (i : MovingComplement.Index (N (rowCell a))) :
    let g := restLift A hA
    ∀ᵐ e ∂shellMeasure a.val,
      generatorRead (first := first) x F a (x.F.boost A t) i
          (graphRotate a.val g.momentum (physical c a.val e)) =
        ∑ σ : Spins e.1.1, ∑ l : Fin (2 * i.1.2.2.1 + 1),
          (spinWeight g.momentum e.1.2.2 σ * signedSpinEntry a.val g i.1.2.2.1 i.1.2.2.2 l) *
            generatorRead (first := first) x F a t (withMagnetic i l)
              ((physical c a.val e).1, withSpin e.1 σ, e.2) := by
  let g := restLift A hA
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (occupation_read_rotate x A hA t)] with e he
  let z := (physical c a.val e).1
  change OccupationRead.read x (x.F.boost A t) (occupationRotate g.momentum e.1) =
    spinMix g.momentum (fun σ => OccupationRead.read x t (withSpin e.1 σ)) e.1.2.2 at he
  have hf := fill_rotate (c := c) F a g.momentum e.2.2.1 i.1.1 e.2.2.2.1 e.2.2.2.2
  have hd : (MovingHardGeometry.hardMeasure c a.val).halfDensity
      (vacancyShellIsometry g.momentum _ e.2.1) =
      (MovingHardGeometry.hardMeasure c a.val).halfDensity e.2.1 :=
    (MovingHardGeometry.hardMeasure c a.val).rotate g.momentum e.2.1
  have hh := MovingComplement.hard_rotate c a.val g i.1.2.1 i.1.2.2.1 i.1.2.2.2
    (shape e.2.1) i.2.2
  change MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2
      (vacancyShellIsometry g.momentum _ (shape e.2.1)) =
    ∑ l : Fin (2 * i.1.2.2.1 + 1),
      signedSpinEntry a.val g i.1.2.2.1 i.1.2.2.2 l *
        MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 l (shape e.2.1) at hh
  change generatorRead (first := first) x F a (x.F.boost A t) i
      (vacancyIsometryTotals g.momentum z, occupationRotate g.momentum e.1,
        vacancyShellIsometry g.momentum _ e.2.1, occupationRotate g.momentum e.2.2) =
    ∑ σ : Spins e.1.1, ∑ l : Fin (2 * i.1.2.2.1 + 1),
      (spinWeight g.momentum e.1.2.2 σ * signedSpinEntry a.val g i.1.2.2.1 i.1.2.2.2 l) *
        generatorRead (first := first) x F a t (withMagnetic i l)
          (z, withSpin e.1 σ, e.2)
  unfold generatorRead
  rw [show a.val.fibreDomain first (vacancyIsometryTotals g.momentum z).1
    (vacancyIsometryTotals g.momentum z).2 ↔ a.val.fibreDomain first z.1 z.2 from
      fibreDomain_rotate a.val first g.momentum z]
  by_cases hz : a.val.fibreDomain first z.1 z.2
  · simp only [ite_eq_left hz, vacancyIsometryTotals, withMagnetic]
    rw [he, hd, vacancyShape_isometry, hh]
    change _ * (_ * (_ * MovingMarkerFilling.fill F c a e.2.2.1 i.1.1
      (vacancyShellIsometry g.momentum _ e.2.2.2.1) e.2.2.2.2 * _)) = _
    rw [hf]
    simp only [spinMix, Finset.sum_mul, Finset.mul_sum, MovingComplement.fillingWave]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp only [ite_eq_right hz, mul_zero, Finset.sum_const_zero]

/-- On the actual physical graph, a rest boost of the travelling vector
and a forward momentum rotation produce exactly the travelling spin mix
and the signed hard magnetic matrix. -/
theorem generator_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (t : x.H.E) (i : MovingComplement.Index (N (rowCell a))) :
    let g := restLift A hA
    ∀ᵐ ze ∂(B).graphMeasure,
      generatorRead (first := first) x F a (x.F.boost A t) i (graphRotate a.val g.momentum ze) =
        ∑ σ : Spins ze.2.1.1, ∑ l : Fin (2 * i.1.2.2.1 + 1),
          (spinWeight g.momentum ze.2.1.2.2 σ * signedSpinEntry a.val g i.1.2.2.1 i.1.2.2.2 l) *
            generatorRead (first := first) x F a t (withMagnetic i l)
              (ze.1, withSpin ze.2.1 σ, ze.2.2) := by
  rw [← (B).physicalLaw.map_eq]
  exact (physical_measurableEmbedding (c := c) a.val).ae_map_iff.mpr
    (generator_ordered_rotate (first := first) x F a A hA t i)

/-- The signed hard matrix has orthonormal columns for either cell. -/
theorem signedSpin_gram (a : Cell) (g : Rotation) (J : ℕ) (m n : Fin (2 * J + 1)) :
    ∑ l : Fin (2 * J + 1), conj (signedSpinEntry a g J l m) * signedSpinEntry a g J l n =
      if m = n then 1 else 0 := by
  have h := congrFun (congrFun (MovingSpin.spinMatrix_unitary g J) m) n
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MovingSpin.spinMatrix,
    Matrix.one_apply] at h
  cases ha : a.positive
  · have hc := congrArg (conj : ℂ → ℂ) h
    simpa [signedSpinEntry, ha, apply_ite] using hc
  · simpa [signedSpinEntry, ha] using h

private theorem signedSpin_recover (a : Cell) (g : Rotation) (J : ℕ) (m : Fin (2 * J + 1))
    (v : Fin (2 * J + 1) → ℂ) :
    ∑ l : Fin (2 * J + 1), conj (signedSpinEntry a g J l m) *
      (∑ k : Fin (2 * J + 1), signedSpinEntry a g J l k * v k) = v m := by
  calc
    _ = ∑ l : Fin (2 * J + 1), ∑ k : Fin (2 * J + 1),
        (conj (signedSpinEntry a g J l m) * signedSpinEntry a g J l k) * v k := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ k : Fin (2 * J + 1), (∑ l : Fin (2 * J + 1),
        conj (signedSpinEntry a g J l m) * signedSpinEntry a g J l k) * v k := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = v m := by simp [signedSpin_gram, ite_mul]

/-- For a pure input label, the rotated generator uses the conjugate of
the corresponding column of the signed hard matrix. The forward graph
argument exposes the remaining physical spin rotation on travelling legs. -/
theorem generator_boost (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (t : x.H.E) (i : MovingComplement.Index (N (rowCell a))) :
    let g := restLift A hA
    ∀ᵐ ze ∂(B).graphMeasure,
      (∑ l : Fin (2 * i.1.2.2.1 + 1), conj (signedSpinEntry a.val g i.1.2.2.1 l i.1.2.2.2) *
        generatorRead (first := first) x F a (x.F.boost A t) (withMagnetic i l)
          (graphRotate a.val g.momentum ze)) =
        ∑ σ : Spins ze.2.1.1, spinWeight g.momentum ze.2.1.2.2 σ *
          generatorRead (first := first) x F a t i (ze.1, withSpin ze.2.1 σ, ze.2.2) := by
  let g := restLift A hA
  have h := ae_all_iff.mpr fun l : Fin (2 * i.1.2.2.1 + 1) =>
    generator_rotate (first := first) x F a hN hmargin A hA t (withMagnetic i l)
  filter_upwards [h] with ze hz
  let v (l : Fin (2 * i.1.2.2.1 + 1)) :=
    ∑ σ : Spins ze.2.1.1, spinWeight g.momentum ze.2.1.2.2 σ *
      generatorRead (first := first) x F a t (withMagnetic i l)
        (ze.1, withSpin ze.2.1 σ, ze.2.2)
  have hv (l : Fin (2 * i.1.2.2.1 + 1)) :
      generatorRead (first := first) x F a (x.F.boost A t) (withMagnetic i l)
        (graphRotate a.val g.momentum ze) =
      ∑ k : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a.val g i.1.2.2.1 l k * v k := by
    rw [hz l, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    change (spinWeight g.momentum ze.2.1.2.2 σ * signedSpinEntry a.val g i.1.2.2.1 l k) *
      generatorRead (first := first) x F a t (withMagnetic i k) (ze.1, withSpin ze.2.1 σ, ze.2.2) =
      signedSpinEntry a.val g i.1.2.2.1 l k *
        (spinWeight g.momentum ze.2.1.2.2 σ *
          generatorRead (first := first) x F a t (withMagnetic i k) (ze.1, withSpin ze.2.1 σ, ze.2.2))
    ring
  let j : Fin (2 * i.1.2.2.1 + 1) := ⟨i.1.2.2.2, i.2.2⟩
  have hj : withMagnetic i j = i := by
    rcases i with ⟨⟨d, q, J, k⟩, hi⟩
    rfl
  calc
    _ = ∑ l : Fin (2 * i.1.2.2.1 + 1), conj (signedSpinEntry a.val g i.1.2.2.1 l j) *
        (∑ k : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a.val g i.1.2.2.1 l k * v k) := by
      exact Finset.sum_congr rfl fun l _ =>
        congrArg (conj (signedSpinEntry a.val g i.1.2.2.1 l j) * ·) (hv l)
    _ = v j := signedSpin_recover a.val g i.1.2.2.1 j v
    _ = _ := by simp only [v, hj, g]

/-- The signed matrix on the magnetic range depends only on the proper
momentum rotation, irrespective of the chosen Pauli lift. -/
theorem signedSpinEntry_eq_of_momentum (a : Cell) {g g' : Rotation}
    (h : g.momentum = g'.momentum) (J : ℕ) (m l : Fin (2 * J + 1)) :
    signedSpinEntry a g J m l = signedSpinEntry a g' J m l := by
  have hR : MovingSpinCover.physicalRotation g = MovingSpinCover.physicalRotation g' :=
    Subtype.ext h
  have hs : spinEntry g J m l = spinEntry g' J m l := by
    rw [← MovingSpinCover.descended_spinEntry g J m l, hR, MovingSpinCover.descended_spinEntry]
  simp only [signedSpinEntry, hs]

private theorem shellRotate_inverse (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    vacancyShellIsometry R n (vacancyShellIsometry R.symm n k) = k := by
  funext j
  simp

private theorem occupationRotate_inverse (R : Space3 ≃ₗᵢ[ℝ] Space3) (e : Occupation) :
    occupationRotate R (occupationRotate R.symm e) = e := by
  rcases e with ⟨n, k, σ⟩
  exact congrArg (fun k => (⟨n, k, σ⟩ : Occupation)) (shellRotate_inverse R k)

theorem graphRotate_inverse (a : Cell) (R : Space3 ≃ₗᵢ[ℝ] Space3) (ze : Base × Ordered a) :
    graphRotate a R (graphRotate a R.symm ze) = ze := by
  rcases ze with ⟨⟨d, P⟩, t, k, f⟩
  simp only [graphRotate, orderedRotate, Prod.map_apply, vacancyIsometryTotals,
    LinearIsometryEquiv.apply_symm_apply, occupationRotate_inverse, shellRotate_inverse]

/-- In the physical output coordinates the graph argument of the
original generator is pulled back by the inverse rotation. -/
theorem generator_boost_pullback (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (t : x.H.E) (i : MovingComplement.Index (N (rowCell a))) :
    let g := restLift A hA
    ∀ᵐ ze ∂(B).graphMeasure,
      let ze' := graphRotate a.val g.momentum.symm ze
      (∑ l : Fin (2 * i.1.2.2.1 + 1), conj (signedSpinEntry a.val g i.1.2.2.1 l i.1.2.2.2) *
        generatorRead (first := first) x F a (x.F.boost A t) (withMagnetic i l) ze) =
        ∑ σ : Spins ze'.2.1.1, spinWeight g.momentum ze'.2.1.2.2 σ *
          generatorRead (first := first) x F a t i (ze'.1, withSpin ze'.2.1 σ, ze'.2.2) := by
  let g := restLift A hA
  filter_upwards [(graphRotate_preserving (first := first) x F a hN hmargin
    g.momentum.symm).quasiMeasurePreserving.ae
      (generator_boost (first := first) x F a hN hmargin A hA t i)] with ze he
  simpa only [g, graphRotate_inverse] using he

/-- The joint support cut on the original moving coefficients is
preserved by simultaneous rotation of centre and travelling momenta. -/
theorem enlarged_rotate (c : Constants) (a : Cell) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (d : ℝ) (P : Space3) (n : ℕ) (k : Shell n) :
    a.enlarged d (R P) n (vacancyShellIsometry R n k) c ↔ a.enlarged d P n k c := by
  have h := vacancyTotals_isometry c R k
  have he : Body.energy c (vacancyShellIsometry R n k) = Body.energy c k :=
    congrArg (fun z : Base => z.1) h
  have hp : Body.momentum c (vacancyShellIsometry R n k) = R (Body.momentum c k) :=
    congrArg (fun z : Base => z.2) h
  simp only [Cell.enlarged, he, hp, ← map_add, vacancyShellIsometry_apply,
    frequency, LinearIsometryEquiv.norm_map]

/-- A finite-measure base indicator times one travelling and hard basis pair. -/
def pairIndicator (t : x.H.E) (i : MovingComplement.Index (N (rowCell a)))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    Lp (product (first := first) x a hN).internal.E 2 (volume : Measure Base) :=
  let X := product (first := first) x a hN
  indicatorConstLp 2 hs hν (X.split.pair t (X.basis i))

theorem read_pairIndicator (t : x.H.E) (i : MovingComplement.Index (N (rowCell a)))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    ∀ᵐ ze ∂(B).graphMeasure,
      (B).read (pairIndicator (first := first) x a hN t i hs hν) ze =
        if ze.1 ∈ s then generatorRead (first := first) x F a t i ze else 0 := by
  let X := product (first := first) x a hN
  let v := X.split.pair t (X.basis i)
  let I := pairIndicator (first := first) x a hN t i hs hν
  let G (ze : Base × Ordered a.val) := if ze.1 ∈ s then
    generatorRead (first := first) x F a t i ze else 0
  have hG : Measurable G := Measurable.ite (hs.preimage measurable_fst)
    (measurable_generatorRead x F a t i) measurable_const
  apply (B).ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable ((B).read I)).measurable hG)
  have hI : I =ᵐ[(volume : Measure Base)] s.indicator (fun _ => v) :=
    indicatorConstLp_coeFn (hs := hs) (hμs := hν)
  filter_upwards [(B).slices I, hI] with z hz hi
  by_cases h : z ∈ s
  · rw [hi, Set.indicator_of_mem h] at hz
    exact hz.trans <| (generatorRead_ae (first := first) x F a hN hmargin t i z).symm.mono
      fun e he => by simpa only [G, ite_eq_left h] using he
  · rw [hi, Set.indicator_of_notMem h, map_zero] at hz
    exact hz.trans <| (Lp.coeFn_zero ℂ 2 _).mono fun e he => by
      simpa only [G, ite_eq_right h, Pi.zero_apply] using he

/-- The exact rotation on a base-indicator generator has the pulled-back
base mask, a rest boost of the travelling vector, and a finite hard
magnetic combination. -/
def rotatePairIndicator (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (t : x.H.E) (i : MovingComplement.Index (N (rowCell a)))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    Lp (product (first := first) x a hN).internal.E 2 (volume : Measure Base) :=
  let g := restLift A hA
  let P := vacancyIsometryTotals g.momentum.symm
  have hp := vacancyIsometryTotals_measurePreserving g.momentum.symm
  have hs' : MeasurableSet (P ⁻¹' s) := hs.preimage hp.measurable
  have hν' : volume (P ⁻¹' s) ≠ ∞ := by
    rwa [hp.measure_preimage hs.nullMeasurableSet]
  ∑ l : Fin (2 * i.1.2.2.1 + 1), conj (signedSpinEntry a.val g i.1.2.2.1 l i.1.2.2.2) •
    pairIndicator (first := first) x a hN (x.F.boost A t) (withMagnetic i l) hs' hν'

/-- The continuous physical graph read intertwines the rotation on
base-indicator generators with the travelling spin matrix and the
inverse rotation of all ordered momenta. -/
theorem read_rotatePairIndicator (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (t : x.H.E) (i : MovingComplement.Index (N (rowCell a)))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    let g := restLift A hA
    ∀ᵐ ze ∂(B).graphMeasure,
      let ze' := graphRotate a.val g.momentum.symm ze
      (B).read (rotatePairIndicator (first := first) x a hN A hA t i hs hν) ze =
        ∑ σ : Spins ze'.2.1.1, spinWeight g.momentum ze'.2.1.2.2 σ *
          (B).read (pairIndicator (first := first) x a hN t i hs hν)
            (ze'.1, withSpin ze'.2.1 σ, ze'.2.2) := by
  let g := restLift A hA
  let P := vacancyIsometryTotals g.momentum.symm
  have hp := vacancyIsometryTotals_measurePreserving g.momentum.symm
  have hs' : MeasurableSet (P ⁻¹' s) := hs.preimage hp.measurable
  have hν' : volume (P ⁻¹' s) ≠ ∞ := by
    rwa [hp.measure_preimage hs.nullMeasurableSet]
  let I (l : Fin (2 * i.1.2.2.1 + 1)) :=
    pairIndicator (first := first) x a hN (x.F.boost A t) (withMagnetic i l) hs' hν'
  let w (l : Fin (2 * i.1.2.2.1 + 1)) := conj (signedSpinEntry a.val g i.1.2.2.1 l i.1.2.2.2)
  have ho : ∀ᵐ ze ∂(B).graphMeasure,
      (B).read (rotatePairIndicator (first := first) x a hN A hA t i hs hν) ze =
        ∑ l : Fin (2 * i.1.2.2.1 + 1), w l * (if P ze.1 ∈ s then
          generatorRead (first := first) x F a (x.F.boost A t) (withMagnetic i l) ze else 0) := by
    change ⇑((B).read (∑ l, w l • I l)) =ᵐ[(B).graphMeasure] _
    simp only [map_sum, map_smul]
    have hl (l : Fin (2 * i.1.2.2.1 + 1)) : ∀ᵐ ze ∂(B).graphMeasure,
        (w l • (B).read (I l)) ze = w l * (if P ze.1 ∈ s then
          generatorRead (first := first) x F a (x.F.boost A t) (withMagnetic i l) ze else 0) := by
      refine (Lp.coeFn_smul _ _).trans ?_
      exact (read_pairIndicator (first := first) x F a hN hmargin
        (x.F.boost A t) (withMagnetic i l) hs' hν').mono fun ze hze =>
          congrArg (w l * ·) hze
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun l => w l • (B).read (I l)),
      ae_all_iff.mpr hl] with ze hz hw
    exact hz.trans (Finset.sum_congr rfl fun l _ => hw l)
  let U := pairIndicator (first := first) x a hN t i hs hν
  have hi : ∀ᵐ ze ∂(B).graphMeasure, ∀ σ : Spins ze.2.1.1,
      (B).read U (ze.1, withSpin ze.2.1 σ, ze.2.2) = if ze.1 ∈ s then
        generatorRead (first := first) x F a t i (ze.1, withSpin ze.2.1 σ, ze.2.2) else 0 := by
    have H := (B).physicalLaw.quasiMeasurePreserving.ae
      (read_pairIndicator (first := first) x F a hN hmargin t i hs hν)
    let Q (ze : Base × Ordered a.val) := ∀ σ : Spins ze.2.1.1,
      (B).read U (ze.1, withSpin ze.2.1 σ, ze.2.2) = if ze.1 ∈ s then
        generatorRead (first := first) x F a t i (ze.1, withSpin ze.2.1 σ, ze.2.2) else 0
    change ∀ᵐ ze ∂(B).graphMeasure, Q ze
    rw [← (B).physicalLaw.map_eq]
    apply (physical_measurableEmbedding (c := c) a.val).ae_map_iff.mpr
    apply (ae_shell_iff (a := a.val)).mpr
    intro n l σ f
    let point (q : Shell n × Shell a.val.hardCount × Shell l) (η : Spins n) :=
      physical c a.val (⟨n, q.1, η⟩, q.2.1, ⟨l, q.2.2, f⟩)
    change ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
        ∀ η : Spins n, (B).read U (point q η) = if (point q η).1 ∈ s then
          generatorRead (first := first) x F a t i (point q η) else 0
    exact ae_all_iff.mpr fun η => (ae_shell_iff (a := a.val)).mp H n l η f
  have hip := (graphRotate_preserving (first := first) x F a hN hmargin
    g.momentum.symm).quasiMeasurePreserving.ae hi
  filter_upwards [ho, hip, generator_boost_pullback (first := first) x F a hN hmargin A hA t i]
    with ze hzo hzi hg
  let ze' := graphRotate a.val g.momentum.symm ze
  change (B).read (rotatePairIndicator (first := first) x a hN A hA t i hs hν) ze =
    ∑ σ : Spins ze'.2.1.1, spinWeight g.momentum ze'.2.1.2.2 σ *
      (B).read U (ze'.1, withSpin ze'.2.1 σ, ze'.2.2)
  change ∀ σ : Spins ze'.2.1.1,
    (B).read U (ze'.1, withSpin ze'.2.1 σ, ze'.2.2) = if P ze.1 ∈ s then
      generatorRead (first := first) x F a t i (ze'.1, withSpin ze'.2.1 σ, ze'.2.2) else 0 at hzi
  rw [hzo]
  calc
    _ = ∑ σ : Spins ze'.2.1.1, spinWeight g.momentum ze'.2.1.2.2 σ * (if P ze.1 ∈ s then
      generatorRead (first := first) x F a t i (ze'.1, withSpin ze'.2.1 σ, ze'.2.2) else 0) := by
      by_cases h : P ze.1 ∈ s
      · simpa only [ite_eq_left h, w] using hg
      · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
    _ = _ := Finset.sum_congr rfl fun σ _ =>
      congrArg (spinWeight g.momentum ze'.2.1.2.2 σ * ·) (hzi σ).symm

private theorem finiteMix_inner {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (W : ι → ι → ℂ)
    (hW : ∀ i j, (∑ l, conj (W l i) * W l j) = if i = j then 1 else 0) (u v : ι → E) :
    ∑ l, ⟪∑ j, W l j • u j, ∑ j, W l j • v j⟫_ℂ = ∑ j, ⟪u j, v j⟫_ℂ := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  calc
    _ = ∑ l, ∑ k, ∑ j, (conj (W l j) * W l k) * ⟪u j, v k⟫_ℂ :=
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k, ∑ j, (∑ l, conj (W l j) * W l k) * ⟪u j, v k⟫_ℂ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
    _ = ∑ j, ∑ k, (∑ l, conj (W l j) * W l k) * ⟪u j, v k⟫_ℂ := Finset.sum_comm
    _ = _ := by simp [hW, ite_mul]

private theorem finiteMix_sum_sq {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (W : ι → ι → ℂ)
    (hW : ∀ i j, (∑ l, conj (W l i) * W l j) = if i = j then 1 else 0) (u : ι → E) :
    ∑ l, ‖∑ j, W l j • u j‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re]
  simpa only [Complex.re_sum] using congrArg Complex.re (finiteMix_inner W hW u u)

private theorem conj_signedSpin_gram (a : Cell) (g : Rotation) (J : ℕ) (i j : Fin (2 * J + 1)) :
    ∑ l : Fin (2 * J + 1), conj (conj (signedSpinEntry a g J l i)) *
      conj (signedSpinEntry a g J l j) = if i = j then 1 else 0 := by
  simpa only [map_sum, map_mul, apply_ite, map_one, map_zero] using
    congrArg (conj : ℂ → ℂ) (signedSpin_gram a g J i j)

private abbrev MagneticBlock (D : ℕ) := Fin D × ℕ × ℕ

private def magneticEquiv (D : ℕ) :
    MovingComplement.Index D ≃ Σ b : MagneticBlock D, Fin (2 * b.2.2 + 1) where
  toFun i := ⟨(⟨i.1.1, i.2.1⟩, i.1.2.1, i.1.2.2.1), ⟨i.1.2.2.2, i.2.2⟩⟩
  invFun b := ⟨(b.1.1, b.1.2.1, b.1.2.2, b.2), b.1.1.isLt, b.2.isLt⟩
  left_inv := by rintro ⟨⟨d, q, J, l⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨⟨d, hd⟩, q, J⟩, ⟨l, hl⟩⟩; rfl

abbrev InternalSpace {c : Constants} (x : Realized c) (D : ℕ) :=
  lp (fun _ : MovingComplement.Index D => x.H.E) 2

private def internalMix {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {D : ℕ}
    (u : InternalSpace x D) (i : MovingComplement.Index D) : x.H.E :=
  ∑ j : Fin (2 * i.1.2.2.1 + 1), conj (signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 j) •
    x.F.boost A (u (withMagnetic i j))

private theorem internalMix_mass {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {D : ℕ} (u : InternalSpace x D) :
    HasSum (fun i => ‖internalMix x a A hA u i‖ ^ 2) (‖u‖ ^ 2) := by
  let I := MovingComplement.Index D
  let e := (magneticEquiv D).symm
  let f (i : I) := ‖u i‖ ^ 2
  let m (i : I) := ‖internalMix x a A hA u i‖ ^ 2
  have hf : HasSum f (‖u‖ ^ 2) := by
    simpa only [f, ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) u
  have hm (b : MagneticBlock D) :
      (∑ l : Fin (2 * b.2.2 + 1), m (e ⟨b, l⟩)) = ∑ j, f (e ⟨b, j⟩) := by
    change (∑ l : Fin (2 * b.2.2 + 1),
      ‖∑ j : Fin (2 * b.2.2 + 1),
        conj (signedSpinEntry a (restLift A hA) b.2.2 l j) • x.F.boost A (u (e ⟨b, j⟩))‖ ^ 2) =
        ∑ j, ‖u (e ⟨b, j⟩)‖ ^ 2
    rw [finiteMix_sum_sq _ (conj_signedSpin_gram a (restLift A hA) b.2.2)]
    exact Finset.sum_congr rfl fun j _ => by rw [(x.F.boost A).norm_map]
  have hfs : Summable (f ∘ e) := e.summable_iff.mpr hf.summable
  have hms : Summable (m ∘ e) := by
    apply (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    refine ((summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mp hfs).2.congr fun b => ?_
    simpa only [tsum_fintype, Function.comp_apply] using (hm b).symm
  have hmNorm : ∑' q, (m ∘ e) q = ‖u‖ ^ 2 := calc
    _ = ∑' b, ∑' j, m (e ⟨b, j⟩) := hms.tsum_sigma
    _ = ∑' b, ∑' j, f (e ⟨b, j⟩) :=
      tsum_congr fun b => by simpa only [tsum_fintype] using hm b
    _ = ∑' q, (f ∘ e) q := hfs.tsum_sigma.symm
    _ = ‖u‖ ^ 2 := (e.hasSum_iff.mpr hf).tsum_eq
  exact e.hasSum_iff.mp (hmNorm ▸ hms.hasSum)

private def internalMixed {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {D : ℕ}
    (u : InternalSpace x D) : InternalSpace x D :=
  ⟨internalMix x a A hA u, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (internalMix_mass x a A hA u).summable)⟩

/-- Rotate the travelling Fock vector and every finite magnetic block of
an internal vector by the physical rest action. -/
def internalRotate {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (D : ℕ) :
    InternalSpace x D →ₗᵢ[ℂ] InternalSpace x D where
  toFun := internalMixed x a A hA
  map_add' u v := lp.ext (funext fun i => by
    change internalMix x a A hA (u + v) i = internalMix x a A hA u i + internalMix x a A hA v i
    unfold internalMix
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ • x.F.boost A (u (withMagnetic i j) + v (withMagnetic i j)) = _
    rw [map_add (x.F.boost A), smul_add])
  map_smul' z u := lp.ext (funext fun i => by
    change internalMix x a A hA (z • u) i = z • internalMix x a A hA u i
    unfold internalMix
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ • x.F.boost A (z • u (withMagnetic i j)) = _
    rw [map_smul (x.F.boost A), smul_comm])
  norm_map' u := by
    change ‖internalMixed x a A hA u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h : HasSum (fun i => ‖internalMix x a A hA u i‖ ^ 2) (‖internalMixed x a A hA u‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, internalMixed, Subtype.coe_mk] using
        lp.hasSum_norm (p := 2) (by norm_num) (internalMixed x a A hA u)
    exact h.unique (internalMix_mass x a A hA u)

theorem internalRotate_apply {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {D : ℕ}
    (u : InternalSpace x D) (i : MovingComplement.Index D) :
    internalRotate x a A hA D u i =
      ∑ j : Fin (2 * i.1.2.2.1 + 1), conj (signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 j) •
        x.F.boost A (u (withMagnetic i j)) := rfl

/-- Bochner section rotation, including the physical inverse pullback of
the momentum dual to the centre. -/
def sectionRotate {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (D : ℕ) :
    Lp (InternalSpace x D) 2 (volume : Measure Base) →L[ℂ]
      Lp (InternalSpace x D) 2 (volume : Measure Base) :=
  ((internalRotate x a A hA D).toContinuousLinearMap.compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (vacancyIsometryTotals_measurePreserving
      (restLift A hA).momentum.symm) (p := 2)).toContinuousLinearMap

theorem sectionRotate_ae {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {D : ℕ}
    (u : Lp (InternalSpace x D) 2 (volume : Measure Base)) :
    ∀ᵐ z ∂(volume : Measure Base), sectionRotate x a A hA D u z =
      internalRotate x a A hA D (u (vacancyIsometryTotals (restLift A hA).momentum.symm z)) := by
  let h := vacancyIsometryTotals_measurePreserving (restLift A hA).momentum.symm
  let L := (internalRotate x a A hA D).toContinuousLinearMap
  let v := Lp.compMeasurePreserving _ h u
  filter_upwards [L.coeFn_compLpL v, Lp.coeFn_compMeasurePreserving u h] with z hz hv
  exact hz.trans (congrArg L hv)

private theorem internalRotate_pair {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {D : ℕ}
    (t : x.H.E) (i : MovingComplement.Index D) :
    let S := MovingCellInternal.split x.H D
    let V := MovingCellInternal.basis D
    internalRotate x a A hA D (S.pair t (V i)) =
      ∑ l : Fin (2 * i.1.2.2.1 + 1),
        conj (signedSpinEntry a (restLift A hA) i.1.2.2.1 l i.1.2.2.2) •
          S.pair (x.F.boost A t) (V (withMagnetic i l)) := by
  let e := (magneticEquiv D).symm
  obtain ⟨⟨b, k⟩, rfl⟩ := e.surjective i
  apply lp.ext
  funext j
  obtain ⟨⟨b', k'⟩, rfl⟩ := e.surjective j
  simp only [internalRotate_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    MovingCellInternal.split_pair_apply,
    orthonormal_iff_ite.mp (MovingCellInternal.basis D).orthonormal]
  change (∑ l : Fin (2 * b'.2.2 + 1),
      conj (signedSpinEntry a (restLift A hA) b'.2.2 k' l) •
        x.F.boost A ((if e ⟨b', l⟩ = e ⟨b, k⟩ then (1 : ℂ) else 0) • t)) =
    ∑ l : Fin (2 * b.2.2 + 1),
      conj (signedSpinEntry a (restLift A hA) b.2.2 l k) •
        ((if e ⟨b', k'⟩ = e ⟨b, l⟩ then (1 : ℂ) else 0) • x.F.boost A t)
  simp only [e.injective.eq_iff]
  by_cases hb : b' = b
  · subst b'
    have hz : x.F.boost A (0 : x.H.E) = 0 := map_zero (x.F.boost A)
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, ite_smul, one_smul, zero_smul,
      apply_ite, hz, smul_zero]
    simp [eq_comm]
  · have h (i : Fin (2 * b'.2.2 + 1)) (j : Fin (2 * b.2.2 + 1)) :
        (⟨b', i⟩ : Sigma (fun b : MagneticBlock D => Fin (2 * b.2.2 + 1))) ≠ ⟨b, j⟩ :=
      fun H => hb (congrArg Sigma.fst H)
    simp [h]

open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

private theorem sectionRotate_pairIndicator (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (t : x.H.E) (i : MovingComplement.Index (N (rowCell a)))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    sectionRotate x a.val A hA (N (rowCell a)) (pairIndicator (first := first) x a hN t i hs hν) =
      rotatePairIndicator (first := first) x a hN A hA t i hs hν := by
  let g := restLift A hA
  let P := vacancyIsometryTotals g.momentum.symm
  have hp := vacancyIsometryTotals_measurePreserving g.momentum.symm
  have hs' : MeasurableSet (P ⁻¹' s) := hs.preimage hp.measurable
  have hν' : volume (P ⁻¹' s) ≠ ∞ := by
    rwa [hp.measure_preimage hs.nullMeasurableSet]
  let S := MovingCellInternal.split x.H (N (rowCell a))
  let V := MovingCellInternal.basis (N (rowCell a))
  let v := S.pair t (V i)
  let L := internalRotate x a.val A hA (N (rowCell a))
  let I := pairIndicator (first := first) x a hN t i hs hν
  have hI : I =ᵐ[(volume : Measure Base)] s.indicator (fun _ => v) :=
    indicatorConstLp_coeFn (hs := hs) (hμs := hν)
  have hOut : sectionRotate x a.val A hA (N (rowCell a)) I = indicatorMap hs' hν' (L v) := by
    apply Lp.ext
    filter_upwards [sectionRotate_ae x a.val A hA I, hp.quasiMeasurePreserving.ae hI,
      indicatorConstLp_coeFn (p := 2) (hs := hs') (hμs := hν') (c := L v)] with z hz hi ho
    change sectionRotate x a.val A hA (N (rowCell a)) I z = L (I (P z)) at hz
    change I (P z) = s.indicator (fun _ => v) (P z) at hi
    change indicatorMap hs' hν' (L v) z = (P ⁻¹' s).indicator (fun _ => L v) z at ho
    rw [hz, hi, ho]
    by_cases h : P z ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show z ∈ P ⁻¹' s from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show z ∉ P ⁻¹' s from h)]
      exact L.map_zero
  have hV : L v = ∑ l : Fin (2 * i.1.2.2.1 + 1),
      conj (signedSpinEntry a.val g i.1.2.2.1 l i.1.2.2.2) •
        S.pair (x.F.boost A t) (V (withMagnetic i l)) :=
    internalRotate_pair x a.val A hA t i
  rw [hOut, hV, map_sum]
  simp only [map_smul]
  rfl

private def graphSpinSample {a : Cell} (ze : Base × Ordered a) (σ : Spins ze.2.1.1) :
    Base × Ordered a :=
  (ze.1, withSpin ze.2.1 σ, ze.2.2)

private theorem graph_ae_withSpin {P : Base × Ordered a.val → Prop}
    (h : ∀ᵐ ze ∂(B).graphMeasure, P ze) :
    ∀ᵐ ze ∂(B).graphMeasure, ∀ σ : Spins ze.2.1.1, P (graphSpinSample ze σ) := by
  have H := (B).physicalLaw.quasiMeasurePreserving.ae h
  rw [← (B).physicalLaw.map_eq]
  apply (physical_measurableEmbedding (c := c) a.val).ae_map_iff.mpr
  apply (ae_shell_iff (a := a.val)).mpr
  intro n l σ f
  let point (q : Shell n × Shell a.val.hardCount × Shell l) (η : Spins n) :=
    physical c a.val (⟨n, q.1, η⟩, q.2.1, ⟨l, q.2.2, f⟩)
  change ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
    ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ η : Spins n, P (point q η)
  exact ae_all_iff.mpr fun η => (ae_shell_iff (a := a.val)).mp H n l η f

private theorem graph_ae_spinPull (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {P : Base × Ordered a.val → Prop} (h : ∀ᵐ ze ∂(B).graphMeasure, P ze) :
    ∀ᵐ ze ∂(B).graphMeasure,
      let ze' := graphRotate a.val R.symm ze
      ∀ σ : Spins ze'.2.1.1, P (graphSpinSample ze' σ) :=
  (graphRotate_preserving (first := first) x F a hN hmargin R.symm).quasiMeasurePreserving.ae
    (graph_ae_withSpin (first := first) x F a hN hmargin h)

private def graphSpinRead {a : Cell} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (f : Base × Ordered a → ℂ) (ze : Base × Ordered a) : ℂ :=
  let ze' := graphRotate a R.symm ze
  ∑ σ : Spins ze'.2.1.1, spinWeight R ze'.2.1.2.2 σ * f (graphSpinSample ze' σ)

private abbrev SectionLp {c : Constants} (x : Realized c) (D : ℕ) :=
  Lp (InternalSpace x D) 2 (volume : Measure Base)

private def graphRotationSubmodule (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Submodule ℂ (SectionLp x (N (rowCell a))) := by
  let R := (restLift A hA).momentum
  let L := (B).read.comp (sectionRotate x a.val A hA (N (rowCell a)))
  let K : SectionLp x (N (rowCell a)) →L[ℂ] Lp ℂ 2 (B).graphMeasure := (B).read
  refine
    { carrier := {u | ∀ᵐ ze ∂(B).graphMeasure, L u ze = graphSpinRead R (K u) ze}
      zero_mem' := ?_
      add_mem' := ?_
      smul_mem' := ?_ }
  · intro u v hu hv
    have hl := Lp.coeFn_add (L u) (L v)
    have hk := graph_ae_spinPull (first := first) x F a hN hmargin R (Lp.coeFn_add (K u) (K v))
    filter_upwards [hu, hv, hl, hk] with ze hu' hv' hl' hk'
    change L (u + v) ze = graphSpinRead R (K (u + v)) ze
    rw [map_add L, hl', Pi.add_apply, hu', hv', map_add K]
    simp only [graphSpinRead, hk', Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · change ∀ᵐ ze ∂(B).graphMeasure, L 0 ze = graphSpinRead R (K 0) ze
    rw [map_zero L, map_zero K]
    have h := Lp.coeFn_zero ℂ 2 (B).graphMeasure
    refine (h.and (graph_ae_spinPull (first := first) x F a hN hmargin R h)).mono ?_
    intro ze ⟨hze, hs⟩
    simp only [graphSpinRead, hze, hs, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · intro z u hu
    have hl := Lp.coeFn_smul z (L u)
    have hk := graph_ae_spinPull (first := first) x F a hN hmargin R (Lp.coeFn_smul z (K u))
    filter_upwards [hu, hl, hk] with ze hu' hl' hk'
    change L (z • u) ze = graphSpinRead R (K (z • u)) ze
    rw [map_smul L, hl', Pi.smul_apply, hu', map_smul K]
    simp only [graphSpinRead, hk', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring

private theorem graphRotationSubmodule_closed (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    IsClosed (graphRotationSubmodule (first := first) x F a hN hmargin A hA :
      Set (SectionLp x (N (rowCell a)))) := by
  let R := (restLift A hA).momentum
  let L := (B).read.comp (sectionRotate x a.val A hA (N (rowCell a)))
  let K : SectionLp x (N (rowCell a)) →L[ℂ] Lp ℂ 2 (B).graphMeasure := (B).read
  apply IsSeqClosed.isClosed
  intro u v hu hv
  have hl : Tendsto (fun n => L (u n)) atTop (𝓝 (L v)) :=
    L.continuous.continuousAt.tendsto.comp hv
  obtain ⟨φ, hφ, hleft⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hr : Tendsto (fun n => K (u (φ n))) atTop (𝓝 (K v)) :=
    K.continuous.continuousAt.tendsto.comp (hv.comp hφ.tendsto_atTop)
  obtain ⟨ψ, hψ, hright⟩ := (tendstoInMeasure_of_tendsto_Lp hr).exists_seq_tendsto_ae
  have he (n : ℕ) : ∀ᵐ ze ∂(B).graphMeasure,
      L (u (φ (ψ n))) ze = graphSpinRead R (K (u (φ (ψ n)))) ze := hu (φ (ψ n))
  change ∀ᵐ ze ∂(B).graphMeasure, L v ze = graphSpinRead R (K v) ze
  filter_upwards [hleft, graph_ae_spinPull (first := first) x F a hN hmargin R hright,
    ae_all_iff.mpr he] with ze hlz hrz hez
  have hs : Tendsto (fun n => graphSpinRead R (K (u (φ (ψ n)))) ze) atTop
      (𝓝 (graphSpinRead R (K v) ze)) := by
    unfold graphSpinRead
    exact tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul (hrz σ)
  exact tendsto_nhds_unique (hlz.comp hψ.tendsto_atTop) (hs.congr fun n => (hez n).symm)

/-- The actual graph read intertwines proper rest rotations on every
Bochner section of the moving internal space. -/
theorem read_sectionRotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (u : SectionLp x (N (rowCell a))) :
    let R := (restLift A hA).momentum
    ∀ᵐ ze ∂(B).graphMeasure,
      let ze' := graphRotate a.val R.symm ze
      (B).read (sectionRotate x a.val A hA (N (rowCell a)) u) ze =
        ∑ σ : Spins ze'.2.1.1, spinWeight R ze'.2.1.2.2 σ *
          (B).read u (ze'.1, withSpin ze'.2.1 σ, ze'.2.2) := by
  let G := graphRotationSubmodule (first := first) x F a hN hmargin A hA
  have hclosed : IsClosed (G : Set (SectionLp x (N (rowCell a)))) :=
    graphRotationSubmodule_closed (first := first) x F a hN hmargin A hA
  change u ∈ G
  refine Lp.induction (by simp) (fun v => v ∈ G) ?_ ?_ hclosed u
  · intro v s hs hν
    let I := indicatorMap (E := InternalSpace x (N (rowCell a))) hs hν.ne
    let V := G.comap I.toLinearMap
    have hV : IsClosed (V : Set (InternalSpace x (N (rowCell a)))) := hclosed.preimage I.continuous
    let W : Set (InternalSpace x (N (rowCell a))) := pairGenerators (first := first) x a hN
    have hgen : W ⊆ (V : Set (InternalSpace x (N (rowCell a)))) := by
      rintro _ ⟨⟨t, i⟩, rfl⟩
      change pairIndicator (first := first) x a hN t i hs hν.ne ∈ G
      have h := read_rotatePairIndicator (first := first) x F a hN hmargin A hA t i hs hν.ne
      rw [← sectionRotate_pairIndicator (first := first) x a hN A hA t i hs hν.ne] at h
      exact h
    have hW : Dense (Submodule.span ℂ W : Set (InternalSpace x (N (rowCell a)))) :=
      dense_pairGenerators (first := first) x a hN
    have hv : v ∈ V := closure_minimal (Submodule.span_le.mpr hgen) hV (hW v)
    exact hv
  · intro f g _ _ _ hf hg
    exact G.add_mem hf hg

section CurryRange

open QG.Recognition (sqRep sqCoe sqNorm sqInt)
open QG.Boson (WaveIndex waveMeasure)
open MovingCellCoefficients (State raw ofAdmissible ofAdmissible_raw)
open MovingCellSections (curry)
open private assemble assemble_ae lpCongr from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private fockAnalysis scalarFubini sumLpSq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellSections
open private equations_congr labelEmbedding rep_slice_memLp from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients

private def jointWaveArray (D : ℕ) (u : SectionLp x D) (i : MovingComplement.Index D) :
    lp (fun q : WaveIndex => Lp ℂ 2 (volume : Measure (Base × Shell q.1))) 2 :=
  ((lpCongr scalarFubini).trans assemble).symm
    (((fockAnalysis x).toContinuousLinearMap.compLpL 2 volume) (assemble.symm u i))

private theorem jointWaveArray_norm (D : ℕ) (u : SectionLp x D) (i : MovingComplement.Index D) :
    ‖jointWaveArray x D u i‖ = ‖assemble.symm u i‖ := by
  let L := (fockAnalysis x).toContinuousLinearMap
  let v := assemble.symm u i
  change ‖((lpCongr scalarFubini).trans assemble).symm (L.compLpL 2 volume v)‖ = ‖v‖
  rw [LinearIsometryEquiv.norm_map]
  have he : ∀ᵐ z ∂(volume : Measure Base), ‖(L.compLpL 2 volume v) z‖ = ‖v z‖ := by
    filter_upwards [L.coeFn_compLpL v] with z hz
    exact (congrArg norm hz).trans ((fockAnalysis x).norm_map (v z))
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

private theorem jointWaveArray_ae (D : ℕ) (u : SectionLp x D) (i : MovingComplement.Index D)
    (q : WaveIndex) :
    ∀ᵐ z ∂(volume : Measure Base), (fun k => jointWaveArray x D u i q (z, k)) =ᵐ[volume]
      fun k => x.F.wave q.1 (u z i) k q.2 := by
  let L := (fockAnalysis x).toContinuousLinearMap
  let v := assemble.symm u i
  let j := jointWaveArray x D u i
  let w := lpCongr scalarFubini j
  have hu : assemble (assemble.symm u) = u := LinearIsometryEquiv.apply_symm_apply _ _
  have hw : assemble w = L.compLpL 2 volume v := LinearIsometryEquiv.apply_symm_apply
    ((lpCongr scalarFubini).trans assemble) _
  have ho := assemble_ae w q
  rw [hw] at ho
  have hi := assemble_ae (assemble.symm u) i
  rw [hu] at hi
  filter_upwards [ho, hi, L.coeFn_compLpL v, BindingSourceFubini.ae_productFubini_coe (j q)]
    with z hz hzi hL hF
  have hC : (scalarFubini q (j q)) z =
      MovingCellInternal.travellingClass x q (u z i) := by
    change (L.compLpL 2 volume v) z q = (scalarFubini q (j q)) z at hz
    rw [← hz, hL, hzi]
    rfl
  exact hF.symm.trans (hC ▸ (RowTableSpectrum.sectors x).coordinate_ae q (u z i))

private def sectionRaw (D : ℕ) (u : SectionLp x D) (n : ℕ) (i : Internal) : Raw n :=
  if h : i.allowed D then fun z k σ => jointWaveArray x D u ⟨i, h⟩ ⟨n, σ⟩ (z, k)
  else 0

private theorem jointWaveArray_integral (D : ℕ) (u : SectionLp x D)
    (n : ℕ) (i : MovingComplement.Index D) :
    (∫ z : Base × Shell n, ∑ σ, ‖sectionRaw x D u n i.val z.1 z.2 σ‖ ^ 2) =
      ∑ σ, ‖jointWaveArray x D u i ⟨n, σ⟩‖ ^ 2 := by
  simp only [sectionRaw, dite_eq_left i.property]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    let f := jointWaveArray x D u i ⟨n, σ⟩
    have he : sqRep volume (⇑f) = f := Lp.ext (sqCoe (Lp.memLp f))
    exact (sqNorm (Lp.memLp f)).symm.trans (congrArg (fun v => ‖v‖ ^ 2) he)
  · exact fun σ _ => sqInt (Lp.memLp (jointWaveArray x D u i ⟨n, σ⟩))

private theorem sectionRaw_summable (D : ℕ) (u : SectionLp x D) :
    Summable (fun q : ℕ × Internal => ∫ z : Base × Shell q.1,
      ∑ σ, ‖sectionRaw x D u q.1 q.2 z.1 z.2 σ‖ ^ 2) := by
  let v := assemble.symm u
  let e : (Σ i : MovingComplement.Index D, ℕ) ≃ MovingCellCoefficients.Label D :=
    (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)
  let G (q : MovingCellCoefficients.Label D) := ∑ σ, ‖jointWaveArray x D u q.2 ⟨q.1, σ⟩‖ ^ 2
  have hs (i : MovingComplement.Index D) : HasSum (fun n => G (n, i)) (‖v i‖ ^ 2) := by
    rw [← jointWaveArray_norm x D u i]
    exact (sumLpSq (jointWaveArray x D u i)).sigma fun n => hasSum_fintype _
  have hG : Summable G := by
    apply e.summable_iff.mp
    refine (summable_sigma_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
      ⟨fun i => (hs i).summable, ?_⟩
    exact (sumLpSq v).summable.congr fun i => (hs i).tsum_eq.symm
  refine ((hasSum_extend_zero (labelEmbedding D).injective).mpr hG.hasSum).summable.congr ?_
  intro q
  by_cases h : q.2.allowed D
  · let t : MovingCellCoefficients.Label D := (q.1, ⟨q.2, h⟩)
    rw [show q = labelEmbedding D t from rfl, (labelEmbedding D).injective.extend_apply]
    exact (jointWaveArray_integral x D u t.1 t.2).symm
  · rw [Function.extend_apply' (f := labelEmbedding D), sectionRaw, dite_eq_right h]
    · simp
    · rintro ⟨j, hj⟩
      exact h ((congrArg Prod.snd hj) ▸ j.2.property)

/-- A Bochner section whose actual travelling waves satisfy the joint
support cut comes from the original admissible coefficient Hilbert sum. -/
theorem exists_curry_of_support {a : Cell} {first D : ℕ} (u : SectionLp x D)
    (hu : ∀ᵐ z ∂(volume : Measure Base), ∀ (i : MovingComplement.Index D) (n : ℕ),
      ∀ᵐ k ∂volume, ¬ (first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.enlarged z.1 z.2 n k c) →
        x.F.wave n (u z i) k = 0) :
    ∃ v : State a c first D, curry x v = u := by
  let g := sectionRaw x D u
  have hjoint (n : ℕ) (i : Internal) (σ : Spins n) :
      MemLp (fun z : Base × Shell n => g n i z.1 z.2 σ) 2 volume := by
    by_cases hi : i.allowed D
    · simpa only [g, sectionRaw, dite_eq_left hi] using
        Lp.memLp (jointWaveArray x D u ⟨i, hi⟩ ⟨n, σ⟩)
    · simp only [g, sectionRaw, dite_eq_right hi, Pi.zero_apply]
      exact MemLp.zero
  have hslice (n : ℕ) (i : MovingComplement.Index D) :
      ∀ᵐ z ∂(volume : Measure Base), g n i.val z =ᵐ[volume] x.F.wave n (u z i) := by
    filter_upwards [ae_all_iff.mpr (fun σ : Spins n => jointWaveArray_ae x D u i ⟨n, σ⟩)]
      with z hz
    refine (ae_all_iff.mpr hz).mono fun k hk => funext fun σ => ?_
    simpa only [g, sectionRaw, dite_eq_left i.property] using hk σ
  have hadm : Admissible a c first D g := by
    refine ⟨fun n i hi => dite_eq_right hi, ?_, hjoint, sectionRaw_summable x D u⟩
    intro n i
    by_cases hi : i.allowed D
    · let j : MovingComplement.Index D := ⟨i, hi⟩
      have heq := equations_congr (a := a) (first := first) (g := g n i)
        ((hslice n j).mono fun _ h => h.symm)
        (hu.mono fun z hz => ⟨(x.F.valid n (u z j)).2, hz j n⟩)
      have hm := ae_all_iff.mpr fun σ => BindingSourceFubini.ae_memLp_fibreSection (hjoint n i σ)
      filter_upwards [heq, hm] with z hz hL
      exact ⟨⟨hL, hz.1⟩, hz.2⟩
    · simp only [g, sectionRaw, dite_eq_right hi]
      exact Eventually.of_forall fun _ => ⟨⟨fun _ => MemLp.zero,
        fun _ => Eventually.of_forall fun _ _ => rfl,
        Eventually.of_forall fun k _ j => QG.Boson.screen_zero (k j)⟩,
        Eventually.of_forall fun _ _ => rfl⟩
  let v := ofAdmissible hadm
  refine ⟨v, Lp.ext ?_⟩
  have hv (i : MovingComplement.Index D) (n : ℕ) :
      ∀ᵐ z ∂(volume : Measure Base), raw v n i.val z =ᵐ[volume] g n i.val z := by
    filter_upwards [ae_all_iff.mpr (fun σ : Spins n => Measure.ae_ae_eq_curry_of_prod
      (ofAdmissible_raw hadm n i.val σ))] with z hz
    exact (ae_all_iff.mpr hz).mono fun _ h => funext h
  filter_upwards [MovingSectionSupport.curry_wave_ae x v,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun n => hv i n)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun n => hslice n i))] with z h1 h2 h3
  apply lp.ext
  funext i
  apply (RowTableSpectrum.sectors x).ext
  intro n
  exact (h1 i n).trans ((h2 i n).trans (h3 i n))

end CurryRange

open private travellingWave travellingWave_ae from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellInternal

private theorem wave_internalRotate {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {D : ℕ} (u : InternalSpace x D)
    (i : MovingComplement.Index D) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ,
      x.F.wave n (internalRotate x a A hA D u i) k σ =
        ∑ j : Fin (2 * i.1.2.2.1 + 1), conj (signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 j) *
          x.F.wave n (x.F.boost A (u (withMagnetic i j))) k σ := by
  let T := travellingWave x MovingShellRepresentative.shellRepresentatives n
  let w (j : Fin (2 * i.1.2.2.1 + 1)) :=
    conj (signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 j)
  let v (j : Fin (2 * i.1.2.2.1 + 1)) := x.F.boost A (u (withMagnetic i j))
  have hT : T (internalRotate x a A hA D u i) = ∑ j, w j • T (v j) := by
    rw [internalRotate_apply, map_sum]
    simp only [map_smul, w, v]
  have hl := travellingWave_ae x MovingShellRepresentative.shellRepresentatives n
    (internalRotate x a A hA D u i)
  have hr := ae_all_iff.mpr (fun j => travellingWave_ae x
    MovingShellRepresentative.shellRepresentatives n (v j))
  filter_upwards [hl, hr] with k hk hj σ
  change x.F.wave n (internalRotate x a A hA D u i) k σ = ∑ j, w j * x.F.wave n (v j) k σ
  rw [← hk, hT]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (congrFun (hj j) σ)

/-- Rotating a section of an admissible state gives the Bochner section of
another admissible state in the same cell. -/
theorem exists_curry_rotate {a : Cell} {first D : ℕ} (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v : MovingCellCoefficients.State a c first D) :
    ∃ v' : MovingCellCoefficients.State a c first D,
      MovingCellSections.curry x v' = sectionRotate x a A hA D (MovingCellSections.curry x v) := by
  let R := (restLift A hA).momentum
  let u := MovingCellSections.curry x v
  let P := vacancyIsometryTotals R.symm
  let T := sectionRotate x a A hA D u
  apply exists_curry_of_support x T
  have hc := (vacancyIsometryTotals_measurePreserving R.symm).quasiMeasurePreserving.ae
    (MovingSectionSupport.curry_wave_support x v)
  filter_upwards [sectionRotate_ae x a A hA u, hc] with z hz hcut i n
  let z' := P z
  let k' := vacancyShellIsometry R.symm n
  let w := u z'
  have hb := ae_all_iff.mpr fun j : Fin (2 * i.1.2.2.1 + 1) =>
    BindingSourceRotation.wave_boost_rest x.F A hA n (w (withMagnetic i j))
  have hu := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun j : Fin (2 * i.1.2.2.1 + 1) => hcut (withMagnetic i j) n)
  filter_upwards [wave_internalRotate x a A hA w i n, hb, hu] with k hL hB hU hnot
  have hnot' : ¬ (first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.enlarged z'.1 z'.2 n (k' k) c) :=
    fun h => hnot ⟨h.1, h.2.1, (enlarged_rotate c a R.symm z.1 z.2 n k).mp h.2.2⟩
  change x.F.wave n (T z i) k = 0
  change T z = internalRotate x a A hA D w at hz
  rw [hz]
  funext σ
  rw [hL σ]
  apply Finset.sum_eq_zero
  intro j _
  have hj := hB j σ
  change x.F.wave n (x.F.boost A (w (withMagnetic i j))) k σ =
    spinMix R (x.F.wave n (w (withMagnetic i j)) (k' k)) σ at hj
  have hzero : x.F.wave n (w (withMagnetic i j)) (k' k) = 0 := hU j hnot'
  rw [hj, hzero]
  simp [spinMix]

section Attachment

private abbrev Momenta (n h l : ℕ) := Shell n × Shell h × Shell l

private abbrev momentumMeasure (n h l : ℕ) : Measure (Momenta n h l) :=
  (volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)

def tripleRotate {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (q : Momenta n h l) : Momenta n h l :=
  (vacancyShellIsometry R n q.1, vacancyShellIsometry R h q.2.1,
    vacancyShellIsometry R l q.2.2)

private theorem tripleRotate_preserving (R : Space3 ≃ₗᵢ[ℝ] Space3) (n h l : ℕ) :
    MeasurePreserving (tripleRotate R) (momentumMeasure n h l) (momentumMeasure n h l) :=
  (vacancyShellIsometry_measurePreserving R n).prod
    ((vacancyShellIsometry_measurePreserving R h).prod (vacancyShellIsometry_measurePreserving R l))

/-- The extracted ordered shell coefficients inherit the inverse
physical rotation and the travelling spin sum. -/
theorem raw_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v v' : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    (hv : MovingCellSections.curry x v' = sectionRotate x a.val A hA (N (rowCell a))
      (MovingCellSections.curry x v)) (n l : ℕ) :
    let R := (restLift A hA).momentum
    ∀ᵐ q ∂momentumMeasure n a.val.hardCount l, ∀ t : Spins n, ∀ f : Spins l,
      raw x F a hN hmargin v' n l q t f =
        spinMix R (fun η => raw x F a hN hmargin v n l (tripleRotate R.symm q) η f) t := by
  let R := (restLift A hA).momentum
  let U := MovingCellSections.curry x v
  have H := (B).physicalLaw.quasiMeasurePreserving.ae
    (read_sectionRotate (first := first) x F a hN hmargin A hA U)
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  have hg := (ae_shell_iff (a := a.val)).mp H n l t f
  have hμ := (tripleRotate_preserving R.symm n a.val.hardCount l).quasiMeasurePreserving
  have hraw := ae_all_iff.mpr fun η : Spins n =>
    hμ.ae (raw_ae (first := first) x F a hN hmargin v η f)
  filter_upwards [hg, raw_ae (first := first) x F a hN hmargin v' t f, hraw] with q hq hv' hq'
  let e : Ordered a.val := (⟨n, q.1, t⟩, q.2.1, ⟨l, q.2.2, f⟩)
  let q' := tripleRotate R.symm q
  let e' : Ordered a.val := (⟨n, q'.1, t⟩, q'.2.1, ⟨l, q'.2.2, f⟩)
  have he : physical c a.val e' = graphRotate a.val R.symm (physical c a.val e) :=
    physical_rotate c a.val R.symm e
  change raw x F a hN hmargin v' n l q t f = ∑ η, spinWeight R t η *
    raw x F a hN hmargin v n l q' η f
  rw [hv', hv]
  change (B).read (sectionRotate x a.val A hA (N (rowCell a)) U) (physical c a.val e) = _
  change (B).read (sectionRotate x a.val A hA (N (rowCell a)) U) (physical c a.val e) =
    graphSpinRead R ((B).read U) (physical c a.val e) at hq
  rw [hq, graphSpinRead, ← he]
  refine Finset.sum_congr rfl fun η _ => congrArg (spinWeight R t η * ·) ?_
  exact (hq' η).symm

open MovingBlockSymmetrization
open private appendBlocks appendBlocks_apply appendBlocks_at index Indices
  appendMeasurableEquiv appendBlocks_preserving from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

private theorem spinWeight_toScalar (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (t : Spins n) :
    spinWeight R t (fun _ => sc) = if t = (fun _ => sc) then 1 else 0 := by
  have h (v : Component) : BindingSourceRotation.spinEntry R v sc = if v = sc then 1 else 0 := by
    rcases v with ⟨i, j⟩ | u <;> simp [BindingSourceRotation.spinEntry, sc]
  by_cases ht : t = fun _ => sc
  · subst t
    simp [spinWeight, h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
    rw [ite_eq_right ht]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, ite_eq_right hi])

private theorem spinWeight_append {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (s t : Spins n × Spins h × Spins l) :
    spinWeight R (appendBlocks n h l s) (appendBlocks n h l t) =
      spinWeight R s.1 t.1 * (spinWeight R s.2.1 t.2.1 * spinWeight R s.2.2 t.2.2) := by
  simp only [spinWeight, appendBlocks_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem appendBlocks_rotate {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (q : Momenta n h l) :
    vacancyShellIsometry R _ (appendBlocks n h l q) = appendBlocks n h l (tripleRotate R q) := by
  funext j
  obtain ⟨i, rfl⟩ := (index n h l).surjective j
  rcases i with i | (i | i) <;> simp [appendBlocks_at, tripleRotate]

private theorem spinMix_ordered {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (g : Momenta n h l → Spins n → Spins l → ℂ) (q : Momenta n h l)
    (hg : ∀ t f, f ≠ (fun _ => sc) → g q t f = 0)
    (t : Spins n) (s : Spins h) (f : Spins l) :
    spinMix R (orderedCoefficient g (appendBlocks n h l q)) (appendBlocks n h l (t, s, f)) =
      if s = (fun _ => sc) then spinMix R (fun η => g q η f) t else 0 := by
  unfold spinMix
  rw [← Equiv.sum_comp (appendBlocks n h l)]
  simp only [Fintype.sum_prod_type, spinWeight_append, orderedCoefficient, Equiv.symm_apply_apply]
  have he (η : Spins n) (s' : Spins h) (f' : Spins l) :
      spinWeight R t η * (spinWeight R s s' * spinWeight R f f') *
        (if s' = (fun _ => sc) then g q η f' else 0) =
      if f' = (fun _ => sc) then
        if s' = (fun _ => sc) then
          spinWeight R t η * (spinWeight R s (fun _ => sc) * spinWeight R f (fun _ => sc)) *
            g q η (fun _ => sc) else 0
      else 0 := by
    by_cases hφ : f' = (fun _ => sc)
    · subst f'
      by_cases hs : s' = (fun _ => sc)
      · subst s'
        simp
      · simp [hs]
    · simp [hφ, hg η f' hφ]
  simp_rw [he]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, spinWeight_toScalar]
  by_cases hs : s = (fun _ => sc)
  · by_cases hf : f = (fun _ => sc)
    · simp [hs, hf]
    · simp [hs, hf, hg _ _ hf]
  · simp [hs]

private theorem orderedCoefficient_rotate {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {g g' : Momenta n h l → Spins n → Spins l → ℂ}
    (he : ∀ᵐ q ∂momentumMeasure n h l, ∀ t f,
      g' q t f = spinMix R (fun η => g (tripleRotate R.symm q) η f) t)
    (hg : ∀ᵐ q ∂momentumMeasure n h l, ∀ t f, f ≠ (fun _ => sc) → g q t f = 0) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      orderedCoefficient g' k σ = spinMix R
        (orderedCoefficient g (vacancyShellIsometry R.symm _ k)) σ := by
  let A := appendMeasurableEquiv n h l
  have hA : MeasurePreserving A (momentumMeasure n h l) volume := appendBlocks_preserving n h l
  rw [← hA.map_eq, A.measurableEmbedding.ae_map_iff]
  filter_upwards [he, (tripleRotate_preserving R.symm n h l).quasiMeasurePreserving.ae hg]
    with q hq hf σ
  obtain ⟨⟨t, s, f⟩, rfl⟩ := (appendBlocks n h l).surjective σ
  change orderedCoefficient g' (appendBlocks n h l q) (appendBlocks n h l (t,s,f)) =
    spinMix R (orderedCoefficient g (vacancyShellIsometry R.symm _ (appendBlocks n h l q)))
      (appendBlocks n h l (t,s,f))
  rw [appendBlocks_rotate, spinMix_ordered R g _ hf]
  simp only [orderedCoefficient, Equiv.symm_apply_apply, hq]

private theorem spinMix_perm {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (v : Spins n → ℂ) (π : Equiv.Perm (Fin n)) (t : Spins n) :
    spinMix R v (t ∘ π) = spinMix R (fun η => v (η ∘ π)) t := by
  unfold spinMix
  rw [← Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl Component))]
  refine Finset.sum_congr rfl fun η _ => ?_
  change spinWeight R (t ∘ π) (η ∘ π) * v (η ∘ π) = spinWeight R t η * v (η ∘ π)
  rw [show spinWeight R (t ∘ π) (η ∘ π) = spinWeight R t η from
    Equiv.prod_comp π (fun i => BindingSourceRotation.spinEntry R (t i) (η i))]

private theorem assemble_rotate {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {g g' : Momenta n h l → Spins n → Spins l → ℂ}
    (he : ∀ᵐ q ∂momentumMeasure n h l, ∀ t f,
      g' q t f = spinMix R (fun η => g (tripleRotate R.symm q) η f) t)
    (hg : ∀ᵐ q ∂momentumMeasure n h l, ∀ t f, f ≠ (fun _ => sc) → g q t f = 0) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      assemble (orderedCoefficient g') k σ = spinMix R
        (assemble (orderedCoefficient g) (vacancyShellIsometry R.symm _ k)) σ := by
  have hp (π : Equiv.Perm (Fin (n + (h + l)))) :=
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae
      (orderedCoefficient_rotate R he hg)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  let w (π : Equiv.Perm (Fin (n + (h + l)))) (η : Spins (n + (h + l))) :=
    orderedCoefficient g (vacancyShellIsometry R.symm _ k ∘ π) (η ∘ π)
  change (symmetrization n h l : ℂ) *
    ((∑ π : Equiv.Perm (Fin (n + (h + l))), orderedCoefficient g' (k ∘ π) (σ ∘ π)) / _) =
    spinMix R (fun η => (symmetrization n h l : ℂ) * ((∑ π, w π η) / _)) σ
  have hπ (π : Equiv.Perm (Fin (n + (h + l)))) :
      orderedCoefficient g' (k ∘ π) (σ ∘ π) = spinMix R (w π) σ :=
    (hk π (σ ∘ π)).trans (spinMix_perm R _ π σ)
  simp only [hπ, spinMix, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun π _ => by ring

private theorem occupationSector_rotate {h : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {g g' : OccupationCoefficients h}
    (he : ∀ n l, ∀ᵐ q ∂momentumMeasure n h l, ∀ t f,
      g' n l q t f = spinMix R (fun η => g n l (tripleRotate R.symm q) η f) t)
    (hg : ∀ n l, ∀ᵐ q ∂momentumMeasure n h l, ∀ t f, f ≠ (fun _ => sc) → g n l q t f = 0)
    (d : ℕ) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      occupationSector g' d k σ =
        spinMix R (occupationSector g d (vacancyShellIsometry R.symm d k)) σ := by
  have hp (q : Counts h d) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      piece g' q k σ = spinMix R (piece g q (vacancyShellIsometry R.symm d k)) σ := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_rotate R (he n l) (hg n l)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  simp only [occupationSector, Finset.sum_apply, hk, spinMix, Finset.mul_sum]
  exact Finset.sum_comm

private theorem raw_fillScalar
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) (n l : ℕ) :
    ∀ᵐ q ∂momentumMeasure n a.val.hardCount l,
      ∀ t f, f ≠ (fun _ => sc) → raw x F a hN hmargin v n l q t f = 0 := by
  have H := MovingGraphScreens.physical_read_screens (first := first) x F a hN hmargin
    (MovingCellSections.curry x v) (n := n) (l := l)
  filter_upwards [H, ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
    raw_ae (first := first) x F a hN hmargin v t f] with q hq he t f hf
  exact (he t f).trans (hq.2 t f hf)

/-- The original full Fock attachment intertwines the rest rotation on
admissible moving states. -/
theorem attach_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin)
    (v v' : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    (hv : MovingCellSections.curry x v' = sectionRotate x a.val A hA (N (rowCell a))
      (MovingCellSections.curry x v)) :
    MovingPhysicalAttachment.attach x F a hN hmargin ho v' =
      x.F.boost A (MovingPhysicalAttachment.attach x F a hN hmargin ho v) := by
  let w := MovingPhysicalAttachment.attach x F a hN hmargin ho v
  let w' := MovingPhysicalAttachment.attach x F a hN hmargin ho v'
  let R := (restLift A hA).momentum
  change w' = x.F.boost A w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (x.F.boost A w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (raw x F a hN hmargin v) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho v) d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (raw x F a hN hmargin v') d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho v') d
  have hO := occupationSector_rotate R
    (raw_rotate (first := first) x F a hN hmargin A hA v v' hv)
    (raw_fillScalar (first := first) x F a hN hmargin v) d
  filter_upwards [(vacancyShellIsometry_measurePreserving R.symm d).quasiMeasurePreserving.ae hL,
    hR, hO, BindingSourceRotation.wave_boost_rest x.F A hA d w] with k hl hr ho hb
  funext σ
  change x.F.wave d w (vacancyShellIsometry R.symm d k) =
    occupationSector (raw x F a hN hmargin v) d (vacancyShellIsometry R.symm d k) at hl
  exact (congrFun hr σ).trans ((ho σ).trans ((congrArg (fun u => spinMix R u σ) hl).symm.trans
    (hb σ).symm))

/-- Every proper rest rotation maps the actual attached moving-cell
range into itself. -/
theorem attach_mapsTo (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin) :
    Set.MapsTo (x.F.boost A)
      (Set.range (MovingPhysicalAttachment.attach (first := first) x F a hN hmargin ho))
      (Set.range (MovingPhysicalAttachment.attach (first := first) x F a hN hmargin ho)) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨v', hv⟩ := exists_curry_rotate x A hA v
  exact ⟨v', attach_rotate (first := first) x F a hN hmargin A hA ho v v' hv⟩

end Attachment

end QG.Scalar.Binding.MovingAttachmentRotation
