import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! Reflection of the measured polygon chart and the mate of the actual
packed physical slot. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonMate

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly (PackedWave PackedMate)
open QG.Scalar.Microscopic.PhysicalPolygonPolarization (profile_mass)
open QG.Scalar.Binding (vacancyFock_wave_mate)
open QG.Scalar.Binding.RowMate (projection_commutes mateOp)
open QG.Scalar.Scattering (wave_extensionality)
open private pull leftInverse from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

section Chart

variable {c : Constants} {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
  {shape : Shape41 → Order} (A : QG.Canonical.PolygonView.Chart s μ shape)

private theorem rotate_neg (g : Mat3) (v : Space3) : rotate g (-v) = -rotate g v := by
  unfold rotate
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private theorem legs_reflect (a : Row) (t : ℝ) :
    legs (shape (reflect A.mirror a).shape) (reflect A.mirror a) t = -legs (shape a.shape) a t := by
  funext j
  change _ • (-a.momentum - -a.scalar) + t • rotate a.frame (shape (A.mirror a.shape) j) = _
  have hsub : -a.momentum - -a.scalar = -(a.momentum - a.scalar) := by abel
  rw [A.mirroredShape, Pi.neg_apply, rotate_neg, hsub, smul_neg, smul_neg]
  change _ = -((16 : ℝ)⁻¹ • (a.momentum - a.scalar) + t • rotate a.frame (shape a.shape j))
  abel

theorem momenta_reflect {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    A.momenta (reflect A.mirror a) = -A.momenta a := by
  apply Prod.ext
  · change legs _ _ (A.scale (reflect A.mirror a)) = -(legs _ _ (A.scale a))
    rw [(A.reflected odd a ha).2.1, legs_reflect]
  · rfl

private theorem height_reflect (a : Row) :
    height (shape (reflect A.mirror a).shape) (reflect A.mirror a) = height (shape a.shape) a := by
  funext t
  unfold height
  rw [legs_reflect A]
  simp only [Pi.neg_apply, norm_neg]

theorem factor_reflect_of_density {odd : Bool} {a : Row} (ha : a ∈ A.domain odd)
    (hDensity : A.density (A.mirror a.shape) = A.density a.shape) (n : ℕ) :
    A.factor c odd n (reflect A.mirror a) = A.factor c odd n a := by
  unfold Chart.factor jacobian
  rw [(A.reflected odd a ha).2.1, height_reflect A, show (reflect A.mirror a).shape = A.mirror a.shape
    from rfl, hDensity]

private theorem unit_neg (u : Space3) : unit (-u) = -unit u := by
  change ‖-u‖⁻¹ • (-u) = -(‖u‖⁻¹ • u)
  rw [norm_neg, smul_neg]

private theorem cross_neg_left (u v : Space3) : cross (-u) v = -cross u v := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private theorem cross_neg_right (u v : Space3) : cross u (-v) = -cross u v := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private def axis (k w : Space3) : Space3 :=
  unit (w - (⟪k,w⟫_ℝ / ‖k‖^2) • k)

private theorem axis_neg_left (k w : Space3) : axis (-k) w = axis k w := by
  rw [axis, axis, inner_neg_left, norm_neg, neg_div, neg_smul, smul_neg, neg_neg]

private theorem axis_neg_right (k w : Space3) : axis k (-w) = -axis k w := by
  have h (u : Space3) : -w - -u = -(w-u) := by abel
  rw [axis, axis, inner_neg_right, neg_div, neg_smul, h, unit_neg]

private def tensor (k w : Space3) (τ : Axis × Axis) : ℝ :=
  let u := axis k w
  let v := cross (unit k) u
  (u τ.1 * u τ.2 - v τ.1 * v τ.2) / Real.sqrt 2

private theorem tensor_neg_left (k w : Space3) (τ : Axis × Axis) : tensor (-k) w τ = tensor k w τ := by
  simp [tensor, axis_neg_left, unit_neg, cross_neg_left]

private theorem tensor_neg_right (k w : Space3) (τ : Axis × Axis) : tensor k (-w) τ = tensor k w τ := by
  simp [tensor, axis_neg_right, cross_neg_right]

theorem polarization_reflect {odd : Bool} {a : Row} (ha : a ∈ A.domain odd)
    (j : Fin 16) (τ : Axis × Axis) :
    A.polarization (reflect A.mirror a) j τ = A.polarization a j τ := by
  change tensor ((A.momenta (reflect A.mirror a)).1 j)
    (rotate a.frame (A.pole (A.mirror a.shape) j)) τ = tensor ((A.momenta a).1 j)
      (rotate a.frame (A.pole a.shape j)) τ
  rw [momenta_reflect A ha]
  change tensor (-((A.momenta a).1 j)) _ τ = _
  rcases A.reflectedPole a.shape j with h | h
  · rw [h, tensor_neg_left]
  · rw [h, rotate_neg, tensor_neg_left, tensor_neg_right]

theorem profile_reflect {odd : Bool} {a : Row} (ha : a ∈ A.domain odd)
    (τ : Fin 16 → Axis × Axis) :
    A.profile odd (reflect A.mirror a) τ = A.profile odd a τ := by
  unfold Chart.profile
  simp_rw [polarization_reflect A ha]
  change _ * (if odd then A.scalarWave (-a.scalar) else 1) = _
  rw [A.scalarProfile.2.1]

private theorem profile_nonzero {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    ∃ τ, A.profile odd a τ ≠ 0 := by
  by_contra hz
  push Not at hz
  have hm := profile_mass A ha
  simp only [hz, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, Finset.sum_const_zero] at hm
  cases odd
  · norm_num at hm
  · exact (pow_ne_zero 2 (A.scalarSupport a ha)) (by simpa using hm.symm)

private theorem scalar_neg_preserving (odd : Bool) :
    MeasurePreserving (fun ξ : Space3 => -ξ) (scalarMeasure odd) (scalarMeasure odd) := by
  cases odd
  · refine ⟨measurable_neg, ?_⟩
    simp [scalarMeasure, Measure.map_dirac' measurable_neg]
  · simpa [scalarMeasure] using Measure.measurePreserving_neg (volume : Measure Space3)

private instance (odd : Bool) : SFinite (scalarMeasure odd) := by
  cases odd <;> unfold scalarMeasure <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> infer_instance

variable [SigmaFinite μ]

private def rowsOnPatch (odd : Bool) : Measure Row :=
  μ.prod (volume.prod (volume.prod ((volume.restrict A.patch).prod (scalarMeasure odd))))

private theorem rowsOnPatch_eq (odd : Bool) :
    rowsOnPatch A odd = (rows μ odd).restrict {a | a.shape ∈ A.patch} := by
  have h : {a : Row | a.shape ∈ A.patch} =
      ((univ : Set Mat3) ×ˢ (univ : Set Space3) ×ˢ (univ : Set ℝ) ×ˢ A.patch ×ˢ (univ : Set Space3)) := by
    ext a
    simp [Row.shape]
  rw [h]
  simp only [rowsOnPatch, rows, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem reflect_rowsOnPatch (odd : Bool) :
    MeasurePreserving (reflect A.mirror) (rowsOnPatch A odd) (rowsOnPatch A odd) :=
  (MeasurePreserving.id μ).prod ((Measure.measurePreserving_neg volume).prod
    ((MeasurePreserving.id volume).prod (A.mirrorVolume.prod (scalar_neg_preserving odd))))

omit [SigmaFinite μ] in
private theorem reflect_involutive : Function.Involutive (reflect A.mirror) := by
  intro a
  rcases a with ⟨g,k,ζ,y,ξ⟩
  simp [reflect, Row.frame, Row.momentum, Row.energy, Row.shape, Row.scalar, A.reflection y]

omit [SigmaFinite μ] in
private theorem reflect_domain_preimage (odd : Bool) :
    (reflect A.mirror) ⁻¹' A.domain odd = A.domain odd := by
  ext a
  constructor
  · intro ha
    exact reflect_involutive A a ▸ (A.reflected odd _ ha).1
  · exact fun ha => (A.reflected odd a ha).1

theorem reflect_rows (odd : Bool) :
    MeasurePreserving (reflect A.mirror) ((rows μ odd).restrict (A.domain odd))
      ((rows μ odd).restrict (A.domain odd)) := by
  have hp : A.domain odd ⊆ {a | a.shape ∈ A.patch} := fun _ ha => A.domainPatch odd _ ha
  have hr : (rowsOnPatch A odd).restrict (A.domain odd) = (rows μ odd).restrict (A.domain odd) := by
    rw [rowsOnPatch_eq, Measure.restrict_restrict (A.measurableDomain odd), inter_eq_left.mpr hp]
  rw [← hr]
  refine ⟨(reflect_rowsOnPatch A odd).measurable, ?_⟩
  have h := ((reflect_rowsOnPatch A odd).restrict_preimage (A.measurableDomain odd)).map_eq
  rwa [reflect_domain_preimage A odd] at h

private theorem momentaNeg_preserving (odd : Bool) :
    MeasurePreserving (fun p : CarrierMomenta => -p) (momenta odd) (momenta odd) :=
  (volume_preserving_pi (f := fun _ : Fin 16 => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg _)).prod (scalar_neg_preserving odd)

omit [SigmaFinite μ] in
private theorem image_momenta_neg (odd : Bool) :
    (fun p : CarrierMomenta => -p) ⁻¹' (A.momenta '' A.domain odd) = A.momenta '' A.domain odd := by
  ext p
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨reflect A.mirror a, (A.reflected odd _ ha).1, by rw [momenta_reflect A ha, he, neg_neg]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨reflect A.mirror a, (A.reflected odd _ ha).1, momenta_reflect A ha⟩

/-- The chart's change of variables and its relative measure-preserving
mirror force the Jacobian to agree on reflected rows almost everywhere. -/
theorem jacobian_reflect_ae (odd : Bool)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    ∀ᵐ a ∂(rows μ odd).restrict (A.domain odd),
      jacobianWeight A (reflect A.mirror a) = jacobianWeight A a := by
  let ν := (rows μ odd).restrict (A.domain odd)
  let R := reflect A.mirror
  let W := jacobianWeight A
  let N := fun p : CarrierMomenta => -p
  let M := (momenta odd).restrict (A.momenta '' A.domain odd)
  have hR : MeasurePreserving R ν ν := reflect_rows A odd
  have hN : MeasurePreserving N M M := by
    have h := (momentaNeg_preserving odd).restrict_preimage (A.measurable odd).1
    change MeasurePreserving N ((momenta odd).restrict (N ⁻¹' (A.momenta '' A.domain odd))) M at h
    simpa only [show N ⁻¹' (A.momenta '' A.domain odd) = A.momenta '' A.domain odd from
      image_momenta_neg A odd] using h
  have hW : Measure.map R (ν.withDensity W) = ν.withDensity (W ∘ R) := by
    have hW₁ := withDensity_congr_ae hJ.ae_eq_mk
    have hW₂ := withDensity_congr_ae (hR.quasiMeasurePreserving.ae hJ.ae_eq_mk)
    rw [hW₁]
    change _ = ν.withDensity (fun a => W (R a))
    rw [hW₂]
    ext S hS
    rw [Measure.map_apply hR.measurable hS, withDensity_apply _ (hR.measurable hS), withDensity_apply _ hS]
    have hl := hR.setLIntegral_comp_preimage hS (hJ.measurable_mk.comp hR.measurable)
    have hRR : ∀ a, R (R a) = a := reflect_involutive A
    simpa only [Function.comp_apply, hRR] using hl
  let ρ := ν.withDensity (W ∘ R)
  have hF : Measure.map A.momenta (ν.withDensity W) = M := A.changeOfVariables.choose_spec.2 odd |>.2
  have hm : Measurable A.momenta := (A.measurable odd).2.2
  have hd (g : Row → ℝ≥0∞) : ∀ᵐ a ∂ν.withDensity g, a ∈ A.domain odd :=
    (withDensity_absolutelyContinuous ν g).ae_le (ae_restrict_mem (A.measurableDomain odd))
  have hComm : A.momenta ∘ R =ᵐ[ν.withDensity W] N ∘ A.momenta :=
    (hd W).mono fun _ ha => momenta_reflect A ha
  have hF' : Measure.map A.momenta ρ = M := by
    change Measure.map A.momenta (ν.withDensity (W ∘ R)) = M
    rw [← hW]
    calc
      _ = Measure.map (A.momenta ∘ R) (ν.withDensity W) := Measure.map_map hm hR.measurable
      _ = Measure.map (N ∘ A.momenta) (ν.withDensity W) := Measure.map_congr hComm
      _ = Measure.map N (Measure.map A.momenta (ν.withDensity W)) := (Measure.map_map hN.measurable hm).symm
      _ = M := by rw [hF, hN.map_eq]
  have read_inverse (g : Row → ℝ≥0∞) :
      Measure.map (A.read odd) (Measure.map A.momenta (ν.withDensity g)) = ν.withDensity g := by
    have h : A.read odd ∘ A.momenta =ᵐ[ν.withDensity g] id :=
      (hd g).mono fun _ ha => A.recovers ha
    rw [Measure.map_map (A.measurable odd).2.1 hm, Measure.map_congr h, Measure.map_id]
  have hEq : ρ = ν.withDensity W := by
    calc
      _ = Measure.map (A.read odd) (Measure.map A.momenta ρ) := (read_inverse (W ∘ R)).symm
      _ = Measure.map (A.read odd) (Measure.map A.momenta (ν.withDensity W)) := by rw [hF', hF]
      _ = _ := read_inverse W
  let : SigmaFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> infer_instance
  let : SigmaFinite ν := by dsimp [ν, rows]; infer_instance
  exact (withDensity_eq_iff_of_sigmaFinite (hJ.comp_quasiMeasurePreserving hR.quasiMeasurePreserving) hJ).mp hEq

/-- The density factor itself is reflected almost everywhere on each
ordered row domain, as a consequence of the measured chart. -/
theorem density_reflect_ae (odd : Bool)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    ∀ᵐ a ∂(rows μ odd).restrict (A.domain odd),
      A.density (A.mirror a.shape) = A.density a.shape := by
  filter_upwards [jacobian_reflect_ae A odd hJ, ae_restrict_mem (A.measurableDomain odd)] with a h ha
  have hA := A.reflected odd a ha
  have he := congrArg ENNReal.toReal h
  simp only [jacobianWeight, ENNReal.toReal_ofReal (jacobian_pos A hA.1).le,
    ENNReal.toReal_ofReal (jacobian_pos A ha).le] at he
  have hderiv : 0 < deriv (height (shape a.shape) a) (A.scale a) := by
    obtain ⟨δ, hδ, hd⟩ := A.changeOfVariables
    exact hδ.trans_le ((hd odd).1 a ha).2
  have hs := (A.regular odd a ha).2.2.2.2.2.2.2.2.1
  unfold jacobian at he
  rw [hA.2.1, height_reflect A] at he
  exact mul_right_cancel₀ (pow_ne_zero 44 hs.ne') ((div_left_inj' hderiv.ne').mp he)

omit [SigmaFinite μ] in
private theorem insert_reflect {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ}
    (k : Shell n) :
    insertMomenta c odd (A.momenta (reflect A.mirror a)) (-k) =
      -insertMomenta c odd (A.momenta a) k := by
  rw [momenta_reflect A ha]
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp [insertMomenta, smul_neg]
    · intro i
      simp [insertMomenta, smul_neg]
  · intro j
    simp [insertMomenta]

end Chart

private theorem shellNeg_preserving (n : ℕ) : MeasurePreserving (fun k : Shell n => -k) volume volume :=
  volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg _)

section Packed

variable {c : Constants} {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s} (D : Insertion P)

/-- Each actual packed slot range is invariant under the physical mate. -/
def ReducingSlots : Prop :=
  ∀ z, MapsTo (mate x) (range (D.slotInsertion z)) (range (D.slotInsertion z))

/-- Invariance of the actual slot range is sufficient: orthogonality and
involution give the mate identity of its projection on every input. -/
theorem part_mate (hReduce : ReducingSlots D) (z : Slot) (v : x.H.E) :
    D.part z (mate x v) = mate x (D.part z v) := by
  have hRange : range (D.part z) = range (D.slotInsertion z) := by
    apply subset_antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨u, rfl⟩
      refine ⟨D.slotInsertion z u, ?_⟩
      change D.slotInsertion z ((D.slotInsertion z).toContinuousLinearMap.adjoint (D.slotInsertion z u)) = _
      rw [leftInverse]
  have hp := D.part_projection z
  have hm := hReduce z
  rw [← hRange] at hm
  exact projection_commutes x.θ.boundary.symmetry (D.part z) ⟨hp.2, hp.1⟩ hm v

/-- The one field of `PackedWave` used in the mate comparison.
No occupation or full-sector identity is needed for this step. -/
def PackedOrdered : Prop :=
  ∀ odd z (u : (D.space z).E), ∀ᵐ a ∂rows P.frame.μ odd,
    a ∈ P.polygonChart.domain odd →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ, P.polygonChart.factor c odd n a •
      orderedWave odd n (D.slotInsertion z u) (P.polygonChart.momenta a) k j τ =
      if P.polygonChart.armAt a.shape = arm z then
        P.polygonChart.profile odd a τ • x.F.wave n (D.read z u (coordinatesOnly a)) k j else 0

theorem packedOrdered_of_wave (h : PackedWave D) : PackedOrdered D := h.ordered

private theorem view_ordered (hPacked : PackedOrdered D) (odd : Bool) (z : Slot) (v : x.H.E) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ, P.polygonChart.factor c odd n a •
      orderedWave odd n (D.part z v) (P.polygonChart.momenta a) k j τ =
      if P.polygonChart.armAt a.shape = arm z then
        P.polygonChart.profile odd a τ • x.F.wave n (D.view z v (coordinatesOnly a)) k j else 0 := by
  rw [D.part_apply]
  exact hPacked odd z (pull D v z)

private theorem wave_mate_ordered
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd))) (u : x.H.E) (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
      ∀ᵐ k : Shell n ∂volume, ∀ j τ,
        orderedWave odd n (mate x u) (P.polygonChart.momenta (reflect P.polygonChart.mirror a)) (-k) j τ =
        conj (orderedWave odd n u (P.polygonChart.momenta a) k j τ) := by
  have h := ((shellNeg_preserving (16 + scalarCount odd + n)).quasiMeasurePreserving.ae
    (vacancyFock_wave_mate x.F x.θ.boundary.symmetry u (16 + scalarCount odd + n)))
  have h := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (P.polygonChart.momenta '' P.polygonChart.domain odd)).ae h)
  filter_upwards [chart_pull_ae P.polygonChart (hJ odd) h] with a ha hd
  filter_upwards [ha hd] with k hk j τ
  unfold orderedWave
  rw [insert_reflect P.polygonChart hd]
  exact (congrFun hk (insertSpins odd τ j)).trans (by simp [QG.Boson.mateSector])

/-- On an ordered row in the actual slot arm, the physical mate on the
inserted field induces the same mate on the residual Fock coefficient. -/
theorem ordered_mate (hPacked : PackedOrdered D) (hReduce : ReducingSlots D)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (odd : Bool) (z : Slot) (v : x.H.E) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd → P.polygonChart.armAt a.shape = arm z →
      D.view z (mate x v) (coordinatesOnly (reflect P.polygonChart.mirror a)) =
        mate x (D.view z v (coordinatesOnly a)) := by
  let A := P.polygonChart
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hm := view_ordered D hPacked odd z (mate x v)
  have ha := (ae_restrict_iff' (A.measurableDomain odd)).mpr hm
  have hLeft := (ae_restrict_iff' (A.measurableDomain odd)).mp
    ((reflect_rows A odd).quasiMeasurePreserving.ae ha)
  have hWave := ae_all_iff.mpr (wave_mate_ordered hJ (D.part z v) odd)
  have hDen := (ae_restrict_iff' (A.measurableDomain odd)).mp (density_reflect_ae A odd (hJ odd))
  filter_upwards [hLeft, view_ordered D hPacked odd z v, hWave, hDen] with a hLeft hRight hWave hDen hd hArm
  have hReflect := A.reflected odd a hd
  have hArm' : A.armAt (reflect A.mirror a).shape = arm z := hReflect.2.2.trans hArm
  obtain ⟨τ, hτ⟩ := profile_nonzero A hd
  apply wave_extensionality x.F
  intro n
  suffices h : ∀ᵐ k : Shell n ∂volume,
      x.F.wave n (D.view z (mate x v) (coordinatesOnly (reflect A.mirror a))) (-k) =
      x.F.wave n (mate x (D.view z v (coordinatesOnly a))) (-k) by
    filter_upwards [(shellNeg_preserving n).quasiMeasurePreserving.ae h] with k hk
    simpa only [neg_neg] using hk
  have hLeft := (shellNeg_preserving n).quasiMeasurePreserving.ae
    (hLeft hd n)
  have hRes := (shellNeg_preserving n).quasiMeasurePreserving.ae
    (vacancyFock_wave_mate x.F x.θ.boundary.symmetry (D.view z v (coordinatesOnly a)) n)
  filter_upwards [hLeft, hRight hd n, hWave n hd, hRes] with k hLeft hRight hWave hRes
  funext j
  have hl := hLeft j τ
  have hr := hRight j τ
  have hw := hWave j τ
  have hρ := congrFun hRes j
  rw [part_mate D hReduce] at hl
  rw [ite_eq_left hArm', factor_reflect_of_density A hd (hDen hd), profile_reflect A hd, hw] at hl
  rw [ite_eq_left hArm] at hr
  have hrc := congrArg conj hr
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal] at hl hrc
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hτ)
  change x.F.wave n (mate x (D.view z v (coordinatesOnly a))) (-k) j = _ at hρ
  exact hl.symm.trans (hrc.trans (by rw [hρ]; simp only [QG.Boson.mateSector, neg_neg]; rfl))

/-- The actual compressed read has the scalar fiber and slot arm at
each nonzero coefficient, in the original product measure. -/
def PackedSupport : Prop :=
  ∀ z v, ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
    D.view z v (g,k,ζ,y) ≠ 0 →
      P.polygonChart.armAt y = arm z ∧ P.polygonChart.hasScalarFiber g k ζ y

/-- The checked closed slot profiles supply the support of the actual
packed views, through the original packed inclusion. -/
theorem packedSupport_of_profiles
    {admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop}
    (profiles : ∀ z, PhysicalPolygonSlotGram.SlotProfile D admitted z) :
    PackedSupport D := by
  intro z v
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let u := pull D v z
  have h := (profiles z).source (PhysicalPolygonRowClosure.includePacked D z u)
  change ∀ᵐ q ∂polygonMeasure P.frame.μ,
    PhysicalPolygonRowClosure.read D z (PhysicalPolygonRowClosure.includePacked D z u) q ≠ 0 →
      P.polygonChart.armAt q.2.2.2 = arm z ∧
        P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2 at h
  rw [PhysicalPolygonRowClosure.read_includePacked] at h
  exact (Measure.ae_ae_of_ae_prod h).mono fun _ hg =>
    (Measure.ae_ae_of_ae_prod hg).mono fun _ hk => Measure.ae_ae_of_ae_prod hk

open private rowWithScalar scalarWeight from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonColumn
open QG.Scalar.Microscopic.PhysicalPolygonColumn (scalar_fiber_lintegral)

private theorem fiber_ne_zero (q : PhysicalPolygonRead.Base)
    (h : P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (scalarMeasure (P.polygonChart.oddShape q.2.2.2)).restrict
      {ξ | rowWithScalar q ξ ∈ P.polygonChart.domain (P.polygonChart.oddShape q.2.2.2)} ≠ 0 := by
  intro hz
  have hm := scalar_fiber_lintegral P.polygonChart q _ h rfl
  rw [hz, lintegral_zero_measure] at hm
  exact zero_ne_one hm

private theorem fiber_point (q : PhysicalPolygonRead.Base)
    (h : P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2) :
    ∃ ξ, rowWithScalar q ξ ∈ P.polygonChart.domain (P.polygonChart.oddShape q.2.2.2) := by
  by_contra hn
  apply fiber_ne_zero q h
  have hz : {ξ | rowWithScalar q ξ ∈ P.polygonChart.domain (P.polygonChart.oddShape q.2.2.2)} = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun ξ hξ => hn ⟨ξ, hξ⟩
  rw [hz, Measure.restrict_empty]

private theorem fiber_reflected (g : Mat3) (k : Space3) (ζ : ℝ) (y : Shape41)
    (h : P.polygonChart.hasScalarFiber g (-k) ζ (P.polygonChart.mirror y)) :
    P.polygonChart.hasScalarFiber g k ζ y := by
  let A := P.polygonChart
  unfold Chart.hasScalarFiber at h ⊢
  rw [A.reflectedOdd y] at h
  ext ξ
  have hm : (g,k,ζ,y,ξ) ∈ A.domain (A.oddShape y) ↔
      (g,-k,ζ,A.mirror y,-ξ) ∈ A.domain (A.oddShape y) := by
    have he := Set.ext_iff.mp (reflect_domain_preimage A (A.oddShape y)) (g,k,ζ,y,ξ)
    exact he.symm
  change _ ∈ A.domain _ ↔ _
  rw [hm]
  change -ξ ∈ {ξ | (g,-k,ζ,A.mirror y,ξ) ∈ A.domain (A.oddShape y)} ↔ _
  rw [h]
  cases A.oddShape y
  · simp
  · change (P.polygonChart.scalarWave (-ξ) ≠ 0) ↔ (P.polygonChart.scalarWave ξ ≠ 0)
    rw [P.polygonChart.scalarProfile.2.1 ξ]

private theorem fiber_patch (g : Mat3) (k : Space3) (ζ : ℝ) (y : Shape41)
    (h : P.polygonChart.hasScalarFiber g k ζ y) : y ∈ P.polygonChart.patch := by
  obtain ⟨ξ,hξ⟩ := fiber_point (g,k,ζ,y) h
  exact P.polygonChart.domainPatch _ _ hξ

private theorem source_reflected (g : Mat3) (k : Space3) (ζ : ℝ) (y : Shape41) (z : Slot)
    (h : P.polygonChart.armAt (P.polygonChart.mirror y) = arm z ∧
      P.polygonChart.hasScalarFiber g (-k) ζ (P.polygonChart.mirror y)) :
    P.polygonChart.armAt y = arm z ∧ P.polygonChart.hasScalarFiber g k ζ y := by
  have hf := fiber_reflected g k ζ y h.2
  obtain ⟨ξ, hξ⟩ := fiber_point (g,k,ζ,y) hf
  exact ⟨(P.polygonChart.reflected _ _ hξ).2.2.symm.trans h.1, hf⟩

private theorem ae_rows_unpack {odd : Bool} {Q : Row → Prop}
    (h : ∀ᵐ a ∂rows P.frame.μ odd, Q a) :
    ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      ∀ᵐ ξ ∂scalarMeasure odd, Q (g,k,ζ,y,ξ) := by
  exact (Measure.ae_ae_of_ae_prod h).mono fun _ hg =>
    (Measure.ae_ae_of_ae_prod hg).mono fun _ hk =>
      (Measure.ae_ae_of_ae_prod hk).mono fun _ hζ => Measure.ae_ae_of_ae_prod hζ

/-- The exact additional representative condition outside the two
measured mirror patches. The original read is already zero there almost
everywhere by its scalar-fiber support. -/
def ReflectedOffPatch : Prop :=
  ∀ z v, ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
    y ∉ P.polygonChart.patch → D.view z v (g,-k,ζ,P.polygonChart.mirror y) = 0

/-- A nonsingular whole-space mirror supplies the off-patch
representative condition from ordinary packed support. -/
theorem reflectedOffPatch_of_quasiMeasurePreserving (hSupport : PackedSupport D)
    (hMirror : MeasureTheory.Measure.QuasiMeasurePreserving P.polygonChart.mirror volume volume) :
    ReflectedOffPatch D := by
  intro z v
  let A := P.polygonChart
  refine (hSupport z v).mono fun g hg => ?_
  refine ((Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hg).mono
    fun k hk => ?_
  refine hk.mono fun ζ hζ => ?_
  refine (hMirror.ae hζ).mono fun y hy hOff => ?_
  by_contra hne
  have hm := fiber_patch g (-k) ζ (A.mirror y) (hy hne).2
  exact hOff (A.reflection y ▸ A.mirrorPatch hm)

private theorem equality_of_supported_rows (hPacked : PackedOrdered D) (hReduce : ReducingSlots D)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (z : Slot) (v : x.H.E) :
    ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      P.polygonChart.armAt y = arm z → P.polygonChart.hasScalarFiber g k ζ y →
      D.view z (mate x v) (g,-k,ζ,P.polygonChart.mirror y) = mate x (D.view z v (g,k,ζ,y)) := by
  have hRows (odd : Bool) := ae_rows_unpack (ordered_mate D hPacked hReduce hJ odd z v)
  filter_upwards [ae_all_iff.mpr hRows] with g hg
  filter_upwards [ae_all_iff.mpr hg] with k hk
  filter_upwards [ae_all_iff.mpr hk] with ζ hζ
  filter_upwards [ae_all_iff.mpr hζ] with y hy hArm hFiber
  let A := P.polygonChart
  let q : PhysicalPolygonRead.Base := (g,k,ζ,y)
  let E := {ξ | rowWithScalar q ξ ∈ A.domain (A.oddShape y)}
  have hE : MeasurableSet E :=
    (A.measurableDomain _).preimage (by unfold rowWithScalar; fun_prop)
  have hNotZero : (scalarMeasure (A.oddShape y)).restrict E ≠ 0 := fiber_ne_zero q hFiber
  have hGood : ∀ᵐ ξ ∂(scalarMeasure (A.oddShape y)).restrict E,
      D.view z (mate x v) (g,-k,ζ,A.mirror y) = mate x (D.view z v (g,k,ζ,y)) :=
    (ae_restrict_iff' hE).mpr ((hy (A.oddShape y)).mono fun _ h hd => h hd hArm)
  let : NeZero ((scalarMeasure (A.oddShape y)).restrict E) := ⟨hNotZero⟩
  exact (hGood.exists).choose_spec

/-- On the chart patch, the canonical equality follows from the
published relative measure preservation of the mirror. -/
theorem packed_mate_on_patch (hPacked : PackedOrdered D) (hReduce : ReducingSlots D)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hSupport : PackedSupport D) (z : Slot) (v : x.H.E) :
    ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume, y ∈ P.polygonChart.patch →
      D.view z (mate x v) (g,-k,ζ,P.polygonChart.mirror y) = mate x (D.view z v (g,k,ζ,y)) := by
  let A := P.polygonChart
  have hLeft := hSupport z (mate x v)
  have hRight := hSupport z v
  have hEq := equality_of_supported_rows D hPacked hReduce hJ z v
  filter_upwards [hLeft, hRight, hEq] with g hgL hgR hgE
  have hgL' := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hgL
  filter_upwards [hgL', hgR, hgE] with k hkL hkR hkE
  filter_upwards [hkL, hkR, hkE] with ζ hζL hζR hζE
  have hm := (A.mirrorVolume.quasiMeasurePreserving.ae
    (ae_restrict_of_ae hζL))
  have hm := (ae_restrict_iff' A.openPatch.measurableSet).mp hm
  filter_upwards [hm, hζR, hζE] with y hyL hyR hyE hPatch
  by_cases hne : D.view z v (g,k,ζ,y) ≠ 0
  · exact hyE (hyR hne).1 (hyR hne).2
  · rw [not_ne_iff.mp hne]
    change _ = mateOp x.θ.boundary.symmetry 0
    rw [map_zero]
    by_contra hL
    have hs := source_reflected g k ζ y z (hyL hPatch hL)
    rw [hyE hs.1 hs.2, not_ne_iff.mp hne] at hL
    exact hL (map_zero (mateOp x.θ.boundary.symmetry))

/-- The canonical packed-view mate, with the off-patch contract
stated for the literal original representatives. -/
theorem packed_mate (hPacked : PackedOrdered D) (hReduce : ReducingSlots D)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hSupport : PackedSupport D)
    (hOff : ReflectedOffPatch D) : PackedMate D := by
  intro z v
  have h := packed_mate_on_patch D hPacked hReduce hJ hSupport z v
  filter_upwards [h, hOff z (mate x v), hSupport z v] with g hg hgOff hgSupport
  filter_upwards [hg, hgOff, hgSupport] with k hk hkOff hkSupport
  filter_upwards [hk, hkOff, hkSupport] with ζ hζ hζOff hζSupport
  filter_upwards [hζ, hζOff, hζSupport] with y hy hyOff hySupport
  change D.view z (mate x v) (g,-k,ζ,P.polygonChart.mirror y) = mate x (D.view z v (g,k,ζ,y))
  by_cases hyP : y ∈ P.polygonChart.patch
  · exact hy hyP
  · have hzero : D.view z v (g,k,ζ,y) = 0 := by
      by_contra hn
      exact hyP (fiber_patch g k ζ y (hySupport hn).2)
    rw [hyOff hyP, hzero]
    exact (map_zero (mateOp x.θ.boundary.symmetry)).symm

/-- For the literal representatives the off-patch vanishing is also
necessary once the original read is supported on its scalar fiber. -/
theorem reflectedOffPatch_of_packedMate (hSupport : PackedSupport D) (hMate : PackedMate D) :
    ReflectedOffPatch D := by
  intro z v
  have h := hMate z (mate x v)
  have hv : mate x (mate x v) = v := x.θ.boundary.symmetry.involutive v
  rw [hv] at h
  filter_upwards [h, hSupport z (mate x v)] with g hg hgs
  filter_upwards [hg, hgs] with k hk hks
  filter_upwards [hk, hks] with ζ hζ hζs
  filter_upwards [hζ, hζs] with y hy hys hyOff
  have hz : D.view z (mate x v) (g,k,ζ,y) = 0 := by
    by_contra hn
    exact hyOff (fiber_patch g k ζ y (hys hn).2)
  change D.view z v (g,-k,ζ,P.polygonChart.mirror y) = mate x (D.view z (mate x v) (g,k,ζ,y)) at hy
  rw [hy, hz]
  exact map_zero (mateOp x.θ.boundary.symmetry)

end Packed

end QG.Scalar.Microscopic.PhysicalPolygonMate
