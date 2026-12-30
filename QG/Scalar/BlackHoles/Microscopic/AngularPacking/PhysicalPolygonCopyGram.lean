import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyColumns
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSignedGram

/-! Fixed-energy Gram for the two mate signs and the whole placed columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Opening Live Feed polygonMeasure)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonCopyGram

open private shape_memLp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private tensor from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyColumns
open private placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private opening_geometry from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  {A : Chart s μ shape} {p : Packed s}

private inductive Digit (p : Packed s)
  | live (a : Fin 2) (e : PartnerFrame.Signs) (i : Σ j, Fin (p.size j))
  | spent (a : Fin 3) (e : PartnerFrame.Signs) (t : Option ℕ)

private def digit (M : Shapes A p) : Digit p → Shape41 → ℂ
  | .live a e i => M.live a e i.1 i.2
  | .spent a e t => M.spent a e t

private theorem digit_memLp (M : Shapes A p) (i : Digit p) : MemLp (digit M i) 2 volume := by
  cases i with
  | live a e i =>
    have h := M.liveLaw a e i.1 i.2
    exact shape_memLp (h.1 0).continuous h.2.2.1
  | spent a e t =>
    have h := M.spentLaw a e t
    exact shape_memLp (h.1 0).continuous h.2.2.1

private theorem digit_orthogonal (M : Shapes A p) {i j : Digit p} (hne : i ≠ j) :
    Disjoint (tsupport (digit M i)) (tsupport (digit M j)) := by
  refine disjoint_left.mpr ?_
  intro y hi hj
  cases i with
  | live a e i =>
    have ⟨ha, he, _, _⟩ := (M.liveLaw a e i.1 i.2).2.2.2.1 y hi
    cases j with
    | live b f j =>
      have ⟨hb, hf, _, _⟩ := (M.liveLaw b f j.1 j.2).2.2.2.1 y hj
      have hab := Arm.live.inj (ha.symm.trans hb)
      have hef := he.symm.trans hf
      clear ha hb he hf
      subst b f
      exact disjoint_left.mp ((M.liveLaw a e i.1 i.2).2.2.2.2 j.1 j.2 (fun hij =>
        hne (congrArg (Digit.live a e) hij))) hi hj
    | spent b f j =>
      exact Arm.noConfusion (ha.symm.trans ((M.spentLaw b f j).2.2.2 y hj).1)
  | spent a e i =>
    have ⟨ha, he, _, _⟩ := (M.spentLaw a e i).2.2.2 y hi
    cases j with
    | live b f j =>
      exact Arm.noConfusion (ha.symm.trans ((M.liveLaw b f j.1 j.2).2.2.2.1 y hj).1)
    | spent b f j =>
      have ⟨hb, hf, _, _⟩ := (M.spentLaw b f j).2.2.2 y hj
      obtain ⟨rfl, rfl⟩ := Arm.spent.inj (ha.symm.trans hb)
      cases he.symm.trans hf
      exact hne rfl

private theorem digit_gram (M : Shapes A p) (i j : Digit p) :
    (∫ y, conj (digit M i y) * digit M j y) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]
    have hn : (∫ y, ‖digit M i y‖ ^ 2) = 1 := by
      cases i with
      | live a e i => exact (M.liveLaw a e i.1 i.2).2.1
      | spent a e t => exact (M.spentLaw a e t).2.1
    rw [hn, Complex.ofReal_one]
  · rw [ite_eq_right hij]
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun y => by
      by_cases hi : digit M i y = 0
      · simp [hi]
      · have hj : digit M j y = 0 := not_ne_iff.mp fun hn =>
          disjoint_left.mp (digit_orthogonal M hij) (subset_tsupport _ hi) (subset_tsupport _ hn)
        simp [hj]

private def SlotIndex (p : Packed s) : Slot → Type
  | .resident .. => Σ j, Fin (p.size j)
  | .departed .. => Unit

private instance (z : Slot) : Fintype (SlotIndex p z) := by
  cases z <;> unfold SlotIndex <;> infer_instance

private def position (z : Slot) (e : PartnerFrame.Signs) : SlotIndex p z → Digit p :=
  match z with
  | .resident a _ _ => Digit.live a e
  | .departed a t => fun _ => Digit.spent a e t

private def weight (d : Mesh s) (z : Slot) (j : Fin p.n) (ζ : ℝ) : SlotIndex p z → ℂ :=
  match z with
  | .resident .. => fun i => waveGram (p.v i.1 i.2) (p.key j) * p.pulse i.1 ζ
  | .departed _ t => fun _ => clockLeave d t ζ * p.key j ζ

private theorem expand (M : Shapes A p) (d : Mesh s) (z : Slot) (e : PartnerFrame.Signs)
    (j : Fin p.n) (ζ : ℝ) (y : Shape41) :
    EmissionRadial.slotWave M d z e j ζ y =
      ∑ i : SlotIndex p z, weight d z j ζ i * digit M (position z e i) y := by
  cases z
  · simp only [EmissionRadial.slotWave, Shapes.liveWave, SlotIndex, weight, digit, position]
    rw [Fintype.sum_sigma]
  · simp [EmissionRadial.slotWave, SlotIndex, weight, digit, position]

private theorem forward_gram (M N : Shapes A p) (d : Mesh s) (z z' : Slot)
    (e e' : PartnerFrame.Signs) (j j' : Fin p.n) (ζ : ℝ) :
    (∫ y, conj (EmissionRadial.slotWave M d z e j ζ y) *
      EmissionRadial.slotWave M d z' e' j' ζ y) =
    (∫ y, conj (EmissionRadial.slotWave N d z e j ζ y) *
      EmissionRadial.slotWave N d z' e' j' ζ y) := by
  let a := weight d z j ζ
  let b := weight d z' j' ζ
  let d₁ := position (p := p) z e
  let d₂ := position (p := p) z' e'
  have hIntegral (M : Shapes A p) (i : SlotIndex p z) (l : SlotIndex p z') :
      Integrable (fun y => conj (a i) * b l * (conj (digit M (d₁ i) y) * digit M (d₂ l) y)) volume := by
    have h₁ := digit_memLp M (d₁ i)
    have hc : MemLp (fun y => conj (digit M (d₁ i) y)) 2 volume :=
      h₁.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable h₁.aestronglyMeasurable)
        (ae_of_all _ fun _ => (Complex.norm_conj _).symm)
    exact (memLp_one_iff_integrable.mp (hc.fun_mul (digit_memLp M (d₂ l)))).const_mul _
  have compute (M : Shapes A p) :
      (∫ y, conj (EmissionRadial.slotWave M d z e j ζ y) *
        EmissionRadial.slotWave M d z' e' j' ζ y) =
      ∑ i, ∑ l, conj (a i) * b l * (if d₁ i = d₂ l then 1 else 0) := by
    have he (y : Shape41) : conj (EmissionRadial.slotWave M d z e j ζ y) *
        EmissionRadial.slotWave M d z' e' j' ζ y =
      ∑ i, ∑ l, conj (a i) * b l * (conj (digit M (d₁ i) y) * digit M (d₂ l) y) := by
      rw [expand, expand, map_sum, Finset.sum_mul]
      simp only [map_mul, Finset.mul_sum, a, b, d₁, d₂]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hIntegral M i l))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun l _ => hIntegral M i l)]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, digit_gram]
  exact (compute M).trans (compute N).symm

/-- At each fixed energy the two whole signed slot families have the
same Gram for any shape assignment on the same chart and radial packing. -/
theorem signed_shape_gram (M N : Shapes A p) (d : Mesh s) (z z' : Slot)
    (e e' : PartnerFrame.Signs) (j j' : Fin p.n) (r r' : Bool) (ζ : ℝ) :
    (∫ y, conj (EmissionSpace.signed M d z e j r ζ y) * EmissionSpace.signed M d z' e' j' r' ζ y) =
    (∫ y, conj (EmissionSpace.signed N d z e j r ζ y) * EmissionSpace.signed N d z' e' j' r' ζ y) := by
  cases r <;> cases r'
  · exact forward_gram M N d z z' e e' j j' ζ
  · exact ((PhysicalAdmittedColours.slot_mate_orthogonal M d z z' e e' j j' ζ ζ).2).trans
      ((PhysicalAdmittedColours.slot_mate_orthogonal N d z z' e e' j j' ζ ζ).2).symm
  · have hswap (M : Shapes A p) :
        (∫ y, conj (EmissionSpace.signed M d z e j true ζ y) * EmissionSpace.signed M d z' e' j' false ζ y) =
          conj (∫ y, conj (EmissionSpace.signed M d z' e' j' false ζ y) *
            EmissionSpace.signed M d z e j true ζ y) := by
      rw [← integral_conj]
      simp only [map_mul, starRingEnd_self_apply, mul_comm]
    rw [hswap M, hswap N]
    exact congrArg conj (((PhysicalAdmittedColours.slot_mate_orthogonal M d z' z e' e j' j ζ ζ).2).trans
      ((PhysicalAdmittedColours.slot_mate_orthogonal N d z' z e' e j' j ζ ζ).2).symm)
  · have hrev (M : Shapes A p) :
        (∫ y, conj (EmissionSpace.signed M d z e j true ζ y) * EmissionSpace.signed M d z' e' j' true ζ y) =
          conj (∫ y, conj (EmissionRadial.slotWave M d z (flipSpatial e) j ζ y) *
            EmissionRadial.slotWave M d z' (flipSpatial e') j' ζ y) := by
      rw [← integral_conj]
      simp only [EmissionSpace.signed, ite_true, Chart.timeReverse,
        PhysicalPolygonCopyShapes.slotWave_mirror, map_mul, starRingEnd_self_apply]
    rw [hrev M, hrev N, forward_gram M N d z z' (flipSpatial e) (flipSpatial e') j j' ζ]

section Physical

open PhysicalPolygonRead (Coefficients)
open PhysicalPolygonResidualSupport (Windows)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius} {price : Body.Calibration b}
  (S : PhysicalStationaryOpening.Family B) (q : Live B)

local notation "O" => S.table.atKey q

/-- One admissible residual and one whole signed slot at the selected key. -/
structure Index (G : Feed price O) where
  residual : Mat3 × Space3 → x.H.E
  allowed : EmissionSpace.Residual x price q.val (O).frame.μ (O).initial (O).d.partner
    G.bodies.τ G.bodies.C residual
  slot : Slot
  signs : PartnerFrame.Signs
  key : Fin (O).packed.n
  reverse : Bool

variable {S q}

def Index.wave {G : Feed price (S.table.atKey q)} (i : Index S q G) (k : ℕ) : ℝ → Shape41 → ℂ :=
  EmissionSpace.signed ((PhysicalPolygonCopyShapes.selected S q).shapes k) (O).d i.slot i.signs
    i.key i.reverse

def Index.Placed {G : Feed price (S.table.atKey q)}
    (i : Index S q G) (k : ℕ) (u : x.H.E) : Prop :=
  EmissionSpace.Placed x (O).polygonChart (i.wave k) i.residual u

private theorem integral_eq_of_fixed_shape {μ : Measure Mat3} [SFinite μ]
    {h g : PhysicalPolygonRead.Base → ℂ}
    (hh : Integrable h (polygonMeasure μ)) (hg : Integrable g (polygonMeasure μ))
    (he : ∀ F P ζ, (∫ y, h (F,P,ζ,y)) = ∫ y, g (F,P,ζ,y)) :
    (∫ q, h q ∂polygonMeasure μ) = ∫ q, g q ∂polygonMeasure μ := by
  unfold polygonMeasure at hh hg ⊢
  rw [integral_prod _ hh, integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hh.prod_right_ae, hg.prod_right_ae] with F hh hg
  rw [integral_prod _ hh, integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hh.prod_right_ae, hg.prod_right_ae] with P hh hg
  rw [integral_prod _ hh, integral_prod _ hg]
  exact integral_congr_ae (ae_of_all _ fun ζ => he F P ζ)

private theorem coefficient_gram {G : Feed price (S.table.atKey q)} (i j : Index S q G) (k l : ℕ)
    {U V U' V' : Coefficients O}
    (hU : ⇑U =ᵐ[polygonMeasure (O).frame.μ] tensor i.residual (i.wave k))
    (hV : ⇑V =ᵐ[polygonMeasure (O).frame.μ] tensor j.residual (j.wave k))
    (hU' : ⇑U' =ᵐ[polygonMeasure (O).frame.μ] tensor i.residual (i.wave l))
    (hV' : ⇑V' =ᵐ[polygonMeasure (O).frame.μ] tensor j.residual (j.wave l)) :
    ⟪U, V⟫_ℂ = ⟪U', V'⟫_ℂ := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let H (a : ℕ) (t : PhysicalPolygonRead.Base) :=
    ⟪tensor i.residual (i.wave a) t, tensor j.residual (j.wave a) t⟫_ℂ
  have hA : (fun t => ⟪U t,V t⟫_ℂ) =ᵐ[polygonMeasure (O).frame.μ] H k := by
    filter_upwards [hU, hV] with t h₁ h₂
    exact congrArg₂ (inner ℂ) h₁ h₂
  have hB : (fun t => ⟪U' t,V' t⟫_ℂ) =ᵐ[polygonMeasure (O).frame.μ] H l := by
    filter_upwards [hU', hV'] with t h₁ h₂
    exact congrArg₂ (inner ℂ) h₁ h₂
  rw [L2.inner_def, L2.inner_def, integral_congr_ae hA, integral_congr_ae hB]
  apply integral_eq_of_fixed_shape ((L2.integrable_inner (𝕜 := ℂ) U V).congr hA)
    ((L2.integrable_inner (𝕜 := ℂ) U' V').congr hB)
  intro F P ζ
  simp only [H, tensor, inner_smul_left, inner_smul_right, ← mul_assoc, integral_mul_const]
  apply congrArg (· * ⟪i.residual (F,P),j.residual (F,P)⟫_ℂ)
  simpa only [Index.wave, mul_comm] using (signed_shape_gram
    ((PhysicalPolygonCopyShapes.selected S q).shapes k) ((PhysicalPolygonCopyShapes.selected S q).shapes l)
    (O).d i.slot j.slot i.signs j.signs i.key j.key i.reverse j.reverse ζ)

/-- All placements of the tensor family preserve its entire complex Gram
through a change of depth, with the original residuals unchanged. -/
theorem placed_gram {G : Feed price (S.table.atKey q)}
    (hw : Windows q.val G.bodies.C) (i j : Index S q G) (k l : ℕ)
    {u v u' v' : x.H.E} (hu : i.Placed k u) (hv : j.Placed k v)
    (hu' : i.Placed l u') (hv' : j.Placed l v') :
    ⟪u,v⟫_ℂ = ⟪u',v'⟫_ℂ := by
  obtain ⟨U, y, hU, hC, hy⟩ := PhysicalPolygonCopyColumns.exists_column S q G hw
    i.allowed k i.slot i.signs i.key i.reverse
  obtain ⟨V, t, hV, hD, ht⟩ := PhysicalPolygonCopyColumns.exists_column S q G hw
    j.allowed k j.slot j.signs j.key j.reverse
  obtain ⟨U', y', hU', hC', hy'⟩ := PhysicalPolygonCopyColumns.exists_column S q G hw
    i.allowed l i.slot i.signs i.key i.reverse
  obtain ⟨V', t', hV', hD', ht'⟩ := PhysicalPolygonCopyColumns.exists_column S q G hw
    j.allowed l j.slot j.signs j.key j.reverse
  have C := PhysicalAdmittedSignedGram.orderedCoordinates_of_key S q
  have hpair := PhysicalPolygonOccupationScreen.hTag (O).polygonChart c
  obtain ⟨hPole, _, hJ⟩ := opening_geometry S.charts S.copy (late S.charts S.floor q) (S.atKey q)
  rw [placed_unique C hu hy, placed_unique C hv ht, placed_unique C hu' hy', placed_unique C hv' ht']
  rw [PhysicalPolygonSlotGram.column_inner _ (fun odd n _ _ => hpair odd n) hJ hPole hC hD,
    PhysicalPolygonSlotGram.column_inner _ (fun odd n _ _ => hpair odd n) hJ hPole hC' hD']
  exact coefficient_gram i j k l hU hV hU' hV'

end Physical

end QG.Scalar.Microscopic.PhysicalPolygonCopyGram
