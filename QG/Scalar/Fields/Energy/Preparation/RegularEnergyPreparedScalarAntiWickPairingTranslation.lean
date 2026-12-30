import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairing
import QG.Boson.WhiteActions

/-! Transport on the surviving Fock fibre for spatial conjugation of the
whole two-leg anti-Wick form. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson Recognition

variable {H : Hilbert}

def regularPairingSpaceUnitary (S : Sectors H) (h : ℝ) (hh : 0 < h) (y : Space3) :
    Unitary H H :=
  (freeOrbit (S.fock h) hh).V (0, y)

theorem regularPairingSpaceUnitary_joint (S : Sectors H) (h : ℝ) (hh : 0 < h) :
    Continuous (fun z : Space3 × H.E => regularPairingSpaceUnitary S h hh z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hy : Continuous fun y : Space3 => regularPairingSpaceUnitary S h hh y z.2 :=
    ((freeOrbit (S.fock h) hh).strong z.2).comp (continuous_const.prodMk continuous_id)
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (continuous_snd.continuousAt (x := z))
  have h₂ := tendsto_iff_dist_tendsto_zero.mp ((hy.comp continuous_fst).continuousAt (x := z))
  refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_)
    (by simpa only [zero_add] using h₁.add h₂)
  calc
    _ ≤ dist (regularPairingSpaceUnitary S h hh w.1 w.2) (regularPairingSpaceUnitary S h hh w.1 z.2) +
        dist (regularPairingSpaceUnitary S h hh w.1 z.2) (regularPairingSpaceUnitary S h hh z.1 z.2) :=
      dist_triangle _ _ _
    _ = _ := by
      rw [(regularPairingSpaceUnitary S h hh w.1).isometry.dist_eq]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem regularPairingSpaceUnitary_memLp (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (a : RegularSpatialColumn H) :
    MemLp (fun y => regularPairingSpaceUnitary S h hh y (a y)) 2 volume := by
  apply (Lp.memLp a).congr_norm
  · have hid : AEStronglyMeasurable (id : Space3 → Space3) (volume : Measure Space3) :=
      continuous_id.aestronglyMeasurable
    let G : Space3 → Space3 × H.E := fun y => (y, a y)
    let F : Space3 × H.E → H.E := fun z => regularPairingSpaceUnitary S h hh z.1 z.2
    have ha : AEStronglyMeasurable G (volume : Measure Space3) :=
      hid.prodMk (Lp.aestronglyMeasurable a)
    have hF : Continuous F := regularPairingSpaceUnitary_joint S h hh
    change AEStronglyMeasurable (F ∘ G) (volume : Measure Space3)
    exact hF.comp_aestronglyMeasurable ha
  · exact ae_of_all _ fun y => ((regularPairingSpaceUnitary S h hh y).norm_map (a y)).symm

/-- Translate each surviving fibre in its own spatial variable. The
original spatial Lebesgue norm is preserved. -/
def regularPairingSpaceLift (S : Sectors H) (h : ℝ) (hh : 0 < h) :
    RegularSpatialColumn H →ₗᵢ[ℂ] RegularSpatialColumn H where
  toFun a := (regularPairingSpaceUnitary_memLp S h hh a).toLp
    (fun y => regularPairingSpaceUnitary S h hh y (a y))
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(regularPairingSpaceUnitary_memLp S h hh (a+b)).coeFn_toLp,
      (regularPairingSpaceUnitary_memLp S h hh a).coeFn_toLp,
      (regularPairingSpaceUnitary_memLp S h hh b).coeFn_toLp,
      Lp.coeFn_add a b,
      Lp.coeFn_add ((regularPairingSpaceUnitary_memLp S h hh a).toLp _)
        ((regularPairingSpaceUnitary_memLp S h hh b).toLp _)] with y h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, map_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(regularPairingSpaceUnitary_memLp S h hh (c • a)).coeFn_toLp,
      (regularPairingSpaceUnitary_memLp S h hh a).coeFn_toLp,
      Lp.coeFn_smul c a,
      Lp.coeFn_smul c ((regularPairingSpaceUnitary_memLp S h hh a).toLp _)] with y h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, h₄, Pi.smul_apply, RingHom.id_apply, map_smul]
  norm_map' a := by
    change ‖(regularPairingSpaceUnitary_memLp S h hh a).toLp
      (fun y => regularPairingSpaceUnitary S h hh y (a y))‖ = ‖a‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
      (regularPairingSpaceUnitary_memLp S h hh a).aestronglyMeasurable (Lp.aestronglyMeasurable a)
    exact ae_of_all _ fun y => (regularPairingSpaceUnitary S h hh y).norm_map (a y)

theorem regularPairingSpaceLift_ae (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (a : RegularSpatialColumn H) :
    regularPairingSpaceLift S h hh a =ᵐ[volume] fun y => regularPairingSpaceUnitary S h hh y (a y) :=
  (regularPairingSpaceUnitary_memLp S h hh a).coeFn_toLp

/-- Both input columns are translated on the surviving Fock fibre before
applying the fixed coherent middle. -/
def regularTransportedPairOperator (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (M : Op H) (A B : H.E →L[ℂ] RegularSpatialColumn H) : Op H :=
  let V := (regularPairingSpaceLift S h hh).toContinuousLinearMap
  regularSpatialPairOperator M (V.comp A) (V.comp B)

/-- Spatial matrix element of the fully translated two-leg form. -/
theorem regularTransportedPairOperator_entry (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (M : Op H) (A B : H.E →L[ℂ] RegularSpatialColumn H) (u v : H.E) :
    ⟪u, regularTransportedPairOperator S h hh M A B v⟫_ℂ =
      ∫ y : Space3, ⟪regularPairingSpaceUnitary S h hh y (A u y),
        M (regularPairingSpaceUnitary S h hh y (B v y))⟫_ℂ := by
  rw [regularTransportedPairOperator, regularSpatialPairOperator_entry]
  apply integral_congr_ae
  filter_upwards [regularPairingSpaceLift_ae S h hh (A u), regularPairingSpaceLift_ae S h hh (B v)]
    with y hy hz
  change ⟪regularPairingSpaceLift S h hh (A u) y,
     M (regularPairingSpaceLift S h hh (B v) y)⟫_ℂ = _
  rw [hy, hz]

/-- Equivalently the original analysis columns are paired through the
spatially conjugated middle. -/
theorem regularTransportedPairOperator_conjugated_entry (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (M : Op H) (A B : H.E →L[ℂ] RegularSpatialColumn H) (u v : H.E) :
    ⟪u, regularTransportedPairOperator S h hh M A B v⟫_ℂ =
      ∫ y : Space3, ⟪A u y, (regularPairingSpaceUnitary S h hh y).symm
        (M (regularPairingSpaceUnitary S h hh y (B v y)))⟫_ℂ := by
  rw [regularTransportedPairOperator_entry]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    let U := regularPairingSpaceUnitary S h hh y
    change ⟪U (A u y), M (U (B v y))⟫_ℂ = ⟪A u y, U.symm (M (U (B v y)))⟫_ℂ
    rw [← U.inner_map_map (A u y) (U.symm (M (U (B v y)))), U.apply_symm_apply]

/-- The two operators agree exactly when the difference of their middle
matrix elements vanishes on every pair of analysis columns. -/
theorem regularTransportedPairOperator_eq_iff (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (M : Op H) (A B : H.E →L[ℂ] RegularSpatialColumn H) :
    regularTransportedPairOperator S h hh M A B = regularSpatialPairOperator M A B ↔
      ∀ u v, (∫ y : Space3, ⟪A u y, (regularPairingSpaceUnitary S h hh y).symm
        (M (regularPairingSpaceUnitary S h hh y (B v y)))⟫_ℂ) =
          ∫ y : Space3, ⟪A u y, M (B v y)⟫_ℂ := by
  constructor
  · intro hEq u v
    rw [← regularTransportedPairOperator_conjugated_entry, ← regularSpatialPairOperator_entry, hEq]
  · intro hEq
    ext v
    apply ext_inner_left ℂ
    intro u
    rw [regularTransportedPairOperator_conjugated_entry, regularSpatialPairOperator_entry]
    exact hEq u v

/-- Commutation with the physical spatial unitary on the right analysis
fibres suffices for equality with the fixed-middle operator. -/
theorem regularTransportedPairOperator_eq_of_commute (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (M : Op H) (A B : H.E →L[ℂ] RegularSpatialColumn H)
    (hM : ∀ v, ∀ᵐ y : Space3 ∂volume,
      M (regularPairingSpaceUnitary S h hh y (B v y)) =
        regularPairingSpaceUnitary S h hh y (M (B v y))) :
    regularTransportedPairOperator S h hh M A B = regularSpatialPairOperator M A B := by
  apply (regularTransportedPairOperator_eq_iff S h hh M A B).mpr
  intro u v
  apply integral_congr_ae
  filter_upwards [hM v] with y hy
  rw [hy, LinearIsometryEquiv.symm_apply_apply]

private theorem regularPairingSpaceUnitary_label (y : Space3) (f : Amp) :
    DS.translate y f = spaceAmp y f := by
  funext k a
  simp only [DS.translate, spaceAmp, cis, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
    mul_neg, neg_mul]
  rw [real_inner_comm k y]

/-- The spatial unitary on the surviving fibre translates the normalized
coherent label on the same Fock space. -/
theorem regularPairingSpaceUnitary_coherent (S : Sectors H) (h : ℝ) (hh : 0 < h)
    (y : Space3) {f : Amp} (hf : Amplitude f) :
    let F := S.fock h
    regularPairingSpaceUnitary S h hh y (F.D f F.o) = F.D (DS.translate y f) F.o := by
  intro F
  change (freeOrbit F hh).V (0, y) (S.displacement f F.o) =
    S.displacement (DS.translate y f) F.o
  rw [regularPairingSpaceUnitary_label, S.space_displacement hh y hf, (freeOrbit F hh).spectral,
    vacuum_character]

end QG.Scalar.Fields
