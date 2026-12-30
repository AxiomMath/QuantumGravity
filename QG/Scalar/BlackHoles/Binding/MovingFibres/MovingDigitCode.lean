import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The full digit register embeds isometrically in an eligible physical moving-cell
attachment. Its basis columns share a compact profile normalized in Lebesgue `L²` on hard
energy and centre momentum. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Binding.MovingDigitCode

open MovingCellCoefficients (Label sector)
open private Equations literalFibre_read pack_rep packSector packSector_norm rep from
  QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients

private abbrev Base := MovingCellCoefficients.Base

private theorem dyad_pos (a : Cell) : 0 < r a.dyad := by
  unfold r
  positivity

private def collar (a : Cell) : ℝ := (r a.dyad)^(-1/4:ℝ) + (r a.dyad)^(-2:ℝ)

/-- At large dyads the first mesh band is nonempty and lies too low for
any coefficient to meet the enlarged hard-energy cut. -/
theorem firstCell_noEnlarged (c : Constants) (a : Cell) (hindex : a.index = 0) (hdyad : 6 ≤ a.dyad) :
    a.band.Nonempty ∧ ∀ d P n (k : Shell n), ¬ a.enlarged d P n k c := by
  have hR : 64 ≤ r a.dyad := calc
    (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
    _ ≤ r a.dyad := pow_le_pow_right₀ (by norm_num) hdyad
  have hRone : 1 ≤ r a.dyad := by linarith
  have hstepPos := Real.rpow_pos_of_pos (dyad_pos a) (-2 : ℝ)
  have hstepLe := Real.rpow_le_one_of_one_le_of_nonpos hRone (show (-2 : ℝ) ≤ 0 by norm_num)
  have hzero : edge a 0 = r a.dyad / 5 := by
    simp only [edge, Nat.cast_zero, zero_mul, add_zero]
    exact min_eq_right (by linarith)
  have hone : edge a 1 ≤ r a.dyad / 5 + 1 := by
    unfold edge
    norm_num only [Nat.cast_one, one_mul]
    exact (min_le_right _ _).trans (by linarith)
  refine ⟨?_, ?_⟩
  · rw [Cell.band, hindex, Set.nonempty_Ico, hzero]
    change r a.dyad / 5 < edge a 1
    unfold edge
    norm_num only [Nat.cast_one, one_mul]
    exact lt_min (by linarith) (by linarith)
  · have hmid : a.mid ≤ r a.dyad / 5 + 1 / 2 := by
      rw [Cell.mid, hindex, hzero]
      change (r a.dyad / 5 + edge a 1) / 2 ≤ _
      linarith
    have hquarter := Real.rpow_le_one_of_one_le_of_nonpos hRone
      (show (-1 / 4 : ℝ) ≤ 0 by norm_num)
    intro d P n k h
    have henergy := (abs_le.mp h.2.1).2
    have hhard := h.1.1
    linarith

private def patchRadius (a : Cell) : ℝ :=
  min (a.mid - r a.dyad / 4) (min (3 * r a.dyad - a.mid) (min (collar a) (r a.dyad / 1000))) / 2

private theorem patchRadius_pos (a : Cell) (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad)) :
    0 < patchRadius a := by
  unfold patchRadius collar
  exact half_pos (lt_min (sub_pos.mpr ha.1) (lt_min (sub_pos.mpr ha.2)
    (lt_min (add_pos (Real.rpow_pos_of_pos (dyad_pos a) _) (Real.rpow_pos_of_pos (dyad_pos a) _))
      (div_pos (dyad_pos a) (by norm_num)))))

/-- The shared closed base ball is centred at the literal cell midpoint
and at zero centre momentum. -/
def patch (a : Cell) : Set Base := Metric.closedBall (a.mid, 0) (patchRadius a)

theorem patch_compact (a : Cell) : IsCompact (patch a) := isCompact_closedBall _ _

private theorem patch_volume_pos (a : Cell) (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad)) :
    0 < volume (patch a) := Metric.measure_closedBall_pos volume (a.mid, 0) (patchRadius_pos a ha)

private theorem patch_volume_ne_top (a : Cell) : volume (patch a) ≠ ⊤ := measure_closedBall_lt_top.ne

/-- The literal enlarged cut holds throughout the base ball with zero
travelling occupation. -/
theorem patch_enlarged {c : Constants} (a : Cell) (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
    {z : Base} (hz : z ∈ patch a) (k : Shell 0) : a.enlarged z.1 z.2 0 k c := by
  change dist z (a.mid, 0) ≤ patchRadius a at hz
  rw [Prod.dist_eq] at hz
  have hd : |z.1 - a.mid| ≤ patchRadius a := by simpa only [Real.dist_eq] using (max_le_iff.mp hz).1
  have hp : ‖z.2‖ ≤ patchRadius a := by simpa only [dist_zero_right] using (max_le_iff.mp hz).2
  have hθ : patchRadius a < 2 * patchRadius a := by linarith [patchRadius_pos a ha]
  have hbounds : 2 * patchRadius a ≤ a.mid - r a.dyad / 4 ∧
      2 * patchRadius a ≤ 3 * r a.dyad - a.mid ∧
      2 * patchRadius a ≤ collar a ∧ 2 * patchRadius a ≤ r a.dyad / 1000 := by
    let l := a.mid - r a.dyad / 4
    let u := 3 * r a.dyad - a.mid
    let b := collar a
    let p := r a.dyad / 1000
    have he : 2 * patchRadius a = min l (min u (min b p)) := by unfold patchRadius; ring
    rw [he]
    exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  have hInterval : z.1 ∈ Ioo (r a.dyad / 4) (3 * r a.dyad) := by
    have hh := abs_le.mp hd
    exact ⟨by linarith [hbounds.1, hh.1], by linarith [hbounds.2.1, hh.2]⟩
  have hP : Body.momentum c k = 0 := by simp [Body.momentum]
  have hE : Body.energy c k = 0 := by simp [Body.energy]
  unfold Cell.enlarged
  dsimp only
  rw [hP, hE, add_zero, norm_zero, Nat.cast_zero]
  refine ⟨hInterval, hd.trans (hθ.le.trans hbounds.2.2.1), hp.trans (hθ.le.trans hbounds.2.2.2),
    ?_, ?_, ?_, fun i => Fin.elim0 i⟩
  · linarith [dyad_pos a]
  · linarith [dyad_pos a]
  · exact pow_nonneg (dyad_pos a).le _

/-- The same normalized constant profile on the ball is used for every digit. -/
def profile (a : Cell) : Base → ℂ :=
  (patch a).indicator (fun _ => (((Real.sqrt ((volume : Measure Base).real (patch a)))⁻¹ : ℝ) : ℂ))

theorem profile_memLp (a : Cell) : MemLp (profile a) 2 volume :=
  memLp_indicator_const 2 (patch_compact a).measurableSet.nullMeasurableSet _ (Or.inr (patch_volume_ne_top a))

theorem profile_norm (a : Cell) (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad)) :
    (∫ z : Base, ‖profile a z‖ ^ 2) = 1 := by
  let m := (volume : Measure Base).real (patch a)
  have hm : 0 < m := ENNReal.toReal_pos (patch_volume_pos a ha).ne' (patch_volume_ne_top a)
  have h : (fun z => ‖profile a z‖ ^ 2) = (patch a).indicator (fun _ => (Real.sqrt m)⁻¹ ^ 2) := by
    funext z
    by_cases hz : z ∈ patch a
    · rw [profile, indicator_of_mem hz, indicator_of_mem hz, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    · simp [profile, hz]
  rw [h, integral_indicator_const _ (patch_compact a).measurableSet]
  change m * (Real.sqrt m)⁻¹ ^ 2 = 1
  rw [inv_pow, Real.sq_sqrt hm.le, mul_inv_cancel₀ hm.ne']

private theorem vacuum_fst : MeasurePreserving (Prod.fst : Base × Shell 0 → Base) volume volume := by
  let : IsProbabilityMeasure (volume : Measure (Shell 0)) := ⟨by
    rw [Measure.volume_pi_eq_dirac (0 : Shell 0), Measure.dirac_apply_of_mem (mem_univ _)]⟩
  exact measurePreserving_fst

private def zeroRaw (a : Cell) : Raw 0 := fun z _ _ => profile a z

private theorem zeroRaw_memLp (a : Cell) (σ : Spins 0) :
    MemLp (fun z : Base × Shell 0 => zeroRaw a z.1 z.2 σ) 2 volume :=
  (profile_memLp a).comp_measurePreserving vacuum_fst

private theorem zeroRaw_equations {c : Constants} {first : ℕ} (a : Cell)
    (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad)) (hfirst : first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) : Equations a c first (zeroRaw a) := by
  refine ae_of_all _ fun z => ⟨⟨fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ fun _ _ i => Fin.elim0 i⟩, ae_of_all _ fun k hk => ?_⟩
  have hz : z ∉ patch a := fun h => hk ⟨hfirst, hband, patch_enlarged a ha h k⟩
  funext σ
  simp [zeroRaw, profile, hz]

private def zeroSector {c : Constants} {first : ℕ} (a : Cell)
    (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad)) (hfirst : first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) : sector a c first 0 :=
  packSector (zeroRaw a) (zeroRaw_memLp a) (zeroRaw_equations a ha hfirst hband)

private theorem zeroSector_norm {c : Constants} {first : ℕ} (a : Cell)
    (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad)) (hfirst : first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) : ‖zeroSector (c := c) a ha hfirst hband‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [zeroSector, packSector_norm]
  have h (z : Base × Shell 0) : (∑ σ, ‖zeroRaw a z.1 z.2 σ‖ ^ 2) = ‖profile a z.1‖ ^ 2 := by
    let : Unique (Spins 0) := ⟨⟨default⟩, fun s => Subsingleton.elim _ _⟩
    exact Fintype.sum_unique _
  simp_rw [h]
  let : Unique (Shell 0) := ⟨⟨0⟩, fun s => Subsingleton.elim _ _⟩
  calc
    _ = ∫ z : Base, ‖profile a z‖ ^ 2 :=
      vacuum_fst.integral_comp (Homeomorph.prodUnique Base (Shell 0)).measurableEmbedding
        (fun z => ‖profile a z‖ ^ 2)
    _ = 1 ^ 2 := by simpa only [one_pow] using profile_norm a ha

/-- A digit uses quotient index zero and the rotation scalar `J = m = 0`. -/
def digitIndex {N : ℕ} (i : Fin N) : Internal := (i.val, 0, 0, 0)

private theorem digitIndex_allowed {N : ℕ} (i : Fin N) : (digitIndex i).allowed N :=
  ⟨i.isLt, by change 0 < 1; decide⟩

private abbrev digitLabel {N : ℕ} (i : Fin N) : Label N :=
  (0, ⟨digitIndex i, digitIndex_allowed i⟩)

private theorem digitLabel_injective (N : ℕ) : Function.Injective (digitLabel (N := N)) := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Label N => k.2.val.1) h)

section StateColumns

variable {c : Constants} {first N : ℕ} (a : Cell)
  (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)

private def digitState (i : Fin N) : MovingCellCoefficients.State a c first N :=
  lp.single 2 (digitLabel i) (zeroSector a ha hfirst hband)

private theorem digitState_orthonormal : Orthonormal ℂ (digitState (c := c) a ha hfirst hband (N := N)) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold digitState
  rw [lp.inner_single_left]
  by_cases h : i = j
  · subst j
    rw [lp.single_apply_self, inner_self_eq_norm_sq_to_K, zeroSector_norm]
    simp
  · have hne : digitLabel i ≠ digitLabel j := fun e => h (digitLabel_injective N e)
    rw [lp.single_apply_ne _ _ _ hne, inner_zero_right, ite_eq_right h]

private theorem digitState_reads (i : Fin N) (n : ℕ) (j : Internal) (σ : Spins n) :
    (fun z : Base × Shell n =>
      MovingCellCoefficients.raw (digitState (c := c) a ha hfirst hband i) n j z.1 z.2 σ)
      =ᵐ[volume] fun z => if n = 0 ∧ j = digitIndex i then profile a z.1 else 0 := by
  by_cases h : n = 0 ∧ j = digitIndex i
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self]
    rw [MovingCellCoefficients.raw, dite_eq_left (digitIndex_allowed i)]
    change (fun z : Base × Shell 0 => rep ((digitState a ha hfirst hband i) (digitLabel i)).val
      z.1 z.2 σ) =ᵐ[volume] _
    rw [digitState, lp.single_apply_self]
    exact (pack_rep (zeroRaw a) (zeroRaw_memLp a)).mono fun z hz => congrFun hz σ
  · simp only [ite_eq_right h]
    by_cases hj : j.allowed N
    · have hne : (n, ⟨j, hj⟩) ≠ digitLabel i := fun e =>
        h ⟨congrArg Prod.fst e, congrArg (fun q : Label N => q.2.val) e⟩
      rw [MovingCellCoefficients.raw, dite_eq_left hj, digitState, lp.single_apply_ne _ _ _ hne]
      exact (Lp.coeFn_zero _ _ _).mono fun z hz => congrFun (congrArg WithLp.ofLp hz) σ
    · rw [MovingCellCoefficients.raw, dite_eq_right hj]
      exact EventuallyEq.rfl

end StateColumns

section PhysicalCode

open MovingDigitSupply (digits digits_pos)
open MovingRowSet (Supply Charts row)

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C τ : ℝ}
  (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
  (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : M.first ≤ a.scaleIndex) (hband : a.band.Nonempty)

private def transport {P Q : ProductCoordinates x M.first a} (e : P = Q) : P.H.E ≃ₗᵢ[ℂ] Q.H.E := by
  subst Q
  exact LinearIsometryEquiv.refl ℂ _

private theorem transport_reads {P : ProductCoordinates x M.first a}
    (e : P = MovingCellSections.product x (digits_pos a.scaleIndex))
    (u : MovingCellCoefficients.State a c M.first (digits a.scaleIndex))
    (n : ℕ) (j : Internal) (σ : Spins n) :
    (fun z : Base × Shell n => P.coefficient n (P.fibre ((transport a e).symm u) z.1.1 z.1.2) j z.2 σ)
      =ᵐ[volume] fun z => MovingCellCoefficients.raw u n j z.1 z.2 σ := by
  subst P
  exact literalFibre_read (MovingCellSections.sections x (digits_pos a.scaleIndex)) u n j σ

/-- One digit column in the exact assigned row product. -/
def rowColumn (i : Fin (digits a.scaleIndex)) : (row S F a).product.H.E :=
  (transport a (MovingRowSet.product_eq S F a)).symm (digitState a ha hfirst hband i)

theorem rowColumn_orthonormal : Orthonormal ℂ (rowColumn S F a ha hfirst hband) :=
  (digitState_orthonormal a ha hfirst hband).comp_linearIsometryEquiv
    (transport a (MovingRowSet.product_eq S F a)).symm

/-- A column's only nonzero raw coefficient lies at occupation zero and
its own digit, quotient, rotation and magnetic label. -/
theorem rowColumn_reads (i : Fin (digits a.scaleIndex)) (n : ℕ) (j : Internal) (σ : Spins n) :
    let P := (row S F a).product
    (fun z : Base × Shell n => P.coefficient n
      (P.fibre (rowColumn S F a ha hfirst hband i) z.1.1 z.1.2) j z.2 σ)
      =ᵐ[volume] fun z => if n = 0 ∧ j = digitIndex i then profile a z.1 else 0 :=
  (transport_reads a (MovingRowSet.product_eq S F a) (digitState a ha hfirst hband i) n j σ).trans
    (digitState_reads a ha hfirst hband i n j σ)

/-- Linear isometry of the entire digit register into the exact row product. -/
def rowCode : Iso (Dits (digits a.scaleIndex)) (row S F a).product.H := by
  let b := EuclideanSpace.basisFun (Fin (digits a.scaleIndex)) ℂ
  let T := b.toBasis.constr ℂ (rowColumn S F a ha hfirst hband)
  have hT : T ∘ b.toBasis = rowColumn S F a ha hfirst hband := by
    funext i
    exact b.toBasis.constr_basis ℂ _ i
  exact T.isometryOfOrthonormal (v := b.toBasis) b.orthonormal
    (hT.symm ▸ rowColumn_orthonormal S F a ha hfirst hband)

theorem rowCode_ket (i : Fin (digits a.scaleIndex)) :
    rowCode S F a ha hfirst hband (ket i) = rowColumn S F a ha hfirst hband i :=
  (EuclideanSpace.basisFun (Fin (digits a.scaleIndex)) ℂ).toBasis.constr_basis ℂ _ i

/-- The code is attached by the selected row's physical Fock isometry. -/
def code : Iso (Dits (digits a.scaleIndex)) x.H :=
  (row S F a).attach.comp (rowCode S F a ha hfirst hband)

theorem code_ket (i : Fin (digits a.scaleIndex)) :
    code S F a ha hfirst hband (ket i) = (row S F a).attach (rowColumn S F a ha hfirst hband i) := by
  change (row S F a).attach (rowCode S F a ha hfirst hband (ket i)) = _
  rw [rowCode_ket]

/-- Every superposition belongs to the selected row's physical range. -/
theorem code_range : range (code S F a ha hfirst hband) ⊆ range (row S F a).attach := by
  rintro _ ⟨v, rfl⟩
  exact mem_range_self (rowCode S F a ha hfirst hband v)

theorem code_range_attachment : range (code S F a ha hfirst hband) ⊆ range (MovingRowSet.attachment x S a) :=
  (MovingRowSet.range_eq S F a) ▸ code_range S F a ha hfirst hband

end PhysicalCode

end QG.Scalar.Binding.MovingDigitCode
