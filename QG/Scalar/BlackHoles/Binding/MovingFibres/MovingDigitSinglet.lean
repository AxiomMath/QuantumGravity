import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitCode
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
import QG.Boson.Vacuum
import QG.Scalar.BlackHoles.Records.Outgoing.AssignedEntranceRotation

/-! The attached digit space lies in the rest-rotation fixed space. The section is radial
in centre momentum, has the vacuum on the travelling slot, and has only the scalar magnetic
block. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.MovingDigitSinglet

open MovingDigitCode (code code_ket digitIndex patch profile rowColumn rowColumn_reads)
open MovingDigitSupply (digits digits_pos)
open MovingAttachmentRotation (internalRotate internalRotate_apply restLift sectionRotate sectionRotate_ae
  signedSpinEntry withMagnetic)
open MovingRowSet (Supply Charts row)
open private literalFibre_read from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients

private abbrev Base := MovingCellCoefficients.Base

/-- The profile is radial in the centre momentum and unchanged by a spatial
linear isometry with hard energy held fixed. -/
theorem profile_rotate (a : Cell) (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Base) :
    profile a (vacancyIsometryTotals R z) = profile a z := by
  have hdist : dist (vacancyIsometryTotals R z) (a.mid, 0) = dist z (a.mid, 0) := by
    simp only [vacancyIsometryTotals, Prod.dist_eq, dist_zero_right, LinearIsometryEquiv.norm_map]
  have hmem : vacancyIsometryTotals R z ∈ patch a ↔ z ∈ patch a := by
    simp only [MovingDigitCode.patch, Metric.mem_closedBall, hdist]
  by_cases hz : z ∈ patch a
  · rw [MovingDigitCode.profile, indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
  · rw [MovingDigitCode.profile, indicator_of_notMem (hmem.not.mpr hz), indicator_of_notMem hz]

private theorem boost_vacuum {c : Constants} (x : Realized c) (A : Lorentz) :
    x.F.boost A x.F.o = x.F.o := by
  unfold Fock.o
  rw [x.F.helicity A 0 QG.Boson.zero_amplitude]
  congr 1
  funext k i
  cases i <;> simp [transformAmp]

private theorem wave_vacuum_smul {c : Constants} (x : Realized c) (u : ℂ) (n : ℕ) :
    x.F.wave n (u • x.F.o) =ᵐ[volume] fun _ _ => if n = 0 then u else 0 := by
  filter_upwards [(RowTableSpectrum.sectors x).wave_smul n u x.F.o,
    x.F.exponential 0 QG.Boson.zero_amplitude n] with k hs hv
  funext σ
  have hvac := congrFun hv σ
  change x.F.wave n x.F.o k σ = _ at hvac
  change x.F.wave n (u • x.F.o) k = (u • x.F.wave n x.F.o) k at hs
  change x.F.wave n (u • x.F.o) k σ = _
  rw [congrFun hs σ]
  change u * x.F.wave n x.F.o k σ = _
  rw [hvac]
  by_cases hn : n = 0
  · subst n
    simp [exponentialSector]
  · simp [exponentialSector, hn]

private abbrev allowedDigit {D : ℕ} (i : Fin D) : MovingComplement.Index D :=
  ⟨digitIndex i, i.isLt, by change 0 < 1; decide⟩

private theorem eq_digit_of_withMagnetic {D : ℕ} (i : Fin D) (j : MovingComplement.Index D)
    (l : Fin (2 * j.val.2.2.1 + 1)) (h : (withMagnetic j l).val = digitIndex i) :
    j.val = digitIndex i := by
  rcases j with ⟨⟨d, q, J, m⟩, hd, hm⟩
  simp only [withMagnetic, digitIndex, Prod.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl, rfl, _⟩ := h
  change m < 2 * 0 + 1 at hm
  exact ⟨rfl, rfl, rfl, by omega⟩

private theorem rotate_vacuum_coordinate {c : Constants} (x : Realized c) (a : Cell)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {D : ℕ} (i : Fin D)
    (u : MovingAttachmentRotation.InternalSpace x D) (w : ℂ)
    (hu : ∀ j : MovingComplement.Index D, u j = if j.val = digitIndex i then w • x.F.o else 0) :
    ∀ j : MovingComplement.Index D,
      internalRotate x a A hA D u j = if j.val = digitIndex i then w • x.F.o else 0 := by
  intro j
  rw [internalRotate_apply]
  by_cases hj : j.val = digitIndex i
  · have hej : j = allowedDigit i := Subtype.ext hj
    subst j
    rw [ite_eq_left (show (allowedDigit i).val = digitIndex i from rfl)]
    change (∑ l : Fin 1, conj (signedSpinEntry a (restLift A hA) 0 0 l) •
      x.F.boost A (u (withMagnetic (allowedDigit i) l))) = w • x.F.o
    rw [Fin.sum_univ_one]
    have hm : withMagnetic (allowedDigit i) (0 : Fin 1) = allowedDigit i := rfl
    rw [hm, hu, ite_eq_left (show (allowedDigit i).val = digitIndex i from rfl), map_smul, boost_vacuum]
    simp [signedSpinEntry, MovingSpin.spinEntry_zero]
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro l _
    rw [hu, ite_eq_right (fun h => hj (eq_digit_of_withMagnetic i j l h)), map_zero, smul_zero]

section PhysicalCode

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C τ : ℝ}
  (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
  (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : M.first ≤ a.scaleIndex) (hband : a.band.Nonempty)

private abbrev columnState (i : Fin (digits a.scaleIndex)) :=
  MovingRowSet.state S F a (rowColumn S F a ha hfirst hband i)

private theorem cast_reads {P : ProductCoordinates x M.first a}
    (e : P = MovingCellSections.product x (digits_pos a.scaleIndex)) (v : P.H.E)
    (n : ℕ) (j : Internal) (σ : Spins n) :
    (fun z : Base × Shell n => P.coefficient n (P.fibre v z.1.1 z.1.2) j z.2 σ)
      =ᵐ[volume] fun z => MovingCellCoefficients.raw
          (cast (congrArg (fun Q : ProductCoordinates x M.first a => Q.H.E) e) v) n j z.1 z.2 σ := by
  subst P
  exact literalFibre_read (MovingCellSections.sections x (digits_pos a.scaleIndex)) v n j σ

private theorem columnState_reads (i : Fin (digits a.scaleIndex)) (n : ℕ) (j : Internal) (σ : Spins n) :
    (fun z : Base × Shell n => MovingCellCoefficients.raw (columnState S F a ha hfirst hband i) n j z.1 z.2 σ)
      =ᵐ[volume] fun z => if n = 0 ∧ j = digitIndex i then profile a z.1 else 0 :=
  (cast_reads a (MovingRowSet.product_eq S F a) (rowColumn S F a ha hfirst hband i) n j σ).symm.trans
    (rowColumn_reads S F a ha hfirst hband i n j σ)

private theorem columnCurry_ae (i : Fin (digits a.scaleIndex)) :
    ∀ᵐ z ∂(volume : Measure Base), ∀ j : MovingComplement.Index (digits a.scaleIndex),
      MovingCellSections.curry x (columnState S F a ha hfirst hband i) z j =
        if j.val = digitIndex i then profile a z • x.F.o else 0 := by
  let v := columnState S F a ha hfirst hband i
  have hs (j : MovingComplement.Index (digits a.scaleIndex)) (n : ℕ) :
      ∀ᵐ z ∂(volume : Measure Base), MovingCellCoefficients.raw v n j.val z =ᵐ[volume]
        fun _ _ => if n = 0 ∧ j.val = digitIndex i then profile a z else 0 := by
    filter_upwards [ae_all_iff.mpr (fun σ : Spins n => Measure.ae_ae_eq_curry_of_prod
      (columnState_reads S F a ha hfirst hband i n j.val σ))] with z hz
    exact (ae_all_iff.mpr hz).mono fun _ h => funext h
  filter_upwards [MovingSectionSupport.curry_wave_ae x v,
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun n => hs j n] with z hw hs j
  apply (RowTableSpectrum.sectors x).ext
  intro n
  change x.F.wave n (MovingCellSections.curry x v z j) =ᵐ[volume] x.F.wave n _
  refine (hw j n).trans ((hs j n).trans ?_)
  by_cases hj : j.val = digitIndex i
  · simpa only [hj, and_true, ite_true] using (wave_vacuum_smul x (profile a z) n).symm
  · simpa only [hj, and_false, ite_false, ite_self, zero_smul] using (wave_vacuum_smul x 0 n).symm

set_option maxHeartbeats 1200000 in
private theorem columnSection_fixed (i : Fin (digits a.scaleIndex))
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    sectionRotate x a A hA (digits a.scaleIndex)
      (MovingCellSections.curry x (columnState S F a ha hfirst hband i)) =
      MovingCellSections.curry x (columnState S F a ha hfirst hband i) := by
  let u := MovingCellSections.curry x (columnState S F a ha hfirst hband i)
  let R := (restLift A hA).momentum.symm
  have hu := columnCurry_ae S F a ha hfirst hband i
  apply Lp.ext
  filter_upwards [sectionRotate_ae x a A hA u, hu,
    (vacancyIsometryTotals_measurePreserving R).quasiMeasurePreserving.ae hu] with z hr hz hRz
  apply lp.ext
  funext j
  rw [hr, rotate_vacuum_coordinate x a A hA i _ _ hRz, hz]
  rw [profile_rotate]

/-- Each basis column is fixed by the rest action in the original Fock
coordinates of the actual attached row. -/
theorem boost_code_ket (i : Fin (digits a.scaleIndex))
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    x.F.boost A (code S F a ha hfirst hband (ket i)) = code S F a ha hfirst hband (ket i) := by
  rw [code_ket, MovingRowSet.attach_state]
  unfold MovingRowSet.attachment
  rw [dite_eq_left ⟨hfirst, hband⟩]
  let a' : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a, rfl, hband⟩
  let family := S.family a.scaleIndex hfirst
  let margin := S.margin a hfirst
  let ordered := MovingPhysicalBlocks.raw_blocks (first := M.first) x family a' (digits_pos _) margin
    (S.start.trans hfirst)
  let v := columnState S F a ha hfirst hband i
  exact (MovingAttachmentRotation.attach_rotate x family a' (digits_pos _) margin A hA ordered v v
    (columnSection_fixed S F a ha hfirst hband i A hA).symm).symm

/-- Every superposition in the literal physical code is fixed by each
proper rest rotation in the Fock coordinates. -/
theorem boost_code (u : (Dits (digits a.scaleIndex)).E) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    x.F.boost A (code S F a ha hfirst hband u) = code S F a ha hfirst hband u := by
  let J := code S F a ha hfirst hband
  have he : (x.F.boost A).toLinearEquiv.toLinearMap.comp J.toLinearMap = J.toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin (digits a.scaleIndex)) ℂ).toBasis.ext
    exact fun i => boost_code_ket S F a ha hfirst hband i A hA
  exact DFunLike.congr_fun he u

/-- The exact installed spectral chart transfers the fixed vector to the
canonical `Body.singlet` action. -/
theorem singlet_energyMap_symm_code (u : (Dits (digits a.scaleIndex)).E) :
    Body.singlet x (x.energyMap.symm (code S F a ha hfirst hband u)) := by
  intro A hA
  rw [x.Q.action, x.energyMap.apply_symm_apply, boost_code S F a ha hfirst hband u A hA]

/-- In the assigned realization the spectral identification commutes with
each proper rest rotation, so the literal code vectors are canonical singlets. -/
theorem singlet_code (hf : Assigned x f) (u : (Dits (digits a.scaleIndex)).E) :
    Body.singlet x (code S F a ha hfirst hband u) := by
  intro A hA
  let v := code S F a ha hfirst hband u
  have hp (w : x.H.E) : f.particle (x.F.boost A w) = x.F.boost A (f.particle w) :=
    (f.symmetries f.particle (by simp)).2.2.2.2 A hA w
  have hr (w : x.H.E) : f.radial (x.F.boost A w) = x.F.boost A (f.radial w) :=
    (f.symmetries f.radial (by simp)).2.2.2.2 A hA w
  have hps (w : x.H.E) : f.particle.symm (x.F.boost A w) = x.F.boost A (f.particle.symm w) := by
    apply f.particle.injective
    rw [f.particle.apply_symm_apply, hp, f.particle.apply_symm_apply]
  have hE : x.energyMap (x.F.boost A v) = x.F.boost A (x.energyMap v) := by
    rw [hf.1]
    simp only [LinearIsometryEquiv.trans_apply, hps, hr]
  change x.Q.boosts A v = v
  rw [x.Q.action, ← hE, x.energyMap.symm_apply_apply]
  exact boost_code S F a ha hfirst hband u A hA

/-- The assigned field identification is also compatible with the
canonical rest action, so the same code can be installed using `x.J`. -/
theorem singlet_field_code (hf : Assigned x f) (u : (Dits (digits a.scaleIndex)).E) :
    Body.singlet x (x.J (code S F a ha hfirst hband u)) := by
  intro A hA
  rw [QG.Scalar.Records.assignedPhysicalField_intertwines_rotation hf A hA,
    boost_code S F a ha hfirst hband u A hA]

end PhysicalCode

end QG.Scalar.Binding.MovingDigitSinglet
