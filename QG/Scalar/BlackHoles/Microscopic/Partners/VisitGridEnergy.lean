import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
import QG.Boson.Diagonal
import QG.Scalar.BlackHoles.Records.OpticalTransport.PositivePulse

/-! The literal rounded energy and the two circle resolutions of the
stationary walk, on the same body and physical Fock carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace Topology ENNReal

namespace QG.Scalar.Microscopic

variable {c : Constants} {s : IdleLaw.Setting} (x : Realized c) (d : Mesh s)

private theorem visitCenter_measurable : Measurable (IdleLaw.center s) := by
  have h : Measurable (fun y : ℝ => ⌊y / spacing s + 1/2⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  exact (measurable_of_countable (IdleLaw.mass s)).comp h

/-- The rounded energy on each original symmetric sector, with one
body-level contribution. -/
private def gridSumObservable (c : Constants) (s : IdleLaw.Setting) (p : ℝ) :
    ShellObservable ℝ where
  value _ k := p + ∑ j, IdleLaw.center s (frequency c (k j))
  measurable n := by
    apply measurable_const.add
    apply Finset.measurable_sum
    intro j _
    exact visitCenter_measurable.comp (by unfold frequency; fun_prop)
  perm n σ k := congrArg (p + ·)
    (Equiv.sum_comp σ fun j => IdleLaw.center s (frequency c (k j)))

/-- The one-particle phase of the rounded energy, in the same units
as the stationary body grid. -/
def gridAmplitude (c : Constants) (s : IdleLaw.Setting) (t : ℝ) (f : Amp) : Amp :=
  fun k => forward 1 t (IdleLaw.center s (frequency c k)) • f k

private theorem gridAmplitude_valid (t : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (gridAmplitude c s t f) := by
  have hp : Measurable (fun k => forward 1 t (IdleLaw.center s (frequency c k))) :=
    (forwardBB 1 t).1.comp (visitCenter_measurable.comp (by unfold frequency; fun_prop))
  have hn (k) : ‖forward 1 t (IdleLaw.center s (frequency c k))‖ = 1 := by
    simpa [forward, mul_comm] using Complex.norm_exp_ofReal_mul_I
      (-t * IdleLaw.center s (frequency c k))
  refine ⟨fun i => (hf.1 i).congr_norm ?_ ?_, ?_⟩
  · exact hp.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
  · exact .of_forall fun k => by simp [gridAmplitude, hn]
  · exact hf.2.mono fun k hk => screen_smul _ hk

private theorem gridForward_add (t u v : ℝ) :
    forward 1 t (u + v) = forward 1 t u * forward 1 t v := by
  rw [forward, forward, forward, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem gridForward_sum (t : ℝ) {ι : Type*} (J : Finset ι) (f : ι → ℝ) :
    forward 1 t (∑ i ∈ J, f i) = ∏ i ∈ J, forward 1 t (f i) := by
  induction J using Finset.induction_on with
  | empty => simp [forward]
  | @insert j J hj ih => rw [Finset.sum_insert hj, gridForward_add, ih, Finset.prod_insert hj]

private theorem gridAmplitude_exponential (t : ℝ) (f : Amp) (n : ℕ) (k : Shell n) (b : Spins n) :
    exponentialSector (gridAmplitude c s t f) n k b =
      forward 1 t (∑ j, IdleLaw.center s (frequency c (k j))) * exponentialSector f n k b := by
  simp only [exponentialSector, gridAmplitude, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, gridForward_sum, mul_div_assoc]

/-- Rounded field energy plus the price of one body level. -/
def visitGridObservable (c : Constants) (s : IdleLaw.Setting) (m : ℕ) :
    ShellObservable ℝ := gridSumObservable c s (IdleLaw.mass s m)

section BodySum

variable {ι : Type} [Countable ι] (price : ι → ℝ)

private abbrev GridIndex (ι : Type) := Σ _ : ι, WaveIndex

private def gridCoordinate (i : GridIndex ι) :
    (joint x.H ι).E →ₗ[ℂ] Lp ℂ 2 (waveMeasure i.2) :=
  ((visitSectors x).coordinate i.2).comp (lp.evalₗ _ _ i.1)

set_option maxHeartbeats 1000000 in
private theorem gridCoordinate_sum (v : (joint x.H ι).E) :
    HasSum (fun i : GridIndex ι => ‖gridCoordinate x i v‖ ^ 2) (‖v‖ ^ 2) := by
  have h (i : ι) := (visitSectors x).coordinate_sum (v i)
  have hbody : HasSum (fun i : ι => ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
    simpa only [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  let f := fun i : GridIndex ι => ‖gridCoordinate x i v‖ ^ 2
  have he (i : ι) : ∑' j, f ⟨i, j⟩ = ‖v i‖ ^ 2 := (h i).tsum_eq
  have hs : Summable f := (summable_sigma_of_nonneg (fun i => sq_nonneg _)).mpr
    ⟨fun i => (h i).summable, by
      change Summable fun i => ∑' j, f ⟨i,j⟩
      exact hbody.summable.congr (fun i => (he i).symm)⟩
  have hsum : ∑' i, f i = ‖v‖ ^ 2 := by
    calc
      _ = ∑' i, ∑' j, f ⟨i, j⟩ :=
        hs.tsum_sigma' (fun i => (h i).summable)
      _ = ∑' i, ‖v i‖ ^ 2 := tsum_congr he
      _ = _ := hbody.tsum_eq
  exact hsum ▸ hs.hasSum

private def gridLabel (i : GridIndex ι) : Shell i.2.1 → ℝ :=
  (gridSumObservable c s (price i.1)).label i.2

private theorem gridMask_exists (A : Set ℝ) (ha : MeasurableSet A) (v : (joint x.H ι).E) :
    ∃ w : (joint x.H ι).E, ∀ i : GridIndex ι, ∀ᵐ k ∂waveMeasure i.2,
      gridCoordinate x i w k = if gridLabel (c := c) (s := s) price i k ∈ A then gridCoordinate x i v k else 0 := by
  let P (j : ι) := ((gridSumObservable c s (price j)).spectral (visitSectors x)).P A
  have hp (j : ι) : ‖P j‖ ≤ 1 := by
    rw [show P j = _ from (boundedInd _ ha).symm]
    apply boundedNorm _ (indBB ha) zero_le_one
    intro t
    by_cases h : t ∈ A <;> simp [ind, h]
  have hnorm (j : ι) : ‖P j (v j)‖ ≤ ‖v j‖ :=
    ((P j).le_opNorm (v j)).trans (by simpa using mul_le_mul_of_nonneg_right (hp j) (norm_nonneg (v j)))
  have hw : Memℓp (fun j => P j (v j)) 2 := by
    have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v).summable
    apply memℓp_gen
    exact h.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun j => Real.rpow_le_rpow (norm_nonneg _) (hnorm j) (by norm_num))
  refine ⟨⟨fun j => P j (v j), hw⟩, ?_⟩
  intro i
  exact (gridSumObservable c s (price i.1)).coordinate_event (visitSectors x) A ha (v i.1) i.2

private theorem gridSumEnergy_exists :
    ∃ Z : Spectrum (joint x.H ι), ∀ A : Set ℝ, MeasurableSet A →
      ∀ v : (joint x.H ι).E, ∀ i : GridIndex ι, ∀ᵐ k ∂waveMeasure i.2,
        gridCoordinate x i (Z.P A v) k =
          if gridLabel (c := c) (s := s) price i k ∈ A then gridCoordinate x i v k else 0 :=
  QG.Spectral.sectorSpectral (fun i : GridIndex ι => waveMeasure i.2) (gridCoordinate x)
    (gridCoordinate_sum x) (gridLabel (c := c) (s := s) price)
    (fun i => (gridSumObservable c s (price i.1)).label_measurable i.2) (gridMask_exists x (s := s) price)

/-- The exact grid-energy spectrum on the body and field coordinates. -/
def gridSumEnergy : Spectrum (joint x.H ι) := (gridSumEnergy_exists x (s := s) price).choose

private theorem gridCoordinate_bounded {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    (v : (joint x.H ι).E) (i : GridIndex ι) :
    ∀ᵐ k ∂waveMeasure i.2,
      gridCoordinate x i ((gridSumEnergy x (s := s) price).bounded f v) k =
        f (gridLabel (c := c) (s := s) price i k) * gridCoordinate x i v k :=
  QG.Spectral.sectorBounded (gridCoordinate_sum x)
    (fun i => (gridSumObservable c s (price i.1)).label_measurable i.2)
    (gridSumEnergy_exists x (s := s) price).choose_spec hf v i

private theorem gridCoordinate_ext {v w : (joint x.H ι).E}
    (h : ∀ i : GridIndex ι, gridCoordinate x i v = gridCoordinate x i w) : v = w := by
  apply sub_eq_zero.mp
  have hs := gridCoordinate_sum x (v - w)
  have he (i : GridIndex ι) : gridCoordinate x i (v - w) = 0 := by rw [map_sub, h, sub_self]
  simp_rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (HasSum.unique hs hasSum_zero))

/-- The defining grid phase on every coherent body column. -/
theorem gridSumEnergy_bounded [DecidableEq ι] (a : ι) (f : Amp)
    (hf : Amplitude f) (t : ℝ) :
    (gridSumEnergy x (s := s) price).bounded (forward 1 t)
        (lp.single 2 a (x.F.expVec f)) =
      forward 1 t (price a) • lp.single 2 a (x.F.expVec (gridAmplitude c s t f)) := by
  apply gridCoordinate_ext x
  intro i
  apply Lp.ext
  let body := lp.single (E := fun _ : ι => x.H.E) 2 a
  let S := visitSectors x
  let g := gridAmplitude c s t f
  have h := gridCoordinate_bounded x (s := s) price (forwardBB 1 t) (body (x.F.expVec f)) i
  change gridCoordinate x i
      ((gridSumEnergy x (s := s) price).bounded (forward 1 t) (body (x.F.expVec f))) =ᵐ[waveMeasure i.2]
    gridCoordinate x i (forward 1 t (price a) • body (x.F.expVec g))
  rw [map_smul]
  have ht (v : x.H.E) : gridCoordinate x i (body v) =
      if i.1 = a then S.coordinate i.2 v else 0 := by
    change S.coordinate i.2 (lp.single (E := fun _ : ι => x.H.E)
      2 a v i.1) = _
    split
    next he => rw [he, lp.single_apply_self]
    next he => rw [lp.single_apply_ne _ _ _ he, map_zero]
  by_cases he : i.1 = a
  · rw [ht, ite_eq_left he] at h
    rw [ht, ite_eq_left he]
    have hlabel (k : Shell i.2.1) : gridLabel (c := c) (s := s) price i k =
        price a + ∑ j, IdleLaw.center s (frequency c (k j)) := by
      simp [gridLabel, ShellObservable.label, gridSumObservable, he]
    filter_upwards [h, S.coordinate_ae i.2 (x.F.expVec f),
      S.coordinate_ae i.2 (x.F.expVec g), x.F.exponential f hf i.2.1,
      x.F.exponential g (gridAmplitude_valid (c := c) (s := s) t hf) i.2.1,
      Lp.coeFn_smul (forward 1 t (price a)) (S.coordinate i.2 (x.F.expVec g))]
      with k hk hc hc' hf' hg' hsmul
    change S.wave i.2.1 (x.F.expVec f) k = exponentialSector f i.2.1 k at hf'
    change S.wave i.2.1 (x.F.expVec g) k = exponentialSector g i.2.1 k at hg'
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hk, hsmul, hc, hc', hf', hg', hlabel, gridForward_add, gridAmplitude_exponential, mul_assoc]
  · rw [ht, ite_eq_right he] at h
    rw [ht, ite_eq_right he, smul_zero]
    filter_upwards [h, Lp.coeFn_zero ℂ 2 (waveMeasure i.2)] with k hk hz
    simpa [hz] using hk

end BodySum

/-- The exact energy on the ordinary stationary body sum. -/
def visitGridEnergy : Spectrum (visitHilbert d x.H) :=
  gridSumEnergy x (s := s) (fun (i : VisitBodyIndex d) => IdleLaw.mass s i.1)

/-- The defining grid phase on each ordinary coherent body column. -/
theorem visitGridEnergy_bounded (m : ℕ) (j : Fin (dimension d m)) (f : Amp)
    (hf : Amplitude f) (t : ℝ) :
    (visitGridEnergy x d).bounded (forward 1 t) (visitBody d x.H m j (x.F.expVec f)) =
      forward 1 t (IdleLaw.mass s m) •
        visitBody d x.H m j (x.F.expVec (gridAmplitude c s t f)) := by
  simpa only [visitGridEnergy, visitBody_apply] using
    gridSumEnergy_bounded x (s := s) (fun (i : VisitBodyIndex d) => IdleLaw.mass s i.1) ⟨m,j⟩ f hf t

/-- A circle resolution with the canonical nonnegative angular
convention and the literal `cis` phase. -/
def visitCircle {H : Hilbert} (U : Unitary H H) : Spectrum H :=
  QG.Scalar.Records.positiveUnitaryLog U.symm

theorem visitCircle_branch {H : Hilbert} (U : Unitary H H) :
    (visitCircle U).P (Ico 0 (2 * Real.pi)) = 1 :=
  QG.Scalar.Records.positiveUnitaryLog_branch U.symm

theorem visitCircle_cis {H : Hilbert} (U : Unitary H H) :
    (visitCircle U).bounded cis = unitaryOp U := by
  have h := QG.Scalar.Records.positiveUnitaryLog_applied U.symm
  have hc : star (forward 1 1) = cis := by
    funext t
    change star (forward 1 1 t) = cis t
    simp [forward, cis, ← Complex.exp_conj, Complex.conj_I]
  change (visitCircle U).bounded (forward 1 1) = _ at h
  rw [← hc, ← boundedAdj _ (forwardBB 1 1), h]
  exact U.symm.adjoint_eq_symm

end QG.Scalar.Microscopic
