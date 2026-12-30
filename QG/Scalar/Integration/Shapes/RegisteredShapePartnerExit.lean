import QG.Scalar.Integration.Shapes.RegisteredShapePartnerFree

/-! The right-factor actions commute with both terminal phase tests and
therefore with every outcome of the original exit measurement. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Binding QG.Boson QG.Recognition
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Canonical.BH.IdleLaw (Opening Exit)
open PartnerSplit (partnerAmp partnerMomenta)
open ExitBands (bandPart slotPart monopoleAt)
open private rotMatrix from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private sign_mask from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOpticalActions
open private indicator_amplitude from QG.Canonical.BlackHoles.PartnerSplit
open private partner_boost_inverse physical_sign_symm from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerControlledSplit
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private partnerAmplitude partnerAmplitude_off partnerAmplitude_valid partner_coherent_of
  partnerMask_rotation from QG.Scalar.Integration.Shapes.RegisteredShapePartnerFree

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : QG.ScalarModel.Null.Harmonics} {F : Barrier}
  {s : IdleLaw.Setting}
  {P : OriginalWalk x H F s} (E : OriginalWalk.Exit P)

private theorem exit_band_off_partner {k : Space3} (hk : k ∈ partnerMomenta P.ports) :
    frequency c k ∉ ExitBands.bands P.d E.bands.lines := by
  obtain ⟨l, hl, hfreq⟩ := mem_iUnion₂.mp
    (show frequency c k ∈ PartnerSplit.partnerBand P.ports from hk)
  exact fun h => Set.disjoint_left.mp (E.bands.partner l hl)
    (subset_closure h) (subset_closure hfreq)

private theorem exit_slotPart_congr (a : ℕ) {f g : Amp}
    (h : ∀ k, frequency c k ∈ ExitBands.bands P.d E.bands.lines → f k = g k) :
    slotPart c H P.d E.bands.lines a f = slotPart c H P.d E.bands.lines a g := by
  unfold slotPart
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  apply integral_congr_ae
  filter_upwards [] with k
  by_cases hk : frequency c k ∈ PartnerPorts.portBand P.d l
  · rw [h k (mem_iUnion₂.mpr ⟨l, hl, hk⟩)]
  · simp [ExitBands.monopoleAt_zero a l hk]

private theorem exit_bandPart_valid {f : Amp} (hf : Amplitude f) :
    Amplitude (bandPart c P.d E.bands.lines f) := by
  apply indicator_amplitude _ hf
  apply MeasurableSet.preimage _ (continuous_const.mul continuous_norm).measurable
  apply Finset.measurableSet_biUnion
  intro l _
  exact measurableSet_Ioo.preimage ((continuous_id.sub continuous_const).div_const _).measurable

private theorem exit_slotPart_valid (a : ℕ) (f : Amp) :
    Amplitude (slotPart c H P.d E.bands.lines a f) := by
  unfold slotPart
  suffices ∀ L : Finset ℕ, L ⊆ E.bands.lines → Amplitude
      (∑ l ∈ L, pairAmp (monopoleAt c H P.d a l) f • monopoleAt c H P.d a l) from
    this _ (Subset.refl _)
  intro L
  induction L using Finset.induction_on with
  | empty => simpa using (zero_amplitude : Amplitude (0 : Amp))
  | @insert l L hl ih =>
    intro h
    rw [Finset.sum_insert hl]
    exact amplitude_add (amplitude_smul _ (E.bands.amplitude a l (h (Finset.mem_insert_self _ _))))
      (ih fun j hj => h (Finset.mem_insert_of_mem hj))

private theorem exit_phase_commute {T : Amp → Amp}
    (hMask : ∀ f, T (partnerAmp P.ports f) = partnerAmp P.ports (T f))
    (a : ℕ) (t : ℝ) (f : Amp) :
    partnerAmplitude P T (ExitBands.phase (bandPart c P.d E.bands.lines) t f) =
      ExitBands.phase (bandPart c P.d E.bands.lines) t (partnerAmplitude P T f) ∧
    partnerAmplitude P T (ExitBands.phase (slotPart c H P.d E.bands.lines a) t f) =
      ExitBands.phase (slotPart c H P.d E.bands.lines a) t (partnerAmplitude P T f) := by
  have hAgree (k : Space3) (hk : frequency c k ∈ ExitBands.bands P.d E.bands.lines) :
      partnerAmplitude P T f k = f k :=
    partnerAmplitude_off P f k (fun hp => exit_band_off_partner E hp hk)
  have hBand : bandPart c P.d E.bands.lines (partnerAmplitude P T f) =
      bandPart c P.d E.bands.lines f := by
    funext k
    by_cases hk : frequency c k ∈ ExitBands.bands P.d E.bands.lines
    · simp [bandPart, hk, hAgree k hk]
    · simp [bandPart, hk]
  have hPart (part : Amp → Amp) (h : part (partnerAmplitude P T f) = part f)
      (hs : ∀ u k, k ∈ partnerMomenta P.ports → ExitBands.phase part t u k = u k) :
      partnerAmplitude P T (ExitBands.phase part t f) =
        ExitBands.phase part t (partnerAmplitude P T f) := by
    have hMaskPhase : partnerAmp P.ports (ExitBands.phase part t f) = partnerAmp P.ports f := by
      funext k
      by_cases hk : k ∈ partnerMomenta P.ports
      · simp [partnerAmp, hk, hs f k hk]
      · simp [partnerAmp, hk]
    have hPartner : partnerAmp P.ports (T (ExitBands.phase part t f)) =
        partnerAmp P.ports (T f) := by
      rw [← hMask, ← hMask, hMaskPhase]
    funext k
    by_cases hk : k ∈ partnerMomenta P.ports
    · rw [hs _ _ hk]
      simp [partnerAmplitude, PartnerSplit.ordinaryAmp, hk, hPartner]
    · have hk' : frequency c k ∉ PartnerSplit.partnerBand P.ports := hk
      rw [partnerAmplitude_off P _ k hk']
      simp only [ExitBands.phase, Pi.add_apply, Pi.smul_apply, h, partnerAmplitude_off P _ k hk']
  exact ⟨hPart _ hBand (fun u k hk =>
      (ExitBands.phase_spectator (H := H) E.bands.lines a t u (exit_band_off_partner E hk)).1),
    hPart _ (exit_slotPart_congr E a hAgree) (fun u k hk =>
      (ExitBands.phase_spectator (H := H) E.bands.lines a t u (exit_band_off_partner E hk)).2)⟩

private theorem exit_sector_symm {U V : Unitary x.H x.H} {T : Amp → Amp}
    (hSplit : ∀ v, P.axes.split (V v) = P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v))
    (hU : ∀ f, Amplitude f → U (x.F.expVec f) = x.F.expVec (T f))
    (hMask : ∀ f, T (partnerAmp P.ports f) = partnerAmp P.ports (T f))
    (hT : ∀ f, Amplitude f → Amplitude (T f))
    {a : ℕ} {v : x.H.E} (hv : ExitBands.Sector E.bands a v) :
    ExitBands.Sector E.bands a (V.symm v) := by
  intro t f hf
  have hInner (u : Amp) (hu : Amplitude u) :
      ⟪V.symm v, x.F.expVec u⟫_ℂ = ⟪v, x.F.expVec (partnerAmplitude P T u)⟫_ℂ := by
    rw [← partner_coherent_of P hSplit hU hMask hu (hT u hu),
      ← V.symm.inner_map_map v, V.symm_apply_apply]
  have hb : Amplitude (ExitBands.phase (bandPart c P.d E.bands.lines) t f) :=
    amplitude_add hf (amplitude_smul _ (exit_bandPart_valid E hf))
  have hs : Amplitude (ExitBands.phase (slotPart c H P.d E.bands.lines a) t f) :=
    amplitude_add hf (amplitude_smul _ (exit_slotPart_valid E a f))
  obtain ⟨hBand, hSlot⟩ := exit_phase_commute E hMask a t f
  rw [hInner _ hb, hInner _ hs, hInner f hf, hBand, hSlot]
  exact hv t _ (partnerAmplitude_valid P hf (hT f hf))

private theorem partner_inverse_split {U V : Unitary x.H x.H}
    (hSplit : ∀ v, P.axes.split (V v) = P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v))
    (v : x.H.E) :
    P.axes.split (V.symm v) = P.axes.tensor.right.pull (unitaryOp U.symm) (P.axes.split v) := by
  let D := P.axes.tensor
  have hInv : (D.right.pull (unitaryOp U.symm)).comp (D.right.pull (unitaryOp U)) = 1 := by
    apply onTotal (QG.Witness.pairTotal D)
    rintro ⟨a, b⟩
    simp only [ContinuousLinearMap.comp_apply, D.second, one_apply_eq_self]
    exact congrArg (D.pair a) (U.symm_apply_apply b)
  have h := hSplit (V.symm v)
  rw [V.apply_symm_apply] at h
  rw [h]
  exact (DFunLike.congr_fun hInv (P.axes.split (V.symm v))).symm

private theorem exit_some_commute {V : Unitary x.H x.H}
    (hSector : ∀ a v, ExitBands.Sector E.bands a v →
      ExitBands.Sector E.bands a (V v) ∧ ExitBands.Sector E.bands a (V.symm v))
    (a : ℕ) : Commute (unitaryOp V) (E.Z (some a)) := by
  by_cases ha : (a : ℝ) ≤ (r s.1) ^ 3
  · let Z := E.Z (some a)
    have h (v : x.H.E) : Z (V (Z v)) = V (Z v) ∧ Z (V.symm (Z v)) = V.symm (Z v) := by
      have hv := (E.decode a ha (Z v)).mp (DFunLike.congr_fun (E.resolve.1 _).2 v)
      have ht := hSector a (Z v) hv
      exact ⟨(E.decode a ha _).mpr ht.1, (E.decode a ha _).mpr ht.2⟩
    have hu : Z * (unitaryOp V * Z) = unitaryOp V * Z :=
      ContinuousLinearMap.ext fun v => (h v).1
    have hv : Z * (unitaryOp V.symm * Z) = unitaryOp V.symm * Z :=
      ContinuousLinearMap.ext fun v => (h v).2
    have he : star (unitaryOp V.symm) = unitaryOp V := V.symm.adjoint_eq_symm
    have hz : star Z = Z := (E.resolve.1 _).1.star_eq
    have ht : Z * (unitaryOp V * Z) = Z * unitaryOp V := by
      simpa only [star_mul, he, hz, mul_assoc] using congrArg star hv
    exact hu.symm.trans ht
  · rw [E.dates a (lt_of_not_ge ha)]
    exact Commute.zero_right _

private theorem exit_commute_of {V : Unitary x.H x.H}
    (hSector : ∀ a v, ExitBands.Sector E.bands a v →
      ExitBands.Sector E.bands a (V v) ∧ ExitBands.Sector E.bands a (V.symm v))
    (outcome : Option ℕ) : Function.Commute V (E.Z outcome) := by
  intro v
  cases outcome with
  | some a => exact DFunLike.congr_fun (exit_some_commute E hSector a).eq v
  | none =>
    let R := unitaryOp V
    let diff := fun l => R (E.Z l v) - E.Z l (R v)
    have hDiff : HasSum diff 0 := by
      simpa only [diff, sub_self] using (R.hasSum (E.resolve.2.2 v)).sub (E.resolve.2.2 (R v))
    have hZero (l : Option ℕ) (hl : l ≠ none) : diff l = 0 := by
      cases l with
      | none => exact (hl rfl).elim
      | some a => exact sub_eq_zero.mpr (DFunLike.congr_fun (exit_some_commute E hSector a).eq v)
    exact sub_eq_zero.mp ((hasSum_single none hZero).unique hDiff)

/-- The partner-only scalar action commutes with every original exit outcome. -/
theorem partnerOnly_sign_exit (outcome : Option ℕ) :
    Function.Commute (partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign) (E.Z outcome) := by
  refine exit_commute_of E (fun a v hv => ⟨?_, ?_⟩) outcome
  · have h := partner_inverse_split (partnerOnly_sign_split P)
    rw [physical_sign_symm] at h
    simpa only [LinearIsometryEquiv.symm_symm] using
      exit_sector_symm E h x.θ.boundary.symmetry.onSign (sign_mask _) (fun _ => sign_valid) hv
  · exact exit_sector_symm E (partnerOnly_sign_split P)
      x.θ.boundary.symmetry.onSign (sign_mask _) (fun _ => sign_valid) hv

/-- The partner-only rest rotation commutes with every original exit outcome. -/
theorem partnerOnly_rotation_exit (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (outcome : Option ℕ) :
    Function.Commute
      (partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L))
      (E.Z outcome) := by
  refine exit_commute_of E (fun a v hv => ⟨?_, ?_⟩) outcome
  · have h := partner_inverse_split (partnerOnly_rotation_split P L hL)
    rw [partner_boost_inverse] at h
    simpa only [LinearIsometryEquiv.symm_symm] using
      exit_sector_symm E h (x.F.helicity (inverseBoost L))
        (partnerMask_rotation P (inverseBoost L) (vacancyInverse_rest L hL))
        (fun _ => transform_valid (inverseBoost L)) hv
  · exact exit_sector_symm E (partnerOnly_rotation_split P L hL) (x.F.helicity L)
      (partnerMask_rotation P L hL) (fun _ => transform_valid L) hv

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {factors : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w factors J F} {s : IdleLaw.Setting}
  {P : Opening B s} (E : Exit P)

/-- The partner-only scalar action commutes with every original exit outcome. -/
theorem partnerOnly_sign_exit (outcome : Option ℕ) :
    Function.Commute (partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign) (E.Z outcome) :=
  OriginalWalk.partnerOnly_sign_exit (OriginalWalk.ofExit E) outcome

/-- The partner-only rest rotation commutes with every original exit outcome. -/
theorem partnerOnly_rotation_exit (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (outcome : Option ℕ) :
    Function.Commute
      (partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L))
      (E.Z outcome) :=
  OriginalWalk.partnerOnly_rotation_exit (OriginalWalk.ofExit E) L hL outcome

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
