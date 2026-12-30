import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitAcceptance
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveMomentum
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

/-! The exact canonical price cell factors into the true energy and physical momentum cuts.
The common moving digit patch localizes the momentum cut in the assigned realization. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.MovingDigitPriceLoss

open MovingDigitSupply (digits digits_pos)
open MovingRowSet (Supply Charts row state attachment)
open MovingDigitCode (patch rowColumn code)
open private patchRadius digitState digitState_reads transport from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitCode
open private activeAttachment from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet
open private total space from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum
open private rep from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients
open private freeTotal_eq_mass_mul energyProjection_of_shell from
  QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

variable {c : Constants}

/-- The normalized energy half-width of the canonical price cell. -/
def energyWidth (t : Body.Trial) (R : ℝ) : ℝ :=
  (t.narrow.map (fun z => R ^ (-5 / 3 + 4 * z.τ))).getD (R ^ (1 / 32 : ℝ))

/-- The normalized momentum radius of the canonical price cell. -/
def momentumWidth (t : Body.Trial) (R : ℝ) : ℝ :=
  (t.narrow.map (fun z => R ^ (-1 + 4 * z.τ))).getD (R ^ (1 / 32 : ℝ))

/-- The dimensionful energy interval for the true Hamiltonian. -/
def energyBand (c : Constants) (t : Body.Trial) (R : ℝ) : Set ℝ :=
  Icc (c.mass * (R - energyWidth t R)) (c.mass * (R + energyWidth t R))

/-- The momentum ball in the original joint-charge coordinates. -/
def momentumBand (c : Constants) (t : Body.Trial) (R : ℝ) : Set Space3 :=
  {p | ‖p‖ / c.mass ≤ momentumWidth t R}

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

theorem measurable_momentumBand (c : Constants) (t : Body.Trial) (R : ℝ) :
    MeasurableSet (momentumBand c t R) :=
  measurableSet_le (measurable_id.norm.div_const _) measurable_const

/-- The joint price test uses the actual energy marginal and the actual
momentum marginal of one canonical joint charge. -/
theorem priceCell_eq_inter (t : Body.Trial) (R : ℝ) :
    Body.priceCell (c := c) t R =
      (Prod.fst ⁻¹' energyBand c t R) ∩ (Prod.snd ⁻¹' momentumBand c t R) := by
  ext p
  change |p.1 / c.mass - R| ≤ energyWidth t R ∧ ‖p.2‖ / c.mass ≤ momentumWidth t R ↔
    (c.mass * (R - energyWidth t R) ≤ p.1 ∧ p.1 ≤ c.mass * (R + energyWidth t R)) ∧
      ‖p.2‖ / c.mass ≤ momentumWidth t R
  rw [abs_le, ← le_div_iff₀' (mass_pos c), ← div_le_iff₀' (mass_pos c)]
  constructor <;> intro h <;> exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩

theorem priceCell_projection (x : Realized c) (t : Body.Trial) (R : ℝ) :
    x.C.charge.P (Body.priceCell (c := c) t R) =
      x.D.energy.P (energyBand c t R) *
        x.C.charge.P (Prod.snd ⁻¹' momentumBand c t R) := by
  have hE : MeasurableSet (energyBand c t R) := measurableSet_Icc
  rw [priceCell_eq_inter, x.C.charge.inter _ _ (measurable_fst hE)
    (measurable_snd (measurable_momentumBand c t R)), ← x.C.energy _ hE]

/-- Separate true energy and momentum bounds add to a uniform norm-loss
bound on the literal joint price projection. -/
theorem priceCell_loss_of_marginals (x : Realized c) (t : Body.Trial) (R : ℝ)
    (v : x.H.E) :
    ‖v - x.C.charge.P (Body.priceCell (c := c) t R) v‖ ≤
      ‖v - x.D.energy.P (energyBand c t R) v‖ +
        ‖v - x.C.charge.P (Prod.snd ⁻¹' momentumBand c t R) v‖ := by
  let A := x.D.energy.P (energyBand c t R)
  let B := x.C.charge.P (Prod.snd ⁻¹' momentumBand c t R)
  rw [priceCell_projection]
  change ‖v - A (B v)‖ ≤ ‖v - A v‖ + ‖v - B v‖
  calc
    _ = ‖(v - A v) + A (v - B v)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖v - A v‖ + ‖A (v - B v)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl ((fromSpectral x.D.energy).toEvents.contract
      (show MeasurableSet (energyBand c t R) from measurableSet_Icc) (v - B v))

private theorem spectral_loss_mono {H : Hilbert} (A : Spectrum H) {I K : Set ℝ}
    (hI : MeasurableSet I) (hK : MeasurableSet K) (hIK : I ⊆ K) (v : H.E) :
    ‖v - A.P K v‖ ≤ ‖v - A.P I v‖ := by
  have hKp : IsStarProjection (A.P K) := by
    refine ⟨?_, A.symm K hK⟩
    change A.P K * A.P K = A.P K
    rw [← A.inter _ _ hK hK, inter_self]
  have he : A.P K (A.P I v) = A.P I v := by
    have hp := A.inter K I hK hI
    rw [inter_eq_right.mpr hIK] at hp
    exact congrArg (fun T : Op H => T v) hp.symm
  have h := ((1 - A.P K).le_opNorm (v - A.P I v)).trans
    (mul_le_mul_of_nonneg_right hKp.one_sub.norm_le (norm_nonneg _))
  change ‖(v - A.P I v) - A.P K (v - A.P I v)‖ ≤ 1 * ‖v - A.P I v‖ at h
  rw [map_sub, he, one_mul,
    show (v - A.P I v) - (A.P K v - A.P I v) = v - A.P K v by abel] at h
  exact h

/-- The assignment's narrow transfer controls the exact canonical energy
price whenever the widened interval fits in that trial's price width.
Its input must be in the fixed compression. -/
theorem eventually_energy_loss_of_fixed (x : Realized c) {f : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment f p)
    (q : ℝ) (hq : 0 < q) :
    ∀ᶠ m in atTop, ∀ (t : Body.Trial) (R s u : ℝ),
      s ∈ Icc (m / 2) (2 * m) → u ∈ Icc (m / 2) (2 * m) → s ≤ u →
      R - energyWidth t R ≤ s - m ^ (-q) → u + m ^ (-q) ≤ R + energyWidth t R →
      ∀ v, M.fixed v = v → M.compressed.P (Icc s u) v = v →
        ‖x.J v - x.D.energy.P (energyBand c t R) (x.J v)‖ ≤ m ^ (-q) * ‖v‖ := by
  filter_upwards [M.narrow q hq] with m hm
  intro t R s u hs hu hsu hlo hhi v hv hband
  have hE : MeasurableSet (energyBand c t R) := measurableSet_Icc
  refine (spectral_loss_mono x.D.energy measurableSet_Icc hE ?_ (x.J v)).trans
    (hm s hs u hu hsu v hv hband)
  intro e he
  exact ⟨(mul_le_mul_of_nonneg_left hlo (mass_pos c).le).trans he.1,
    he.2.trans (mul_le_mul_of_nonneg_left hhi (mass_pos c).le)⟩

/-- A shell estimate in normalized ordinary energy supplies an exact
ordinary spectral cutoff in the dimensionful trial window. -/
theorem ordinary_energy_fixes_of_wave (x : Realized c) (t : Body.Trial) (R : ℝ)
    (v : x.H.E) (support : ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n v k σ ≠ 0 →
        Body.energy c k ∈ Icc (R - energyWidth t R) (R + energyWidth t R)) :
    x.F.energy.P (energyBand c t R) v = v := by
  apply energyProjection_of_shell x (show MeasurableSet (energyBand c t R) from measurableSet_Icc)
  intro n
  filter_upwards [support n] with k hk σ hne
  rw [freeTotal_eq_mass_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hk σ hne).1 (mass_pos c).le,
    mul_le_mul_of_nonneg_left (hk σ hne).2 (mass_pos c).le⟩

/-- A cell-centred ordinary energy enclosure fits the trial's price band
when its radius plus the centre displacement fits the exact half-width. -/
theorem ordinary_energy_fixes_of_positioned_wave (x : Realized c) (a : Cell)
    (t : Body.Trial) (R ρ : ℝ) (v : x.H.E)
    (position : |a.mid - R| + ρ ≤ energyWidth t R)
    (support : ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n v k σ ≠ 0 → |Body.energy c k - a.mid| ≤ ρ) :
    x.F.energy.P (energyBand c t R) v = v := by
  apply ordinary_energy_fixes_of_wave x t R v
  intro n
  filter_upwards [support n] with k hk σ hn
  have h := (abs_sub_le (Body.energy c k) a.mid R).trans (add_le_add (hk σ hn) le_rfl)
  have ht := abs_le.mp (h.trans (by simpa only [add_comm] using position))
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A nearby ordinary vector in the exact price band controls the installed
energy loss. The distance is measured after changing from the field
identification to the spectral identification. -/
theorem installed_energy_loss_of_comparison (x : Realized c) (t : Body.Trial) (R : ℝ)
    (v w : x.H.E) (hw : x.F.energy.P (energyBand c t R) w = w) :
    ‖x.J v - x.D.energy.P (energyBand c t R) (x.J v)‖ ≤ ‖(x.J.trans x.energyMap) v - w‖ := by
  let E := energyBand c t R
  let P := x.F.energy.P E
  let U := x.J.trans x.energyMap
  have hE : MeasurableSet E := measurableSet_Icc
  have hP : IsStarProjection P := by
    refine ⟨?_, x.F.energy.symm E hE⟩
    change x.F.energy.P E * x.F.energy.P E = x.F.energy.P E
    rw [← x.F.energy.inter _ _ hE hE, inter_self]
  have he : x.energyMap (x.D.energy.P E (x.J v)) = P (U v) := by
    rw [x.C.energy E hE, x.Q.charges _ (measurable_fst hE), ← x.F.totalEnergy E hE]
    rfl
  have hz : (1 - P) w = 0 := sub_eq_zero.mpr hw.symm
  calc
    _ = ‖(1 - P) (U v)‖ := by
      rw [← x.energyMap.norm_map (x.J v - x.D.energy.P E (x.J v)), map_sub, he]
      rfl
    _ = ‖(1 - P) (U v - w)‖ := by rw [map_sub, hz, sub_zero]
    _ ≤ _ := ((1 - P).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hP.one_sub.norm_le (norm_nonneg _)).trans_eq (one_mul _))

private def spatialCharacter (c : Constants) (y p : Space3) : ℂ :=
  character c.hbar (0, y) (0, p)

private theorem spatialCharacter_borel (c : Constants) (y : Space3) :
    IsBoundedBorel (spatialCharacter c y) := by
  obtain ⟨hm, C, hC⟩ := charBB c.hbar (0, y)
  exact ⟨hm.comp (measurable_const.prodMk measurable_id), C, fun z => hC (0, z)⟩

private theorem spatialCharacter_determines (c : Constants) : Determines (spatialCharacter c) := by
  intro μ ν _ _ h
  let i : Space3 → Four := fun p => (0, p)
  have hi : Measurable i := measurable_const.prodMk measurable_id
  have he : Measure.map i μ = Measure.map i ν := by
    apply charDetermines c.quantum
    intro y
    rw [integral_map hi.aemeasurable (charBB c.hbar y).1.aestronglyMeasurable,
      integral_map hi.aemeasurable (charBB c.hbar y).1.aestronglyMeasurable]
    simpa [i, spatialCharacter, character] using h y.2
  have hh := congrArg (Measure.map (Prod.snd : Four → Space3)) he
  rwa [Measure.map_map measurable_snd hi, Measure.map_map measurable_snd hi, show Prod.snd ∘ i = id from rfl,
    Measure.map_id, Measure.map_id] at hh

private theorem assigned_chart_commute_spatial_character (x : Realized c) {f : Factors x}
    (hf : Assigned x f) (y : Space3) (v : x.H.E) :
    let T := x.F.charge.bounded (character c.hbar (0, y))
    (x.J.trans x.energyMap) (T v) = T ((x.J.trans x.energyMap) v) := by
  let T := x.F.charge.bounded (character c.hbar (0, y))
  have hc (U : Unitary x.H x.H)
      (hU : U ∈ [f.particle, f.radial, f.regular, f.placement, f.binding,
        f.clockRotation, f.occupied, f.emission]) (z : x.H.E) :
      U (T z) = T (U z) :=
    (f.symmetries U hU).2.2.2.1 y z
  have hi (z : x.H.E) : f.clockRotation.symm (T z) = T (f.clockRotation.symm z) := by
    apply f.clockRotation.injective
    rw [f.clockRotation.apply_symm_apply, hc f.clockRotation (by simp), f.clockRotation.apply_symm_apply]
  change (x.J.trans x.energyMap) (T v) = T ((x.J.trans x.energyMap) v)
  rw [hf.2.1, hf.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hc f.emission (by simp), hc f.occupied (by simp), hi, hc f.binding (by simp),
    hc f.placement (by simp), hc f.regular (by simp), hc f.radial (by simp)]

/-- The assigned field chart transports the ordinary momentum event to the
physical momentum event. This uses the spatial translation equivariance
of the assigned factors and uniqueness of the spatial character law. -/
theorem assigned_momentum_cut (x : Realized c) {f : Factors x} (hf : Assigned x f)
    {S : Set Space3} (hS : MeasurableSet S) (v : x.H.E) :
    x.C.charge.P (Prod.snd ⁻¹' S) (x.J v) =
      x.J (x.F.charge.P (Prod.snd ⁻¹' S) v) := by
  let A := (marginal x.F.charge measurable_snd).spectral
  let U := x.J.trans x.energyMap
  have law (z : x.H.E) : A.law (U z) = A.law z := by
    let := A.finite (U z)
    let := A.finite z
    apply spatialCharacter_determines c
    intro y
    have hc : spatialCharacter c y ∘ Prod.snd = character c.hbar (0, y) := by
      funext p
      simp [spatialCharacter, character]
    rw [← boundedDiag A (spatialCharacter_borel c y), ← boundedDiag A (spatialCharacter_borel c y),
      marginalBounded x.F.charge measurable_snd (spatialCharacter_borel c y), hc,
      ← assigned_chart_commute_spatial_character x hf y z, U.inner_map_map]
  apply x.energyMap.injective
  rw [x.Q.charges _ (measurable_snd hS)]
  change A.P S (U v) = U (A.P S v)
  simpa only [boundedInd A hS] using transferBounded law (indBB hS) v

section Code

variable {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C τ : ℝ}
  (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
  (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : M.first ≤ a.scaleIndex) (hband : a.band.Nonempty)

private theorem state_ext_of_raw {N : ℕ} {v w : MovingCellCoefficients.State a c M.first N}
    (h : ∀ n i σ, (fun z : MovingCellCoefficients.Base × Shell n =>
      MovingCellCoefficients.raw v n i z.1 z.2 σ) =ᵐ[volume] fun z =>
        MovingCellCoefficients.raw w n i z.1 z.2 σ) :
    v = w := by
  ext ⟨n, i⟩
  filter_upwards [ae_all_iff.mpr (h n i.val)] with z hz
  ext σ
  simpa only [MovingCellCoefficients.raw, dite_eq_left i.property, rep] using hz σ

private theorem cut_digitState (i : Fin (digits a.scaleIndex)) {U : Set Space3}
    (hU : MeasurableSet U) (hpatch : ∀ z ∈ patch a, z.2 ∈ U) :
    MovingAttachmentMomentum.input hU (digitState (c := c) a ha hfirst hband i) =
      digitState a ha hfirst hband i := by
  apply state_ext_of_raw a
  intro n j σ
  filter_upwards [MovingAttachmentMomentum.input_raw hU (digitState (c := c) a ha hfirst hband i) n j σ,
    digitState_reads (c := c) a ha hfirst hband i n j σ] with z hz hr
  rw [hz, hr]
  by_cases hn : n = 0 ∧ j = MovingDigitCode.digitIndex i
  · obtain ⟨rfl, rfl⟩ := hn
    simp only [true_and, ite_true]
    rw [show Body.momentum c z.2 = 0 by simp [Body.momentum], add_zero]
    by_cases hp : z.1 ∈ patch a
    · rw [ite_eq_left (hpatch z.1 hp)]
    · simp [MovingDigitCode.profile, indicator_of_notMem hp]
  · simp [hn]

private theorem attach_momentum_ket (i : Fin (digits a.scaleIndex)) {U : Set Space3}
    (hU : MeasurableSet U) (hpatch : ∀ z ∈ patch a, z.2 ∈ U) :
    RowMomentum.cut x U (code S F a ha hfirst hband (ket i)) =
      code S F a ha hfirst hband (ket i) := by
  have hstate (P Q : ProductCoordinates x M.first a) (e : P = Q) (z : Q.H.E) :
      cast (congrArg (fun D : ProductCoordinates x M.first a => D.H.E) e) ((transport a e).symm z) = z := by
    subst Q
    rfl
  rw [MovingDigitCode.code_ket, MovingRowSet.attach_state,
    show state S F a (rowColumn S F a ha hfirst hband i) =
      digitState (c := c) a ha hfirst hband i from hstate _ _ _ _]
  rw [attachment, dite_eq_left ⟨hfirst, hband⟩]
  let A : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a, rfl, hband⟩
  let G := S.family a.scaleIndex hfirst
  let margin := S.margin a hfirst
  let ho := MovingPhysicalBlocks.raw_blocks (first := M.first) x G A (digits_pos _) margin (S.start.trans hfirst)
  let J := MovingPhysicalAttachment.attach (first := M.first) x G A (digits_pos _) margin ho
  let v := digitState (c := c) a ha hfirst hband i
  change RowMomentum.cut x U (J v) = J v
  exact (MovingAttachmentMomentum.attach_cut x G A (digits_pos _) margin ho hU v).symm.trans
    (congrArg J (cut_digitState a ha hfirst hband i hU hpatch))

/-- A momentum event containing the base patch fixes the ordinary digit
space exactly, uniformly over all superpositions. -/
theorem ordinary_momentum_fixes {U : Set Space3} (hU : MeasurableSet U)
    (hpatch : ∀ z ∈ patch a, z.2 ∈ U) (u : (Dits (digits a.scaleIndex)).E) :
    RowMomentum.cut x U (code S F a ha hfirst hband u) = code S F a ha hfirst hband u := by
  let V := code S F a ha hfirst hband
  have he : (RowMomentum.cut x U).toLinearMap.comp V.toLinearMap = V.toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin (digits a.scaleIndex)) ℂ).toBasis.ext
    exact fun i => attach_momentum_ket S F a ha hfirst hband i hU hpatch
  exact congrArg (fun T : (Dits (digits a.scaleIndex)).E →ₗ[ℂ] x.H.E => T u) he

/-- Every momentum cut of an ordinary digit codeword also stays in the
same physical reserve cell. This is the moving-reserve reduction law. -/
theorem ordinary_momentum_cut_mem {U : Set Space3} (hU : MeasurableSet U)
    (u : (Dits (digits a.scaleIndex)).E) :
    RowMomentum.cut x U (code S F a ha hfirst hband u) ∈ range (attachment x S a) :=
  MovingReserveMomentum.range_cut x S a hU
    (MovingDigitCode.code_range_attachment S F a ha hfirst hband (mem_range_self u))

/-- A checkable sufficient momentum radius in canonical units. -/
theorem patch_momentum_le (z : ℝ × Space3) (hz : z ∈ patch a) :
    ‖z.2‖ ≤ ((r a.dyad) ^ (-1 / 4 : ℝ) + (r a.dyad) ^ (-2 : ℝ)) / 2 := by
  change dist z (a.mid, 0) ≤ patchRadius a at hz
  rw [Prod.dist_eq] at hz
  have hp : ‖z.2‖ ≤ patchRadius a := by simpa only [dist_zero_right] using (max_le_iff.mp hz).2
  exact hp.trans (div_le_div_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num))

private theorem physical_momentumBand_eq (t : Body.Trial) (R : ℝ) :
    RowMomentum.cut x {p | ‖p‖ ≤ momentumWidth t R} =
      x.F.charge.P (Prod.snd ⁻¹' momentumBand c t R) := by
  have hs := BindingCompletionGraph.insertion_energy_eq c 1
  simp only [mul_one, one_div] at hs
  unfold RowMomentum.cut
  apply congrArg x.F.charge.P
  ext p
  change ‖(c.length / c.hbar) • p.2‖ ≤ momentumWidth t R ↔ ‖p.2‖ / c.mass ≤ momentumWidth t R
  rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mass_pos c).le), div_eq_inv_mul]

/-- If the exact trial momentum radius contains the common base patch, the
physical momentum factor of the price projection loses no code mass. -/
theorem installed_momentum_fixes (hf : Assigned x f) (t : Body.Trial) (R : ℝ)
    (hpatch : ∀ z ∈ patch a, ‖z.2‖ ≤ momentumWidth t R) (u : (Dits (digits a.scaleIndex)).E) :
    x.C.charge.P (Prod.snd ⁻¹' momentumBand c t R) (x.J (code S F a ha hfirst hband u)) =
      x.J (code S F a ha hfirst hband u) := by
  rw [assigned_momentum_cut x hf (measurable_momentumBand c t R), ← physical_momentumBand_eq t R]
  exact congrArg x.J (ordinary_momentum_fixes S F a ha hfirst hband
    (measurableSet_le measurable_id.norm measurable_const) hpatch u)

/-- Exact momentum support reduces the uniform joint price loss required
by `MovingDigitAcceptance.accepted_code` to the true energy marginal. -/
theorem installed_priceCell_loss_of_energy (hf : Assigned x f) (t : Body.Trial) (R : ℝ)
    (hpatch : ∀ z ∈ patch a, ‖z.2‖ ≤ momentumWidth t R)
    {ε : ℝ} (energy : ∀ u : (Dits (digits a.scaleIndex)).E,
      let v := x.J (code S F a ha hfirst hband u)
      ‖v - x.D.energy.P (energyBand c t R) v‖ ≤ ε * ‖u‖)
    (u : (Dits (digits a.scaleIndex)).E) :
    let v := x.J (code S F a ha hfirst hband u)
    ‖v - x.C.charge.P (Body.priceCell (c := c) t R) v‖ ≤ ε * ‖u‖ := by
  dsimp only
  rw [priceCell_projection, mul_apply_eq_comp, installed_momentum_fixes S F a ha hfirst hband hf t R hpatch]
  exact energy u

/-- For ordinary-width trials at radius at least one, the prescribed
momentum window contains the common patch without an extra width premise. -/
theorem plain_priceCell_loss_of_energy (hf : Assigned x f) (t : Body.Trial) (R : ℝ)
    (hplain : t.narrow = none) (hR : 1 ≤ R)
    {ε : ℝ} (energy : ∀ u : (Dits (digits a.scaleIndex)).E,
      let v := x.J (code S F a ha hfirst hband u)
      ‖v - x.D.energy.P (energyBand c t R) v‖ ≤ ε * ‖u‖)
    (u : (Dits (digits a.scaleIndex)).E) :
    let v := x.J (code S F a ha hfirst hband u)
    ‖v - x.C.charge.P (Body.priceCell (c := c) t R) v‖ ≤ ε * ‖u‖ := by
  refine installed_priceCell_loss_of_energy S F a ha hfirst hband hf t R ?_ energy u
  intro z hz
  have hr : 1 ≤ r a.dyad := one_le_pow₀ (by norm_num)
  have hrad : ((r a.dyad) ^ (-1 / 4 : ℝ) + (r a.dyad) ^ (-2 : ℝ)) / 2 ≤ 1 := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hr (show (-1 / 4 : ℝ) ≤ 0 by norm_num),
      Real.rpow_le_one_of_one_le_of_nonpos hr (show (-2 : ℝ) ≤ 0 by norm_num)]
  have hw : 1 ≤ momentumWidth t R := by
    rw [momentumWidth, hplain]
    exact Real.one_le_rpow hR (by norm_num)
  exact (patch_momentum_le a z hz).trans (hrad.trans hw)

/-- Separate uniform physical marginal estimates suffice for one code
that satisfies the literal accepted clause on the whole unit sphere. -/
theorem accepted_code_of_marginals {w : Field x} {J : ℝ} {barrier : Barrier}
    (B : QG.Canonical.BH.System w f J barrier) (t : Body.Trial) (R : ℝ)
    (hf : Assigned x f) {εEnergy εMomentum δ : ℝ}
    (hε : 0 ≤ εEnergy + εMomentum) (hε₁ : εEnergy + εMomentum < 1)
    (hw : t.falling → MovingDigitMovingChance.TrialWindow a (QG.Canonical.BH.Body.totalMass B t R)
      (if t.narrow.isSome then δ * R else R ^ (1 / 32 : ℝ)))
    (budget : t.falling → (2 * (εEnergy + εMomentum)) ^ 2 ≤ δ)
    (energy : ∀ u : (Dits (digits a.scaleIndex)).E,
      let v := x.J (code S F a ha hfirst hband u)
      ‖v - x.D.energy.P (energyBand c t R) v‖ ≤ εEnergy * ‖u‖)
    (momentum : ∀ u : (Dits (digits a.scaleIndex)).E,
      let v := x.J (code S F a ha hfirst hband u)
      ‖v - x.C.charge.P (Prod.snd ⁻¹' momentumBand c t R) v‖ ≤ εMomentum * ‖u‖) :
    ∃ W : Iso (Dits (digits a.scaleIndex)) x.H,
      (∀ u, ‖W u - x.J (code S F a ha hfirst hband u)‖ ≤ 2 * (εEnergy + εMomentum) * ‖u‖) ∧
      (∀ u, ‖u‖ = 1 → QG.Canonical.BH.Body.accepted B t R δ (W u)) := by
  apply MovingDigitAcceptance.accepted_code S F a ha hfirst hband B t R hf hε hε₁ hw budget
  intro u
  rw [add_mul]
  exact (priceCell_loss_of_marginals x t R _).trans (add_le_add (energy u) (momentum u))

/-- The fixed compression annihilates the literal moving code when the
assignment uses this same reserve. Thus its narrow transfer cannot use
a nonzero moving codeword itself as the fixed input. -/
theorem fixed_code_zero (hmoving : M.moving = MovingReserveSum.projection (attachment x S))
    (u : (Dits (digits a.scaleIndex)).E) :
    M.fixed (code S F a ha hfirst hband u) = 0 := by
  let v := code S F a ha hfirst hband u
  have hmem : v ∈ range (attachment x S a) :=
    MovingDigitCode.code_range_attachment S F a ha hfirst hband (mem_range_self u)
  have hm : M.moving v = v := by
    rw [hmoving]
    change (total (attachment x S)).starProjection v = v
    apply Submodule.starProjection_eq_self_iff.mpr
    exact Submodule.le_topologicalClosure _ (le_iSup (space (attachment x S)) a hmem)
  have hp : M.P true v = v := by
    have h := congrArg (fun T : Op x.H => T v) M.reserved.2
    change M.P true (M.moving v) = M.moving v at h
    rwa [hm] at h
  have hz : M.P false v = 0 := by
    have h := congrArg (fun T : Op x.H => T v) M.distinct
    change M.P false (M.P true v) = 0 at h
    rwa [hp] at h
  change M.fixed v = 0
  rw [M.pa]
  simp only [add_apply, sub_apply, hz, hp, hm,
    sub_self, add_zero]

end Code

end QG.Scalar.Binding.MovingDigitPriceLoss
