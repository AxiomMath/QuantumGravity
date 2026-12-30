import QG.Scalar.Laboratory.Communication.Offers.StageCircles
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.Laboratory.Dials.DialVacuumExcitation

/-! Scalar sign on the finite, addressed Fourier blocks. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace Topology
open QG.ScalarModel QG.Boson
open QG.ScalarModel.Lab (excite Frequency ω Ordinary Means Step Program Opening cell)
open QG.Canonical.Timing QG.Canonical.CellPatterns QG.Scalar.Laboratory
open QG.Recognition QG.Canonical.InstalledSupply

namespace QG.Scalar.Measurements.Laboratory.StageParity

variable {c : Constants} {x : Realized c}

open private dropSlot_quasiMeasurePreserving from QG.Scalar.Laboratory.Dials.DialVacuumExcitation

private theorem excite_sign {f : Amp} (hf : TensorOnly f) {v u v' u' : x.H.E}
    (h : excite x f v u) (h' : excite x f v' u')
    (hv : v' = x.θ.boundary.symmetry.sign v) :
    u' = x.θ.boundary.symmetry.sign u := by
  subst v'
  let W : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply W.ext
  intro n
  change x.F.wave n u' =ᵐ[volume] x.F.wave n (x.θ.boundary.symmetry.sign u)
  cases n with
  | zero =>
    filter_upwards [h.1, h'.1, QG.Scalar.Binding.RowSign.wave_sign x.θ.boundary.symmetry 0 u] with k hu hu' hs
    funext a
    rw [hu', hs a, hu]
    simp
  | succ n =>
    have hTensor : ∀ᵐ k : Shell (n + 1) ∂volume, ∀ i : Fin (n + 1), f (k i) sc = 0 :=
      ae_all_iff.mpr fun i =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) => (volume : Measure Space3)) i).ae hf
    have hStock : ∀ᵐ k : Shell (n + 1) ∂volume, ∀ i : Fin (n + 1), ∀ σ : Spins n,
        x.F.wave n (x.θ.boundary.symmetry.sign v) (k ∘ i.succAbove) σ =
          QG.Scalar.Binding.RowSign.weight σ * x.F.wave n v (k ∘ i.succAbove) σ :=
      ae_all_iff.mpr fun i =>
        (dropSlot_quasiMeasurePreserving n i).ae (QG.Scalar.Binding.RowSign.wave_sign x.θ.boundary.symmetry n v)
    filter_upwards [h.2 n, h'.2 n, hTensor, hStock,
      QG.Scalar.Binding.RowSign.wave_sign x.θ.boundary.symmetry (n + 1) u] with k hu hu' ht hv hs
    funext a
    rw [hu' a, hs a, hu a]
    conv_rhs => rw [← mul_assoc, mul_comm (QG.Scalar.Binding.RowSign.weight a), mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hv i]
    by_cases hi : a i = sc
    · simp [hi, ht i]
    · have he : QG.Scalar.Binding.RowSign.weight a = QG.Scalar.Binding.RowSign.weight (a ∘ i.succAbove) := by
        unfold QG.Scalar.Binding.RowSign.weight
        rw [Fin.prod_univ_succAbove _ i]
        simp [hi]
      rw [he]
      ring

/-- A sign-invariant stock projection gives sign-equivariant tensor dial
columns, including when the stock contains both parities. -/
theorem dial_columns_commute_sign {r : ℕ} (B : DialBank x r)
    (hQ : Function.Commute B.Q x.θ.boundary.symmetry.sign) (s : Preset) (k : Frequency r) :
    Function.Commute (B.V s k) x.θ.boundary.symmetry.sign :=
  fun v => excite_sign (B.smooth s k).2 (B.one s k v)
    (B.one s k (x.θ.boundary.symmetry.sign v)) (hQ v)

/-- Equivariance of a column under a unitary also holds for its adjoint. -/
theorem adjoint_commute_unitary {H : Hilbert} (U : Unitary H H) (V : Op H)
    (h : Function.Commute V U) : Function.Commute V.adjoint U := by
  intro v
  apply ext_inner_right ℂ
  intro z
  obtain ⟨z, rfl⟩ := U.surjective z
  rw [ContinuousLinearMap.adjoint_inner_left, h, U.inner_map_map, U.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left]

/-- The compressed addressed matrix preserves scalar sign on both parities
when the physical dial columns and the operator entries intertwine sign. -/
theorem presetMatrix_commute {r : ℕ} (B : DialBank x r)
    (E : Preset → Frequency r → Frequency r → Op x.H) (U : Unitary x.H x.H)
    (hV : ∀ s k, Function.Commute (B.V s k) U)
    (hE : ∀ s i j, Function.Commute (E s i j) U) :
    Function.Commute (dialPresetMatrix B E) U := by
  have hA (s : Preset) (k : Frequency r) : Function.Commute (B.V s k).adjoint U :=
    adjoint_commute_unitary U _ (hV s k)
  intro v
  simp only [dialPresetMatrix, sum_apply, mul_apply_eq_comp, map_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [hA s j v, hE s i j _, hV s i _]

/-- Sign equivariance of the full smooth drive passes through every exact
Fourier matrix entry. -/
theorem entry_commute {ι : Type} [Fintype ι] {w : Field x} {A : OscFrame w ι}
    {D : Ordinary A} {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    (C : Circle D S ε y g t) (U : Unitary x.H x.H)
    (hB : ∀ u, Function.Commute (C.B u) U) {r : ℕ} (i j : Frequency r) :
    Function.Commute (C.entry i j) U := by
  let F (u : ℝ) : Op x.H := cis ((ω j - ω i) * u) • C.B u
  have hCis : Continuous cis := by unfold cis; fun_prop
  have hF : Continuous F :=
    (hCis.comp (continuous_const.mul continuous_id)).smul (C.regular.1 0).continuous
  have hInt := hF.intervalIntegrable (μ := volume) (-8 : ℝ) 8
  have hComm (u : ℝ) (v : x.H.E) : F u (U v) = U (F u v) := by
    change (cis ((ω j - ω i) * u) • C.B u) (U v) = U ((cis ((ω j - ω i) * u) • C.B u) v)
    rw [smul_apply, smul_apply, map_smul, hB u v]
  intro v
  have hIntegral : (∫ u in (-8 : ℝ)..8, F u) (U v) = U ((∫ u in (-8 : ℝ)..8, F u) v) := by
    let atV := ContinuousLinearMap.apply ℂ x.H.E v
    let atUV := ContinuousLinearMap.apply ℂ x.H.E (U v)
    change atUV (∫ u in (-8 : ℝ)..8, F u) = ((unitaryOp U).comp atV) (∫ u in (-8 : ℝ)..8, F u)
    rw [← atUV.intervalIntegral_comp_comm hInt, ← ((unitaryOp U).comp atV).intervalIntegral_comp_comm hInt]
    exact congrArg (fun f : ℝ → x.H.E => ∫ u in (-8 : ℝ)..8, f u) (funext fun u => hComm u v)
  have hScalar : (if i = j then ω j • (1 : Op x.H) else 0) (U v) =
      U ((if i = j then ω j • (1 : Op x.H) else 0) v) := by
    split_ifs <;> simp [← Complex.coe_smul]
  change ((if i = j then ω j • (1 : Op x.H) else 0) +
      (16 : ℝ)⁻¹ • (∫ u in (-8 : ℝ)..8, F u)) (U v) =
    U (((if i = j then ω j • (1 : Op x.H) else 0) +
      (16 : ℝ)⁻¹ • (∫ u in (-8 : ℝ)..8, F u)) v)
  rw [add_apply, add_apply, smul_apply, smul_apply, map_add, hScalar, hIntegral]
  simp only [← Complex.coe_smul, map_smul]

/-- One cutoff threshold and one reflected drive work for every preset on
every bank whose finite stock projection preserves scalar sign. -/
theorem preset_drive_eventually {ι : Type} [Fintype ι] {w : Field x}
    {A : Preset → OscFrame w ι} {D : ∀ s, Ordinary (A s)} {S ε : ℝ}
    {y : Preset → Means ι} {g : Preset → List (Step ι)} {t : Preset → List (ℝ × ℝ)}
    (C : ∀ s, Circle (D s) S ε (y s) (g s) (t s)) (hε : 0 < ε) (sectors : Sectors x.H)
    (hSign : x.θ.boundary.symmetry.sign = sectors.sign)
    (hMate : x.θ.boundary.symmetry.mate = sectors.mate)
    (h : ∀ s u, Function.Commute ((C s).B u) sectors.sign) :
    ∀ᶠ r in atTop, ∀ B : DialBank x r, Function.Commute B.Q x.θ.boundary.symmetry.sign →
      ∃ d : Op x.H, conjugateRows B d ∧ ∀ s, blockClock B (C s) d s := by
  filter_upwards [labPresetDrive_eventually C hε sectors hSign hMate] with r hr B hQ
  apply hr B
  exact presetMatrix_commute B _ sectors.sign
    (fun s k => hSign ▸ dial_columns_commute_sign B hQ s k)
    (fun s i j => entry_commute (C s) sectors.sign (h s) i j)

section Stock

open private dialStarProjection_commute from QG.Scalar.Laboratory.Dials.LabDialSpectator

/-- A finite approximation can be enlarged by its sign image inside a
sign-invariant ambient subspace. Orthogonal projection onto the enlarged
space intertwines the original unitary involution. -/
theorem enlarge_sign_invariant {H : Hilbert} (U : Unitary H H) (hInv : Function.Involutive U)
    {G V : Submodule ℂ H.E} (hVG : V ≤ G) [Module.Finite ℂ V]
    (hG : ∀ v ∈ G, U v ∈ G) :
    ∃ (W : Submodule ℂ H.E) (_hFinite : Module.Finite ℂ W),
      V ≤ W ∧ W ≤ G ∧
      letI : CompleteSpace W := FiniteDimensional.complete ℂ W
      Function.Commute W.starProjection U := by
  let L := U.toLinearEquiv.toLinearMap
  let W := V ⊔ V.map L
  have hFinite : Module.Finite ℂ W := by
    dsimp [W]
    infer_instance
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hMaps : ∀ v ∈ W, U v ∈ W := by
    intro v hv
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨z, hzV, rfl⟩ := Submodule.mem_map.mp hz
    change U (u + U z) ∈ W
    rw [map_add, hInv z]
    have hLeft : V ≤ W := le_sup_left
    have hRight : V.map L ≤ W := le_sup_right
    exact W.add_mem (hRight (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)) (hLeft hzV)
  have hInvMaps : ∀ v ∈ W, U.symm v ∈ W := by
    intro v hv
    rw [show U.symm v = U v from U.injective (by rw [U.apply_symm_apply, hInv])]
    exact hMaps v hv
  have hW : W ≤ G := sup_le hVG (Submodule.map_le_iff_le_comap.mpr fun v hv => hG v (hVG hv))
  exact ⟨W, hFinite, le_sup_left, hW,
    fun v => DFunLike.congr_fun (dialStarProjection_commute W U hMaps hInvMaps).eq v⟩

end Stock

section Pilot

private theorem tensor_sign_amp {f : Amp} (hf : TensorOnly f) : signAmp f =ᵐ[volume] f := by
  filter_upwards [hf] with k hk
  funext i
  by_cases hi : i = sc <;> simp [signAmp, hi, hk]

private theorem bounded_commute_of_stone {H : Hilbert} (X : Spectrum H)
    {V : ℝ → Unitary H H} (hX : Stone X V) (U : Unitary H H)
    (h : ∀ t, Function.Commute (V t) U) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (unitaryOp U) (X.bounded f) := by
  let B := X.bounded f
  have hLaw := Fields.stone_law hX hX U h
  let E := (unitaryOp U.symm).comp (B.comp (unitaryOp U))
  have he : E = B := by
    suffices hh : E.toLinearMap = B.toLinearMap by
      exact ContinuousLinearMap.ext (fun v => congrArg (fun T : H.E →ₗ[ℂ] H.E => T v) hh)
    apply (ext_inner_map _ _).mp
    intro v
    change ⟪U.symm (B (U v)), v⟫_ℂ = ⟪B v, v⟫_ℂ
    rw [← U.inner_map_map, U.apply_symm_apply]
    have hDiag : ⟪U v, B (U v)⟫_ℂ = ⟪v, B v⟫_ℂ := by
      change ⟪U v, X.bounded f (U v)⟫_ℂ = ⟪v, X.bounded f v⟫_ℂ
      rw [boundedDiag X hf, boundedDiag X hf, hLaw]
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hDiag
  apply ContinuousLinearMap.ext
  intro v
  have hEq := DFunLike.congr_fun he v
  change U.symm (B (U v)) = B v at hEq
  change U (B v) = B (U v)
  rw [← hEq, U.apply_symm_apply]

private theorem tensor_clip_commutes {w : Field x} (a : Shear c) (sectors : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {f : Amp} (hf : Amplitude f) (hTensor : TensorOnly f) {M : ℝ} (hM : 0 < M) :
    Commute (unitaryOp sectors.sign) ((w.freeΦ f).bounded (fun z => (labMomentumClip M z : ℂ))) := by
  have hc : Continuous (fun z => (labMomentumClip M z : ℂ)) :=
    Complex.continuous_ofReal.comp (labMomentumClip_smooth M 0).continuous
  have hs : HasCompactSupport (fun z => (labMomentumClip M z : ℂ)) := by
    refine (labMomentumClip_valid hM).2.1.mono ?_
    intro z hz
    exact fun h => hz (by
      change (labMomentumClip M z : ℂ) = 0
      rw [h, Complex.ofReal_zero])
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuous hc
  refine bounded_commute_of_stone _ (Fields.field_ordinary x a sectors b hx w hf) sectors.sign
    (fun t v => ?_) ⟨hc.measurable, K, hK⟩
  have hLine : TensorOnly (t • f) := by
    filter_upwards [hTensor] with k hk
    simp [Pi.smul_apply, hk]
  have hv := amplitude_smul (t : ℂ) hf
  have hFixed := sectors.displacement_congr (sign_valid hv) hv (tensor_sign_amp hLine)
  change sectors.displacement (t • f) (sectors.sign v) = sectors.sign (sectors.displacement (t • f) v)
  rw [← Complex.coe_smul, sectors.sign_displacement hv v, hFixed]

variable {n : ℕ} {S : ℝ} {w : Field x} {modes : OscFrame w (StageIndex n)}
  {hd : 0 < c.length * cell S n}

private theorem pilot_shape_scalar_zero (p : StageCenter n) (k : Fin 3) (j : Fin 10) :
    (StageTemplates.shapes c S hd (StageLayout.pilot p k j)).2 = 0 := by
  have hDil := StageTemplates.pilot_dilated c S hd p k j
  have hPure := ((triplePatternLibrary.rigid k).2.1 j).1
  ext z
  rw [(hDil.2 z).1, hPure]
  simp

private theorem pilot_p_tensor (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (p : StageCenter n) (k : Fin 3) (j : Fin 10) :
    TensorOnly (modes.p (StageLayout.pilot p k j)) := by
  rw [(hAxes.2.2 _).2]
  apply Eventually.of_forall
  intro z
  have hZero : transform (0 : Space3 → ℝ) z = 0 := by simp [transform]
  simp [amplitude, fourierSlice, pilot_shape_scalar_zero (hd := hd) p k j, sc, hZero]

private def pilotAddresses (n : ℕ) : Set (StageIndex n) :=
  {i | ∃ p k j, StageLayout.pilot p k j = i}

/-- Every varying measured pilot row contributes a clipped momentum that
commutes with scalar sign. This also allows non-pilot means that are constant. -/
theorem pilot_drive_commute (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {M : ℝ} (hM : 0 < M) (y : Means (StageIndex n))
    (hy : ∀ i ∉ pilotAddresses n, ∃ q : ℝ, y i = fun _ => q) (u : ℝ) :
    Commute (unitaryOp sectors.sign) (∑ i, deriv (y i) u •
      (w.freeΦ (modes.p i)).bounded (fun z => (labMomentumClip M z : ℂ))) := by
  apply Commute.sum_right
  intro i _
  by_cases hi : i ∈ pilotAddresses n
  · obtain ⟨p, k, j, rfl⟩ := hi
    exact (tensor_clip_commutes a sectors b hx (modes.skew.1 _).2
      (pilot_p_tensor hAxes p k j) hM).smul_right _
  · obtain ⟨q, hq⟩ := hy i hi
    rw [hq, deriv_const, zero_smul]
    exact Commute.zero_right _

open private QG.Scalar.Laboratory.pilotMeans from QG.Scalar.Measurements.Survey.Apparatus.PilotLighting

theorem main_pilot_drive_commute (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (install : Program → State x.H) (openAt : Program → ℝ → Opening modes)
    (triggers : Program → Instrument x.H x.H (ℕ × (ℕ → ℝ)) (ℕ × (ℕ → ℝ)))
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {M : ℝ} (hM : 0 < M) (s : Program) (u : ℝ) :
    let y := (StageLighting.measuredMainLayout hd install openAt triggers a sectors b hx s).grid.y
    Commute (unitaryOp sectors.sign) (∑ i, deriv (y i) u •
      (w.freeΦ (modes.p i)).bounded (fun z => (labMomentumClip M z : ℂ))) := by
  let L := StageLighting.measuredMainLayout hd install openAt triggers a sectors b hx s
  change Commute (unitaryOp sectors.sign) (∑ i, deriv (L.grid.y i) u • _)
  refine pilot_drive_commute hAxes a sectors b hx hM L.grid.y (fun i hi => ⟨0, ?_⟩) u
  change QG.Scalar.Laboratory.pilotMeans L S i = fun _ => 0
  funext z
  unfold QG.Scalar.Laboratory.pilotMeans
  apply Finset.sum_eq_zero
  rintro ⟨v, j⟩ _
  have hOutside : L.address (v, j) ≠ i := fun h =>
    hi ⟨StageLayout.mainCenter s v, tripleMainPilotPreset v, j, h⟩
  rw [ite_eq_right hOutside]

theorem trial_pilot_drive_commute (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {M : ℝ} (hM : 0 < M) (hn : 4 ≤ n) (z : Check) (u : ℝ) :
    Commute (unitaryOp sectors.sign) (∑ i, deriv (StageLighting.trialMeans hn z S i) u •
      (w.freeΦ (modes.p i)).bounded (fun v => (labMomentumClip M v : ℂ))) := by
  refine pilot_drive_commute hAxes a sectors b hx hM _ (fun i hi => ⟨0, ?_⟩) u
  funext v
  unfold StageLighting.trialMeans
  apply Finset.sum_eq_zero
  rintro ⟨r, j⟩ _
  rw [ite_eq_right]
  intro h
  exact hi (match r with
    | none => ⟨StageLayout.trialTerminalCenter hn z, 1, j, h.1⟩
    | some direct => ⟨StageLayout.trialEntranceCenter hn z direct, 0, j, h.1⟩)

end Pilot

section SignedCircle

open private QG.Scalar.Laboratory.circleControl_selfAdjoint QG.Scalar.Laboratory.circleDrive_bandwidth
  QG.Scalar.Laboratory.labMomenta_selfAdjoint from QG.Scalar.Laboratory.Dials.LabCircle
open private QG.Scalar.Laboratory.circleControl_finite from QG.Scalar.Laboratory.Dials.LabCirclePeriodic

variable {w : Field x} {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {m : ℕ}

/-- Every occurrence of a step uses the same involutive logarithm.
The midpoint rates depend only on the commanded slot. -/
def drive (D : Ordinary A) (S : ℝ) : Drive x.H ι where
  generator g := if h : labStepSeparated g then
    (Real.pi / 2) • (1 - unitaryOp (labStep_involution D g h).choose) else 0
  profile := slotProfile S

theorem drive_generator (D : Ordinary A) (S : ℝ) (g : Step ι) (h : labStepSeparated g) :
    ∃ U : Unitary x.H x.H, Function.Involutive U ∧ does D U g ∧
      (drive D S).generator g = (Real.pi / 2) • (1 - unitaryOp U) := by
  obtain ⟨hi, hu⟩ := (labStep_involution D g h).choose_spec
  exact ⟨_, hi, hu, dite_eq_left h⟩

/-- The signed gate implementations and signed weighted pilot term give
one circle preserving scalar sign and the zero-clock space of every later
admissible bank. The gate rates are the exact canonical slot profiles. -/
theorem exists_signed_circle (F : QG.Canonical.Spares.Frame D m)
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {S ε M : ℝ} (hS : 0 < S) (hε : 0 < ε) (hM : 0 < M)
    (y : Means ι) (hy : ∀ i (k : ℕ), ContDiff ℝ k (y i))
    (g : List (Step ι)) (hg : ∀ i : Fin g.length, labStepSeparated (g.get i))
    (slots : List (ℝ × ℝ)) (hm : slots.length = g.length)
    (hSlots : ∀ i : Fin slots.length, InteriorSlot S (slots.get i))
    (hGate : ∀ (i : Fin g.length) (U : Unitary x.H x.H), does D U (g.get i) →
      Commute (unitaryOp sectors.sign) (unitaryOp U))
    (hPilot : ∀ u : ℝ, Commute (unitaryOp sectors.sign) (∑ i, deriv (y i) u •
      (w.freeΦ (A.p i)).bounded (fun z => (labMomentumClip M z : ℂ)))) :
    ∃ C : Circle D S ε y g slots, C.cutoff = labMomentumClip M ∧
      uses C (drive D S) ∧
      (∀ u, Commute (unitaryOp sectors.sign) (C.B u)) ∧
      ∀ (r : ℕ) (B : DialBank x r) (_ : QG.Canonical.Spares.disjointClock F B)
        (T : Columns x.H (Clock r → ℕ))
        (_ : ∀ j, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
          (w.freeΦ (modeQ (clockAmp B j))) (w.freeΦ (modeP (clockAmp B j))) j) u,
        Commute (projector (T.V 0)) (C.B u) := by
  choose U hInv hAct hGen using fun i : Fin g.length => drive_generator D S (g.get i) (hg i)
  let K (i : Fin g.length) : Op x.H := (Real.pi / 2) • (1 - unitaryOp (U i))
  have hK (i : Fin g.length) : logGate D (g.get i) (K i) :=
    labLog_of_involution D _ _ (hInv i) (hAct i)
  let rate (i : Fin g.length) := slotProfile S (slots.get (Fin.cast hm.symm i))
  have hRate (i : Fin g.length) : QG.ScalarModel.Lab.slotRate S (slots.get (Fin.cast hm.symm i)) (rate i) :=
    slotProfile_rate hS (hSlots _)
  let P (i : ι) := (w.freeΦ (A.p i)).bounded (fun u => (labMomentumClip M u : ℂ))
  let H (u : ℝ) := (∑ i, rate i u • K i) + ∑ i, deriv (y i) u • P i
  have hH (k : ℕ) : ContDiff ℝ k H := by
    apply ContDiff.add <;> apply ContDiff.sum
    · intro i _
      exact ((hRate i).1 k).smul contDiff_const
    · intro i _
      have hd : ContDiff ℝ k (deriv (y i)) := (hy i (k + 1)).deriv'
      exact hd.smul contDiff_const
  have hSelf (u : ℝ) : IsSelfAdjoint (H u) := by
    have hP (i : ι) : star (P i) = P i :=
      (QG.Scalar.Laboratory.labMomenta_selfAdjoint (w.freeΦ (A.p i)) hM).star_eq
    unfold IsSelfAdjoint
    simp only [H, star_add, star_sum, star_smul, star_trivial, fun i => (hK i).1.star_eq, hP]
  let V := circleControl H
  have hDiff (k : ℕ) : ContDiff ℝ k V := circleControl_smooth (hH k)
  have hp : Function.Periodic V 16 := circleControl_periodic _
  obtain ⟨Δ, hΔ, hOne, hNarrow⟩ := QG.Scalar.Laboratory.circleDrive_bandwidth hp (hDiff 2) hε
  obtain ⟨ψ, hψ⟩ := exists_labClockPulse hΔ
  let C : Circle D S ε y g slots :=
    { matched := hm
      K := K
      gates := hK
      rate := rate
      smooth := hRate
      cutoff := labMomentumClip M
      clipped := labMomentumClip_valid hM
      B := V
      periodic := hp
      regular := ⟨hDiff, QG.Scalar.Laboratory.circleControl_selfAdjoint H hSelf⟩
      step := fun u hu => circleControl_eq H hu
      Δ := Δ
      narrow := ⟨hΔ, hOne, hNarrow⟩
      ψ := ψ
      pulse := hψ }
  have liftCommute (Q : Op x.H) (hh : ∀ z, Commute Q (H z)) (u : ℝ) :
      Commute Q (C.B u) := by
    change Commute Q (circleControl H u)
    rw [QG.Scalar.Laboratory.circleControl_finite H (u := u) (v := u) ⟨by linarith, by linarith⟩]
    exact Commute.sum_right _ _ _ (fun j _ => (hh _).smul_right _)
  refine ⟨C, rfl, ?_, ?_, ?_⟩
  · exact fun i => ⟨(hGen i).symm, rfl, fun u _ => slotProfile_midpoint (hSlots _) u⟩
  · apply liftCommute
    intro u
    apply Commute.add_right _ (hPilot u)
    exact Commute.sum_right _ _ _ fun i _ =>
      (((Commute.one_right _).sub_right (hGate i (U i) (hAct i))).smul_right _).smul_right _
  · intro r B hB T hL
    let Q := projector (T.V 0)
    have hOrth := dialWorking_pair_eq_zero F B hB
    have hLines := dialWorking_lines_commute a sectors b hx B T hL hOrth
    have hq (i : ι) := Fields.field_ordinary x a sectors b hx w (A.skew.1 i).1
    have hp' (i : ι) := Fields.field_ordinary x a sectors b hx w (A.skew.1 i).2
    obtain ⟨R, hR⟩ := labOrdinary_spectator_of_lines D Q hq hp' hLines
    have hClips := dialWorking_clips_commute a sectors b hx B T hL (fun j i => (hOrth j i).2) hM
    apply liftCommute
    intro u
    apply Commute.add_right
    · exact Commute.sum_right _ _ _ fun i _ =>
        (((Commute.one_right _).sub_right (labOrdinary_does_commute D Q R hR (hAct i))).smul_right _).smul_right _
    · exact Commute.sum_right _ _ _ fun i _ => (hClips i).smul_right _

end SignedCircle

end QG.Scalar.Measurements.Laboratory.StageParity
