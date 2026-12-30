import QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
import QG.Boson.Free
import QG.Boson.Ray

/-! The ordinary occupation grading becomes the physical Fock sector grading
on the finite vacuum cylinders. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Recognition Boson Approximation Spectral
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private characterMomentum characterMomentum_weight from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete
open private coordinateVacuum_spec from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private CylinderTests coordinateTest fockTest coordinateTest_char coordinateChar_total
  cylinderVacuumEmbedding cylinderVacuumEmbedding_test cylinderVacuumEmbedding_phase
  from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding

variable {n : ℕ} {H : Hilbert}

private abbrev rho : ℝ := 1 / 2
private def dampSymbol (e : ℝ) : ℂ := (rho ^ (max e 0) : ℝ)

private theorem dampBB : IsBoundedBorel dampSymbol := by
  refine ⟨by unfold dampSymbol; fun_prop, 1, fun e => ?_⟩
  rw [dampSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one (by norm_num) (by norm_num) (le_max_right _ _)

private theorem damp_nat (k : ℕ) : dampSymbol k = (rho : ℂ) ^ k := by
  rw [dampSymbol, max_eq_left (Nat.cast_nonneg _), Real.rpow_natCast, Complex.ofReal_pow]

private def radial (a : Fin n → ℝ) : ℂ := Complex.exp (-(↑(∑ i, a i ^ 2) : ℂ) / 2)

private theorem fockFactor (b : WhiteBasis) (a : Fin n → ℝ) :
    gaussFactor (assemble b a) = radial a := by
  rw [gaussFactor, ← real_inner_self_eq_norm_sq, assemble_square, radial]

private theorem assemble_scale (b : WhiteBasis) (r : ℝ) (a : Fin n → ℝ) :
    assemble b (r • a) = r • assemble b a := by
  simp [Boson.assemble, Finset.smul_sum, smul_smul]

private theorem fockDamp_exp (S : Sectors H) (hbar : ℝ) (u : realFrameSpace) :
    (S.fock hbar).number.bounded dampSymbol (S.expVec (configuration u)) =
      S.expVec (configuration (rho • u)) := by
  have he := S.expVec_congr (config_valid (rho • u))
    (amplitude_smul (rho : ℂ) (config_valid u)) (config_smul rho u)
  rw [he]
  apply S.ext
  intro k
  have hp := ShellObservable.number.spectral_bounded S dampBB k (S.expVec (configuration u))
  filter_upwards [hp, S.exponential (config_valid u) k,
    S.exponential (amplitude_smul (rho : ℂ) (config_valid u)) k] with x hp hx hy
  change S.wave k ((S.fock hbar).number.bounded dampSymbol (S.expVec (configuration u))) x =
    dampSymbol k • S.wave k (S.expVec (configuration u)) x at hp
  rw [hp, hx, hy, damp_nat, exponential_scale]
  rfl

private theorem fockDamp_char (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (a : Fin n → ℝ) :
    (S.fock hbar).number.bounded dampSymbol (fockTest S b ⟨gaussChar a, gaussBB a⟩) =
      (radial a * (radial (rho • a))⁻¹) • fockTest S b ⟨gaussChar (rho • a), gaussBB _⟩ := by
  have hM (c : Fin n → ℝ) :
      S.M (assemble b c) S.vac = radial c • S.expVec (configuration (assemble b c)) := by
    rw [S.expVec_M, fockFactor]
    exact (smul_inv_smul₀ (show radial c ≠ 0 from Complex.exp_ne_zero _) _).symm
  simp only [fockTest, S.joint_M]
  rw [hM a, map_smul, fockDamp_exp, ← assemble_scale b rho a, ← smul_smul,
    ← fockFactor b (rho • a), ← S.expVec_M]

private noncomputable def momentumLabel (F : Resolution n 0) (p : Coord n) : Label :=
  (writeSlice F 0, writeSlice F p)

private theorem momentumLabel_proj (F : Resolution n 0) (p : Coord n) :
    F.project (momentumLabel F p).1 = 0 ∧ F.project (momentumLabel F p).2 = p :=
  ⟨project_written _ _, project_written _ _⟩

private theorem momentumLabel_char (F : Resolution n 0) (a : Fin n → ℝ) :
    ket one_pos F (coordinateId n) (momentumLabel F (characterMomentum a)) =
      coordinateTest ⟨gaussChar a, gaussBB a⟩ := by
  rw [coordinateTest_char]
  change weylCoord 1 (F.project (momentumLabel F (characterMomentum a)).1)
    (F.project (momentumLabel F (characterMomentum a)).2)
    (show Osc n from coordinateVacuum n) = _
  rw [(momentumLabel_proj F _).1, (momentumLabel_proj F _).2]

private theorem momentumLabel_slot (F : Resolution n 0) (a : Fin n → ℝ) (i : Fin n) :
    waveSlot F (momentumLabel F (characterMomentum (rho • a))) i =
      (rho : ℂ) * waveSlot F (momentumLabel F (characterMomentum a)) i := by
  simp only [waveSlot, (momentumLabel_proj F _).1, (momentumLabel_proj F _).2]
  change (↑((0 : Coord n) i) : ℂ) + _ = _
  simp [characterMomentum, PiLp.smul_apply]
  ring

private theorem momentumLabel_zero (F : Resolution n 0) (a : Fin n → ℝ) :
    projectionCoeff one_pos F (coordinateId n) (momentumLabel F (characterMomentum a)) 0 =
      radial a := by
  let P := occupationBasis one_pos (coordinateId n)
  let g : (oscillatorSpace n).E := coordinateVacuum n
  let z := momentumLabel F (characterMomentum a)
  have hk : ket one_pos F (coordinateId n) z =
      weylCoord 1 0 (characterMomentum a) (show Osc n from g) := by
    rw [momentumLabel_char, coordinateTest_char]
  have h0 : P 0 = g := rfl
  calc
    _ = ⟪P 0, ket one_pos F (coordinateId n) z⟫_ℂ := P.repr_apply_apply _ _
    _ = ⟪g, (show (oscillatorSpace n).E from weylCoord 1 0 (characterMomentum a)
          (show Osc n from g))⟫_ℂ :=
      congrArg₂ (fun u v : (oscillatorSpace n).E => ⟪u, v⟫_ℂ) h0 hk
    _ = radial a := by
      have h := (coordinateVacuum_spec n).1 (WithLp.toLp 2 (0, characterMomentum a))
      exact h.trans (characterMomentum_weight a)

private theorem coordinateDamp_homogeneous (F : Resolution n 0) (a : Fin n → ℝ)
    (m : Occupation n) :
    (radial a * (radial (rho • a))⁻¹) *
        projectionCoeff one_pos F (coordinateId n) (momentumLabel F (characterMomentum (rho • a))) m =
      (rho : ℂ) ^ level m *
        projectionCoeff one_pos F (coordinateId n) (momentumLabel F (characterMomentum a)) m := by
  induction m using occupation_induction with
  | zero =>
    rw [momentumLabel_zero, momentumLabel_zero, level_zero, pow_zero, one_mul, mul_assoc,
      inv_mul_cancel₀ (show radial (rho • a) ≠ 0 from Complex.exp_ne_zero _), mul_one]
  | succ m i ih =>
    apply mul_left_cancel₀ (normalization_ne one_pos m i)
    have hleft := projection_step one_pos F (coordinateId n)
      (momentumLabel F (characterMomentum (rho • a))) m i
    have hright := projection_step one_pos F (coordinateId n)
      (momentumLabel F (characterMomentum a)) m i
    rw [mul_left_comm (normalization 1 m i), hleft, momentumLabel_slot,
      mul_left_comm (normalization 1 m i), hright, level_add_step, pow_succ]
    linear_combination (rho : ℂ) * waveSlot F (momentumLabel F (characterMomentum a)) i * ih

private abbrev ordinarySpectrum (n : ℕ) : Spectrum (oscillatorSpace n) :=
  number one_pos (coordinateId n)

private theorem coordinateDamp_char (a : Fin n → ℝ) :
    (ordinarySpectrum n).bounded dampSymbol (coordinateTest ⟨gaussChar a, gaussBB a⟩) =
      (radial a * (radial (rho • a))⁻¹) • coordinateTest ⟨gaussChar (rho • a), gaussBB _⟩ := by
  obtain ⟨m, hm⟩ := dense_axes
  let F := splitResolution m hm n 0
  let P := occupationBasis one_pos (coordinateId n)
  let v (a : Fin n → ℝ) : (oscillatorSpace n).E :=
    ket one_pos F (coordinateId n) (momentumLabel F (characterMomentum a))
  have hv (a : Fin n → ℝ) : (show Osc n from v a) = coordinateTest ⟨gaussChar a, gaussBB a⟩ :=
    momentumLabel_char F a
  have hex : (ordinarySpectrum n).bounded dampSymbol (v a) =
      (radial a * (radial (rho • a))⁻¹) • v (rho • a) := by
    apply P.repr.injective
    apply Subtype.ext
    funext k
    have hdiag := (basisDiagonal P (fun j => (level j : ℝ))).boundedCoeff dampBB (v a) k
    change ⟪P k, (ordinarySpectrum n).bounded dampSymbol (v a)⟫_ℂ = _ at hdiag
    simp only [P.repr_apply_apply, inner_smul_right]
    rw [hdiag, damp_nat, ← P.repr_apply_apply, ← P.repr_apply_apply]
    exact (coordinateDamp_homogeneous F a k).symm
  exact (congrArg₂ (fun u w : Osc n => u = w)
    (congrArg (fun u : Osc n => (ordinarySpectrum n).bounded dampSymbol u) (hv a))
    (congrArg (fun u : Osc n => (radial a * (radial (rho • a))⁻¹) • u) (hv (rho • a)))) ▸ hex

private theorem cylinderDamp_intertwine (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (v : Osc n) :
    (S.fock hbar).number.bounded dampSymbol (cylinderVacuumEmbedding S b n v) =
      cylinderVacuumEmbedding S b n ((ordinarySpectrum n).bounded dampSymbol v) := by
  let V := (cylinderVacuumEmbedding S b n).toContinuousLinearMap
  let T := ((S.fock hbar).number.bounded dampSymbol).comp V
  let U := V.comp ((ordinarySpectrum n).bounded dampSymbol)
  have he : T = U := onTotal (coordinateChar_total n) fun a => by
    change (S.fock hbar).number.bounded dampSymbol
      (cylinderVacuumEmbedding S b n (coordinateTest ⟨gaussChar a, gaussBB a⟩)) =
      cylinderVacuumEmbedding S b n
        ((ordinarySpectrum n).bounded dampSymbol (coordinateTest ⟨gaussChar a, gaussBB a⟩))
    rw [cylinderVacuumEmbedding_test, coordinateDamp_char, map_smul,
      cylinderVacuumEmbedding_test, fockDamp_char]
  exact DFunLike.congr_fun he v

private theorem fock_number_diagonal (S : Sectors H) (b : WhiteBasis) (hbar : ℝ) :
    Diagonal (S.fock hbar).number
      (fun m => cylinderVacuumEmbedding S b n (occupationBasis one_pos (coordinateId n) m))
      (fun m => (level m : ℝ)) := by
  classical
  let B := occupationBasis one_pos (coordinateId n)
  let V := cylinderVacuumEmbedding S b n
  intro s hs m
  let v := V (B m)
  change (S.fock hbar).number.P s v = if (level m : ℝ) ∈ s then v else 0
  have hv := cylinderDamp_intertwine S b hbar (B m)
  have hd : (ordinarySpectrum n).bounded dampSymbol (B m) = dampSymbol (level m : ℝ) • B m :=
    (basisDiagonal B (fun j => (level j : ℝ))).boundedAt dampBB m
  have hv' : (S.fock hbar).number.bounded dampSymbol v = dampSymbol (level m : ℝ) • v :=
    hv.trans ((congrArg (fun w : (oscillatorSpace n).E => V w) hd).trans
      (V.map_smul _ _))
  apply S.ext
  intro k
  have hb := ShellObservable.number.spectral_bounded S dampBB k v
  change ∀ᵐ x ∂volume, S.wave k ((S.fock hbar).number.bounded dampSymbol v) x =
    dampSymbol k • S.wave k v x at hb
  rw [hv'] at hb
  have hp := ShellObservable.number.spectral_event S s hs k v
  change ∀ᵐ x ∂volume, S.wave k ((S.fock hbar).number.P s v) x =
    if (k : ℝ) ∈ s then S.wave k v x else 0 at hp
  have hz (k : ℕ) : S.wave k 0 =ᵐ[volume] 0 := by
    simpa using S.wave_smul k (0 : ℂ) v
  by_cases hm : k = level m
  · subst k
    by_cases hmem : (level m : ℝ) ∈ s
    · rw [ite_eq_left hmem]
      filter_upwards [hp] with x hx
      rw [hx, ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      filter_upwards [hp, hz (level m)] with x hx hz
      rw [hx, ite_eq_right hmem, hz]
      rfl
  have hzero : S.wave k v =ᵐ[volume] 0 := by
    filter_upwards [hb, S.wave_smul k (dampSymbol (level m : ℝ)) v] with x hx hy
    rw [hy] at hx
    have hn : dampSymbol (level m : ℝ) ≠ dampSymbol k := by
      intro he
      rw [damp_nat, damp_nat, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at he
      exact hm ((pow_right_injective₀ (show (0 : ℝ) < rho by norm_num)
        (show rho ≠ 1 by norm_num)) (Complex.ofReal_injective he)).symm
    funext i
    have he := congrFun hx i
    change dampSymbol (level m : ℝ) * S.wave k v x i = dampSymbol k * S.wave k v x i at he
    have h := mul_eq_zero.mp (show (dampSymbol (level m : ℝ) - dampSymbol k) * S.wave k v x i = 0 by
      rw [sub_mul, he, sub_self])
    exact h.resolve_left (sub_ne_zero.mpr hn)
  by_cases hmem : (level m : ℝ) ∈ s
  · filter_upwards [hp, hzero] with x hx hz
    simp [hmem, hx, hz]
  · filter_upwards [hp, hzero, hz k] with x hx hz hz'
    simp [hmem, hx, hz, hz']

private theorem cylinderNumber_bounded (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : Osc n) :
    (S.fock hbar).number.bounded f (cylinderVacuumEmbedding S b n v) =
      cylinderVacuumEmbedding S b n ((ordinarySpectrum n).bounded f v) := by
  let B := occupationBasis one_pos (coordinateId n)
  let V := (cylinderVacuumEmbedding S b n).toContinuousLinearMap
  let T := ((S.fock hbar).number.bounded f).comp V
  let U := V.comp ((ordinarySpectrum n).bounded f)
  have he : T = U := onTotal (basisTotal B) fun m => by
    change (S.fock hbar).number.bounded f (cylinderVacuumEmbedding S b n (B m)) =
      cylinderVacuumEmbedding S b n ((ordinarySpectrum n).bounded f (B m))
    have hd : (ordinarySpectrum n).bounded f (B m) = f (level m : ℝ) • B m :=
      (basisDiagonal B (fun k => (level k : ℝ))).boundedAt hf m
    let W := cylinderVacuumEmbedding S b n
    exact ((fock_number_diagonal S b hbar).boundedAt hf m).trans
      ((congrArg (fun w : (oscillatorSpace n).E => W w) hd).trans (W.map_smul _ _)).symm
  exact DFunLike.congr_fun he v

/-- Full spectral graph transport on the isometric copy of the finite cylinder space. -/
private theorem cylinderNumber_graph (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    {f : ℝ → ℂ} (hf : Measurable f) {v w : Osc n}
    (hw : Graph ((ordinarySpectrum n).mult f) v w) :
    Graph ((S.fock hbar).number.mult f)
      (cylinderVacuumEmbedding S b n v) (cylinderVacuumEmbedding S b n w) := by
  apply (graphBandIff (S.fock hbar).number hf).mpr
  intro k
  rw [← boundedInd _ (bandMeas hf k), cylinderNumber_bounded S b hbar (indBB (bandMeas hf k)),
    boundedInd _ (bandMeas hf k), cylinderNumber_bounded S b hbar (cutBB hf k),
    (graphBandIff (ordinarySpectrum n) hf).mp hw k]

/-- The actual Fock cylinder applied to vacuum has the exact finite first number form. -/
theorem fockCubicPhase_number_form (S : Sectors H) (b : WhiteBasis) (hbar : ℝ)
    (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B) (t : ℝ) :
    let v := S.cylinder b (wickCubic_measurable B) t S.vac
    (S.fock hbar).number.form v v ((18 * t ^ 2 * (∑ i, ∑ j, ∑ k, B i j k ^ 2) : ℝ) : ℂ) := by
  let V := cylinderVacuumEmbedding S b n
  obtain ⟨u, u', hu, hu', hpair⟩ := coordinateCubicPhase_number_form B hs t
  rw [← cylinderVacuumEmbedding_phase S b B t]
  exact ⟨V u, V u',
    cylinderNumber_graph S b hbar radMeas hu,
    cylinderNumber_graph S b hbar radMeas hu',
    (V.inner_map_map u u').trans hpair⟩

end QG.Scalar.Laboratory
