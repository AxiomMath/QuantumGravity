import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedCoherentParseval
import QG.Scalar.Laboratory.Dials.DialOrderedSector

/-! The literal cap and coherent row resolution in the physical screened Hilbert space. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Integration
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open private dialScreen_valid dialScreen_rep dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private cappedJointWeight_measurable from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyClosure
open private sqrtJointCap from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderWeight
open private pair_weight_left from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedCoherentParseval
open private graph_operator_of_shift from QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval
open private OneDateLadder.graph_smul from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderCoherent

/-- The physical complex screen admits a Hilbert basis. -/
theorem oneDateCappedScreen_existsBasis :
    ∃ ι : Type, Nonempty (HilbertBasis ι ℂ dialScreen) := by
  let _ : CompleteSpace dialScreen :=
    (show IsClosed (dialScreen : Set RealFrameAmbient) from Fields.screen_closed).completeSpace_coe
  obtain ⟨ι, B, _⟩ := exists_hilbertBasis ℂ dialScreen
  exact ⟨ι, ⟨B⟩⟩

/-- The original cap-weighted probe of a member of the physical complex screen. -/
def oneDateCappedScreenProbe (h D : ℝ) (u : dialScreen) : Amp :=
  oneDateCappedLadderWeight h D (frameRep u)

theorem oneDateCappedScreenProbe_valid (h D : ℝ) (u : dialScreen) :
    Amplitude (oneDateCappedScreenProbe h D u) :=
  oneDateCappedLadderWeight_valid (dialScreen_valid u) h D

private def cappedScreenRoot (h D : ℝ) : dialScreen →L[ℂ] dialScreen :=
  ((oneDateCappedLadderRoot h D).comp dialScreen.subtypeL).codRestrict dialScreen fun u => by
    have hu := (dialScreenPoint (oneDateCappedScreenProbe h D u)
      (oneDateCappedScreenProbe_valid h D u)).property
    change ampLp (oneDateCappedLadderWeight h D (frameRep u)) ∈ dialScreen at hu
    rwa [oneDateCappedLadderWeight_ambient (dialScreen_valid u), dialScreen_rep u] at hu

private theorem cappedScreenRoot_point (h D : ℝ) {f : Amp} (hf : Amplitude f) :
    cappedScreenRoot h D (dialScreenPoint f hf) =
      dialScreenPoint (oneDateCappedLadderWeight h D f) (oneDateCappedLadderWeight_valid hf h D) := by
  apply Subtype.ext
  exact (oneDateCappedLadderWeight_ambient hf h D).symm

private theorem root_pair (h D : ℝ) (u : dialScreen) {g : Amp} (hg : Amplitude g) :
    ⟪u, cappedScreenRoot h D (dialScreenPoint g hg)⟫_ℂ =
      pairAmp (oneDateCappedScreenProbe h D u) g := by
  rw [cappedScreenRoot_point h D hg]
  change ⟪(u : RealFrameAmbient), ampLp (oneDateCappedLadderWeight h D g)⟫_ℂ = _
  rw [← dialScreen_rep u, ampLp_inner (dialScreen_valid u) (oneDateCappedLadderWeight_valid hg h D)]
  exact (pair_weight_left (sqrtJointCap h D) (frameRep u) g).symm

/-- The coherent Parseval form uses the complex Hilbert basis of the
screened one-particle carrier. Every row is an admissible physical probe. -/
theorem oneDateCappedScreen_coherentParseval {H : Hilbert} (S : Sectors H) {ι : Type*}
    (B : HilbertBasis ι ℂ dialScreen) {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {y : H.E} (hy : Graph ((oneDateCappedJointSpectrum S h D).power 1) (S.expVec g) y) :
    let u (i : ι) := oneDateCappedScreenProbe h D (B i)
    HasSum (fun i => ⟪pairAmp (u i) f • S.expVec f, pairAmp (u i) g • S.expVec g⟫_ℂ)
      ⟪S.expVec f, y - S.expVec g⟫_ℂ := by
  intro u
  let w (k : Space3) := min D (1 + h * ‖k‖)
  let g' := oneDateCappedLadderWeight h D g
  have hg' := oneDateCappedLadderWeight_valid hg h D
  have hSquare : weightAmp (sqrtJointCap h D) g' = weightAmp w g := by
    funext k i
    change (sqrtJointCap h D k : ℂ) * ((sqrtJointCap h D k : ℂ) * g k i) =
      (w k : ℂ) * g k i
    rw [← mul_assoc, ← Complex.ofReal_mul, sqrtJointCap, Real.mul_self_sqrt]
    exact le_min (zero_le_one.trans hD) (by positivity)
  have hy' := graph_operator_of_shift hy
  have hPair := weightedCount_coherent_pair S (cappedJointWeight_measurable h D) hf hg
    (hSquare ▸ oneDateCappedLadderWeight_valid hg' h D) hy'
  rw [hPair, ← hSquare, ← pair_weight_left]
  let F := cappedScreenRoot h D (dialScreenPoint f hf)
  let G := cappedScreenRoot h D (dialScreenPoint g hg)
  have hFG : ⟪F, G⟫_ℂ = pairAmp (oneDateCappedLadderWeight h D f) g' := by
    rw [show F = _ from cappedScreenRoot_point h D hf, show G = _ from cappedScreenRoot_point h D hg]
    exact ampLp_inner (oneDateCappedLadderWeight_valid hf h D) hg'
  change HasSum _ (pairAmp (oneDateCappedLadderWeight h D f) g' * Complex.exp (pairAmp f g))
  rw [← hFG]
  refine ((B.hasSum_inner_mul_inner F G).mul_right (Complex.exp (pairAmp f g))).congr_fun fun i => ?_
  rw [inner_smul_left, inner_smul_right, S.coherent_pair hf hg, ← inner_conj_symm (𝕜 := ℂ) F,
    root_pair h D (B i) hf, root_pair h D (B i) hg]
  ring

/-- The creation norm equals the annihilation norm plus the physical
one-particle contraction whenever the two intermediate graphs exist. -/
theorem oneDateLadder_creation_norm_sq {H : Hilbert} {S : Sectors H} {f : Amp}
    (hf : Amplitude f) (L : OneDateLadder S f) {v a b aa ba ab bb : H.E}
    (hv : L.graph v a b) (ha : L.graph a aa ba) (hb : L.graph b ab bb) :
    ‖b‖^2 = ‖a‖^2 + normAmp f ^ 2 * ‖v‖^2 := by
  have hC := oneDateLadder_creator_pair L hv hb
  have hA := oneDateLadder_creator_pair L ha hv
  rw [oneDateLadder_sameLabel_CCR hf L hv ha hb, inner_add_right, inner_smul_right,
    ← inner_conj_symm (𝕜 := ℂ) v ba, hA, pair_norm_sq hf,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hC
  simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, map_pow,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj] using hC

private theorem coherentCreator_exists {H : Hilbert} (S : Sectors H) {g : Amp}
    (hg : Amplitude g) (q : dialScreen) :
    ∃ b : H.E, (∀ {p : Amp} (hp : Amplitude p),
      ⟪S.expVec p, b⟫_ℂ = ⟪dialScreenPoint p hp, q⟫_ℂ * Complex.exp (pairAmp p g)) ∧
      ‖b‖ ≤ (1 + normAmp g) * ‖S.expVec g‖ * ‖q‖ := by
  let f := frameRep (q : RealFrameAmbient)
  have hf : Amplitude f := dialScreen_valid q
  obtain ⟨L⟩ := oneDateLadder_exists S hf
  obtain ⟨b, hb, hB⟩ := oneDateLadder_coherent hf hg L
  obtain ⟨bb, hbb, _⟩ := oneDateLadder_on_coherentCreator hf hf hg L hB
  have ha := OneDateLadder.graph_smul L (pairAmp f g) hb
  refine ⟨b, ?_, ?_⟩
  · intro p hp
    rw [hB hp]
    change _ = ⟪ampLp p, (q : RealFrameAmbient)⟫_ℂ * _
    rw [← dialScreen_rep q, ampLp_inner hp hf]
  · have hNorm := oneDateLadder_creation_norm_sq hf L hb ha hbb
    have hQ : normAmp f = ‖q‖ := by rw [← ampLp_norm hf, dialScreen_rep q]; rfl
    have hA : ‖pairAmp f g • S.expVec g‖ ≤ ‖q‖ * normAmp g * ‖S.expVec g‖ := by
      rw [norm_smul, ← hQ]
      exact mul_le_mul_of_nonneg_right (pair_bound hf hg) (norm_nonneg _)
    rw [hQ] at hNorm
    have hNonneg : 0 ≤ normAmp g := (ampLp_norm hg) ▸ norm_nonneg (ampLp g)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hA' := pow_le_pow_left₀ (norm_nonneg _) hA 2
    have hDiag : 0 ≤ normAmp g * (‖S.expVec g‖ ^ 2 * ‖q‖ ^ 2) := by positivity
    calc
      _ ≤ (‖q‖ * normAmp g * ‖S.expVec g‖)^2 + ‖q‖^2 * ‖S.expVec g‖^2 := by
        rw [hNorm]; exact add_le_add_left hA' _
      _ ≤ _ := by linarith only [show
        ((1 + normAmp g) * ‖S.expVec g‖ * ‖q‖)^2 -
          ((‖q‖ * normAmp g * ‖S.expVec g‖)^2 + ‖q‖^2 * ‖S.expVec g‖^2) =
            2 * (normAmp g * (‖S.expVec g‖ ^ 2 * ‖q‖ ^ 2)) by ring, hDiag]

set_option maxHeartbeats 1000000 in
private def coherentCreator {H : Hilbert} (S : Sectors H) {g : Amp} (hg : Amplitude g) :
    dialScreen →L[ℂ] H.E := by
  let b (q : dialScreen) := (coherentCreator_exists S hg q).choose
  have hB (q : dialScreen) {p : Amp} (hp : Amplitude p) :
      ⟪S.expVec p, b q⟫_ℂ = ⟪dialScreenPoint p hp, q⟫_ℂ * Complex.exp (pairAmp p g) :=
    (coherentCreator_exists S hg q).choose_spec.1 hp
  have hb (q : dialScreen) := (coherentCreator_exists S hg q).choose_spec.2
  let L : dialScreen →ₗ[ℂ] H.E :=
    { toFun := b
      map_add' := fun q r => by
        apply eqByTotal S.total
        rintro ⟨p, hp⟩
        change ⟪S.expVec p, b (q+r)⟫_ℂ = ⟪S.expVec p, b q + b r⟫_ℂ
        rw [inner_add_right, hB _ hp, hB _ hp, hB _ hp, inner_add_right, add_mul]
      map_smul' := fun c q => by
        apply eqByTotal S.total
        rintro ⟨p, hp⟩
        change ⟪S.expVec p, b (c • q)⟫_ℂ = ⟪S.expVec p, c • b q⟫_ℂ
        rw [inner_smul_right, hB _ hp, hB _ hp]
        rw [inner_smul_right (dialScreenPoint p hp) q c, mul_assoc] }
  exact L.mkContinuous _ hb

private theorem coherentCreator_symbol {H : Hilbert} (S : Sectors H) {g : Amp} (hg : Amplitude g)
    (q : dialScreen) {p : Amp} (hp : Amplitude p) :
    ⟪S.expVec p, coherentCreator S hg q⟫_ℂ =
      ⟪dialScreenPoint p hp, q⟫_ℂ * Complex.exp (pairAmp p g) :=
  (coherentCreator_exists S hg q).choose_spec.1 hp

set_option maxHeartbeats 700000 in
/-- On one coherent test column the original creation-after-annihilation
rows sum in the physical Hilbert norm. -/
theorem oneDateCappedScreen_coherentRowSum {H : Hilbert} (S : Sectors H) {ι : Type*}
    (B : HilbertBasis ι ℂ dialScreen) {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D)
    {g : Amp} (hg : Amplitude g)
    {y : H.E} (hy : Graph ((oneDateCappedJointSpectrum S h D).power 1) (S.expVec g) y) :
    let u (i : ι) := oneDateCappedScreenProbe h D (B i)
    ∀ (L : ∀ i, OneDateLadder S (u i)),
      ∃ a b d r : ι → H.E,
        (∀ i, (L i).graph (S.expVec g) (a i) (b i) ∧ (L i).graph (a i) (d i) (r i)) ∧
        HasSum r (y - S.expVec g) := by
  intro u L
  let R := cappedScreenRoot h D
  let G := R (dialScreenPoint g hg)
  let C := coherentCreator S hg
  have hProbe (i : ι) :
      R (B i) = dialScreenPoint (u i) (oneDateCappedScreenProbe_valid h D (B i)) := by
    apply Subtype.ext
    change (oneDateCappedLadderRoot h D (B i : RealFrameAmbient)) =
      ampLp (oneDateCappedLadderWeight h D (frameRep (B i)))
    rw [oneDateCappedLadderWeight_ambient (dialScreen_valid (B i)), dialScreen_rep (B i)]
  have hC (i : ι) : (L i).graph (S.expVec g)
      (pairAmp (u i) g • S.expVec g) (C (R (B i))) := by
    obtain ⟨b, hb, hB⟩ := oneDateLadder_coherent (oneDateCappedScreenProbe_valid h D (B i)) hg (L i)
    have hEq : C (R (B i)) = b := by
      apply eqByTotal S.total
      rintro ⟨p, hp⟩
      change ⟪S.expVec p, C (R (B i))⟫_ℂ = ⟪S.expVec p, b⟫_ℂ
      rw [hB hp, coherentCreator_symbol S hg _ hp, hProbe i]
      change ⟪ampLp p, ampLp (u i)⟫_ℂ * _ = _
      rw [ampLp_inner hp (oneDateCappedScreenProbe_valid h D (B i))]
    exact hEq.symm ▸ hb
  let a (i : ι) := pairAmp (u i) g • S.expVec g
  let b (i : ι) := C (R (B i))
  let r (i : ι) := pairAmp (u i) g • b i
  refine ⟨a, b, fun i => pairAmp (u i) g • a i, r,
    fun i => ⟨hC i, OneDateLadder.graph_smul (L i) (pairAmp (u i) g) (hC i)⟩, ?_⟩
  have hSum : HasSum r (C (R G)) := by
    apply ((C.comp R).hasSum (B.hasSum_repr G)).congr_fun
    intro i
    change pairAmp (u i) g • C (R (B i)) = C (R (B.repr G i • B i))
    rw [B.repr_apply_apply, map_smul, map_smul, root_pair h D (B i) hg]
  have hEq : C (R G) = y - S.expVec g := by
    apply eqByTotal S.total
    rintro ⟨p, hp⟩
    let A := innerSL ℂ (S.expVec p)
    change A (C (R G)) = ⟪S.expVec p, y - S.expVec g⟫_ℂ
    apply (A.hasSum hSum).unique
    refine (oneDateCappedScreen_coherentParseval S B hh hD hp hg hy).congr_fun fun i => ?_
    change A (pairAmp (u i) g • b i) = _
    rw [map_smul, smul_eq_mul]
    change pairAmp (u i) g * ⟪S.expVec p, C (R (B i))⟫_ℂ = _
    rw [coherentCreator_symbol S hg _ hp, hProbe i, inner_smul_left, inner_smul_right,
      S.coherent_pair hp hg, pair_conj]
    change pairAmp (u i) g * (⟪ampLp p, ampLp (u i)⟫_ℂ * _) = _
    rw [ampLp_inner hp (oneDateCappedScreenProbe_valid h D (B i))]
    ring
  exact hEq ▸ hSum

end QG.Scalar.Laboratory
