import QG.Witness.MovingWords
import QG.Witness.RationalPairs

/-! One static bounded multiplier at +i. Its imaginary diagonal
gives the output norms. The spectrum here is the true oscillator
energy after subtraction, on the entire Hilbert space. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition Cutoffs

variable {H : Hilbert} {hbar : ℝ}

abbrev inverseEnergy (A : Spectrum H) := A.bounded (inverseShift id)

theorem inverseDiagonal (A : Spectrum H) (x : H.E) :
    (⟪x,inverseEnergy A x⟫_ℂ).im = ‖inverseEnergy A x‖ ^ 2 := by
  let y := inverseEnergy A x
  have hg : Graph A.operator y (x + Complex.I • y) := (Spectral.inverseAtI A).graph x
  have he := Spectral.symmetricPair (realSymmetric A measurable_id) hg hg
  have hi := congrArg Complex.im he
  rw [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    ← inner_conj_symm (𝕜 := ℂ) y x,inner_self_eq_norm_sq_to_K] at hi
  simp only [Complex.add_im,Complex.conj_im,Complex.mul_im,Complex.conj_re,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,neg_mul] at hi
  norm_num [← Complex.ofReal_pow] at hi
  change (⟪x,y⟫_ℂ).im = ‖y‖ ^ 2
  linarith

def inversePair (D : Dynamics H hbar) (u v : Label) : ℂ :=
  ⟪D.displaced u,inverseEnergy D.energy (D.displaced v)⟫_ℂ

theorem inverseContraction (A : Spectrum H) (x : H.E) : ‖inverseEnergy A x‖ ≤ ‖x‖ :=
  ((inverseEnergy A).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Spectral.inverseAtI_norm A))

theorem inversePairBound (D : Dynamics H hbar) (u v : Label) :
    ‖inversePair D u v‖ ≤ 1 := by
  unfold inversePair
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (inverseContraction _ _) (norm_nonneg _)).trans ?_)
  simp only [Dynamics.displaced,LinearIsometryEquiv.norm_map,vacuumNorm,mul_one,le_refl]

variable {A : Arrays hbar} {C : Continuum hbar} {f : ℕ → Label}
    {J : ∀ i, Unitary (A.H i) C.H} {X : ∀ i, Values (A.H i)}

def PlacedInverse (A : Arrays hbar) (C : Continuum hbar) (J : ∀ i, Unitary (A.H i) C.H) : Prop :=
  ∀ x, Tendsto (fun i => inverseEnergy (placedPVM (J i) (A.osc i).dyn.energy).spectral x)
    A.grid.tail (𝓝 (inverseEnergy C.D.energy x))

theorem placedInverseOfTotal {ι : Type} {v : ι → C.H.E} (ht : Total v)
    {u : ∀ i, ι → (A.H i).E}
    (hu : ∀ j, Tendsto (fun i => J i (u i j)) A.grid.tail (𝓝 (v j)))
    (hw : ∀ j, Tendsto (fun i => J i (inverseEnergy (A.osc i).dyn.energy (u i j)))
      A.grid.tail (𝓝 (inverseEnergy C.D.energy (v j)))) : PlacedInverse A C J := by
  let B i := (placedPVM (J i) (A.osc i).dyn.energy).spectral
  refine contractionsOnTotal ht (fun i => inverseEnergy (B i)) _
    (fun _ => inverseContraction _) (inverseContraction _) (fun j => ?_)
  have he : Tendsto (fun i => inverseEnergy (B i) (J i (u i j)))
      A.grid.tail (𝓝 (inverseEnergy C.D.energy (v j))) :=
    (hw j).congr fun i => (transferBounded (placedLaw _ _) (inverseBB continuous_id) _).symm
  refine he.congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp (hu j)))
  intro i
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact inverseContraction _ _

theorem PlacedInverse.waits (h : PlacedInverse A C J) (hf : DenseRange f)
    (hv : ProbeLimits A C J f) (hb : WordBounds A.grid.tail X)
    (hx : ∀ i, Runs (A.osc i).dyn (X i)) : WaitLimits A C J := by
  intro z t
  have hc : Continuous (ScalarModel.forward hbar t) := by unfold ScalarModel.forward; fun_prop
  let B i := (placedPVM (J i) (A.osc i).dyn.energy).spectral
  have hs := Spectral.boundedContinuousLimits (A := B) (B := C.D.energy) h hc (forwardBB _ _)
  have hm := movingInput (c := 1) (fun i => boundedNorm (B i) (forwardBB hbar t) zero_le_one
    (fun e => by rw [forwardWave,waveNorm])) hs (hv.all hf hb hx z)
  rw [C.D.wait]
  exact hm.congr fun i => by
    rw [(A.osc i).dyn.wait]
    exact transferBounded (placedLaw _ _) (forwardBB _ _) _

theorem placedInverseOfWaits (h : WaitLimits A C J) : PlacedInverse A C J := by
  let _ := gridCountable A.grid
  intro v
  simp only [inverseEnergy,placedBounded _ _ (inverseBB continuous_id)]
  exact calculusLimits h.energy (inverseContinuous continuous_id) (inverseBB continuous_id) v

def InversePairs (A : Arrays hbar) (C : Continuum hbar) (f : ℕ → Label) : Prop :=
  ∀ j k, Tendsto (fun i => inversePair (A.osc i).dyn (f j) (f k))
    A.grid.tail (𝓝 (inversePair C.D (f j) (f k)))

theorem InversePairs.strong (h : InversePairs A C f) (hf : DenseRange f)
    (hv : ProbeLimits A C J f) : PlacedInverse A C J := by
  refine placedInverseOfTotal (totalOfDense C hf) hv fun k => ?_
  apply tendstoOnMovingTotal (totalOfDense C hf) hv
  · have hs := ((Complex.continuous_im.tendsto _).comp (h k k)).sqrt
    simpa only [inversePair,Function.comp_def,inverseDiagonal,Real.sqrt_sq (norm_nonneg _),
      LinearIsometryEquiv.norm_map] using hs
  intro j
  simp only [LinearIsometryEquiv.inner_map_map]
  exact h j k

theorem inversePairsOfWaits (h : WaitLimits A C J) (f : ℕ → Label) : InversePairs A C f := by
  let _ := gridCountable A.grid
  intro j k
  have ht := movingInput (c := 1)
    (fun i => (carryBound (J i) _).trans (Spectral.inverseAtI_norm (A.osc i).dyn.energy))
    (calculusLimits h.energy (inverseContinuous continuous_id) (inverseBB continuous_id))
    (h.translates (f k))
  simpa only [inversePair,inverseEnergy,carryAt,LinearIsometryEquiv.inner_map_map] using
    (h.translates (f j)).inner (𝕜 := ℂ) ht

end QG.Witness
