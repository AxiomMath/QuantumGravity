import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalSmoothness

/-! On the actual finite aperture, the optical correction gives the
exact moving-frame equation, with its full causal phase. -/

noncomputable section
open scoped Classical InnerProductSpace ContDiff

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {F : Barrier} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}

open private opticalPhase from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private phase_hasDerivAt from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalSmoothness

private theorem opticalPhase_adjoint_apply (L : Route t) (q : ℝ) (v : (Dits L.light.n).E) :
    (opticalPhase L q).adjoint (opticalPhase L q v) = v := by
  let S := L.light.Z
  change (S.bounded (forward 1 q)).adjoint (S.bounded (forward 1 q) v) = _
  rw [boundedAdj _ (forwardBB _ _), boundedMul S (bbStar (forwardBB _ _)) (forwardBB _ _)]
  have h : star (forward 1 q) * forward 1 q = (1 : ℝ → ℂ) := by
    funext p
    change star (forward 1 q p) * forward 1 q p = 1
    rw [Complex.star_def, Complex.conj_mul', forwardNorm]
    norm_num
  rw [h, boundedOne]

private theorem opticalPhase_commutes (L : Route t) (s : ℝ) (v : (Dits L.light.n).E) :
    opticsTransport L.light (opticalPhase L s v) =
      opticalPhase L s (opticsTransport L.light v) :=
  QG.Spectral.graphUnique (opticsTransport_graph L.light (opticalPhase L s v))
    (QG.Spectral.boundedPreserves freqMeas (forwardBB 1 s) (opticsTransport_graph L.light v))

/-- Conjugate the original aperture trajectory by the exact causal
transport. The derived generator is precisely free energy plus the
installed radial correction. An additional bare residual is transported
without an aperture-rank factor. -/
theorem opticalMovingFrame_hasDerivAt (B : Belt x H L δ) (hR : 0 < R)
    {v : ℝ → (Dits L.light.n).E} {e : (Dits L.light.n).E} {q : ℝ}
    (hv : HasDerivAt v (-Complex.I • L.light.H (v q) + e) q) :
    let u := fun s => opticalPhase L (L.m s) (v s)
    HasDerivAt u (-Complex.I • ((L.light.H + B.generator q) (u q)) +
      opticalPhase L (L.m q) e) q := by
  let U := fun s => opticalPhase L (L.m s)
  let Z := opticsTransport L.light
  have hm := ((routeMean_contDiff L hR 1).differentiable (by simp) q).hasDerivAt
  have hU : HasDerivAt U (deriv L.m q • (-Complex.I • (U q * Z))) q :=
    (phase_hasDerivAt L (L.m q)).scomp q hm
  let K := (Dits L.light.n).E
  let P := ContinuousLinearMap.restrictScalarsL ℂ K K ℝ ℝ
  have hUr : HasDerivAt (fun s => (U s).restrictScalars ℝ)
      ((deriv L.m q • (-Complex.I • (U q * Z))).restrictScalars ℝ) q :=
    P.hasFDerivAt.comp_hasDerivAt q hU
  have hd := hUr.clm_apply hv
  change HasDerivAt (fun s => U s (v s))
    ((deriv L.m q • (-Complex.I • (U q * Z))) (v q) + U q (-Complex.I • L.light.H (v q) + e)) q at hd
  dsimp only
  convert hd using 1
  rw [add_comm (L.light.H), beltGenerator_formula]
  change -Complex.I • ((U q * L.light.H * (U q).adjoint +
      deriv L.m q • Z - L.light.H + L.light.H) (U q (v q))) + U q e = _
  rw [sub_add_cancel]
  have hleft : (U q).adjoint (U q (v q)) = v q :=
    opticalPhase_adjoint_apply L (L.m q) (v q)
  have hcomm : Z (U q (v q)) = U q (Z (v q)) :=
    opticalPhase_commutes L (L.m q) (v q)
  simp only [add_apply, mul_apply_eq_comp, smul_apply, map_add, map_smul,
    hleft, hcomm, smul_add, smul_comm (-Complex.I)]
  abel

end QG.Scalar.Records
