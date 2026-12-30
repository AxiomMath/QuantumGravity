import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometry

/-! Local certification of one Euler step and the terminal Lagrangian. -/
namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel
open RecoilCertificate (Subset maskOf)

variable {K : Type} [CommRing K] [DecidableEq K]

structure EulerRows (K : Type) where
  traceR : ℕ → K
  traceT : ℕ → K
  adjusted : MaskTensor K
  hAdjusted : MaskTensor K
  raised : MaskTensor K
  wave : ℕ → K
  value : ℕ → JetMode K

def adjust (half : K) (geo : GeometryRows K) (traceR traceT : ℕ → K) : MaskTensor K :=
  fun m => -(2 : K) • (geo.R m - matrixScale traceR geo.g m) +
    half • (geo.T m - matrixScale traceT geo.g m)

def assemble (geo : GeometryRows K) (rows : EulerRows K) : ℕ → JetMode K :=
  fun m => (matrixScale geo.vol rows.raised m, convolution geo.vol rows.wave m)

structure EulerChecked (k : ℕ) (half : K) (d : ℕ → Index → K) (u : ℕ → JetMode K)
    (geo : GeometryRows K) (rows : EulerRows K) : Prop where
  traceR : MaskAgree k rows.traceR (fun m => half * trace geo.h geo.R m)
  traceT : MaskAgree k rows.traceT (fun m => half * trace geo.h geo.T m)
  adjusted : MaskAgree k rows.adjusted (adjust half geo rows.traceR rows.traceT)
  hAdjusted : MaskAgree k rows.hAdjusted (matrixMul geo.h rows.adjusted)
  raised : MaskAgree k rows.raised (matrixMul rows.hAdjusted geo.h)
  wave : MaskAgree k rows.wave (wave d geo.h geo.Γ (fun m => (u m).2))
  value : MaskAgree k rows.value (assemble geo rows)

theorem EulerChecked.sound {k : ℕ} {half : K} {d : ℕ → Index → K} {u : ℕ → JetMode K}
    {geo : GeometryRows K} {rows : EulerRows K} (hc : GeometryCorrect k half d u geo)
    (proof : EulerChecked k half d u geo rows) :
    Agree k (read rows.value) (jetEulerAt 1 2 half (-1) (read d) (read u)) := by
  let g := canonicalMetric u
  let h := canonicalInverse u
  let R := canonicalRicci half d u
  let T := canonicalGrad d u
  let vol := canonicalVolume half u
  let J := fun A => -(2 : K) • jetTraceAdjust half g h R A + half • jetTraceAdjust half g h T A
  let W := fun A => (-1 : K) * jetBox (read d) h (canonicalΓ half d u) (fun B => (read u B).2) A
  have hr : Agree k (read rows.traceR) (fun A => half * jetTrace h R A) :=
    proof.traceR.toSubsets.trans
      (((Agree.of_eq (read_trace geo.h geo.R)).trans (trace_agrees hc.h hc.R)).map (half * ·))
  have ht : Agree k (read rows.traceT) (fun A => half * jetTrace h T A) :=
    proof.traceT.toSubsets.trans
      (((Agree.of_eq (read_trace geo.h geo.T)).trans (trace_agrees hc.h hc.T)).map (half * ·))
  have hsR := (Agree.of_eq (read_matrixScale rows.traceR geo.g)).trans (matrixScale_agrees hr hc.g)
  have hsT := (Agree.of_eq (read_matrixScale rows.traceT geo.g)).trans (matrixScale_agrees ht hc.g)
  have hj : Agree k (read rows.adjusted) J :=
    proof.adjusted.toSubsets.trans
      (((hc.R.map₂ hsR (· - ·)).map ((-(2 : K)) • ·)).map₂
        ((hc.T.map₂ hsT (· - ·)).map (half • ·)) (· + ·))
  have hhj : Agree k (read rows.hAdjusted) (jetMatrixMul h J) :=
    proof.hAdjusted.toSubsets.trans ((Agree.of_eq (read_matrixMul geo.h rows.adjusted)).trans
      (matrixMul_agrees hc.h hj))
  have hraised : Agree k (read rows.raised) (jetMatrixMul (jetMatrixMul h J) h) :=
    proof.raised.toSubsets.trans ((Agree.of_eq (read_matrixMul rows.hAdjusted geo.h)).trans
      (matrixMul_agrees hhj hc.h))
  have hw : Agree k (read rows.wave) W :=
    proof.wave.toSubsets.trans ((Agree.of_eq (read_wave d geo.h geo.Γ (fun m => (u m).2))).trans
      ((box_agrees (read d) (fun B => (read u B).2) hc.h hc.Γ).map ((-1 : K) * ·)))
  refine proof.value.toSubsets.trans (fun A hA => Prod.ext ?_ ?_)
  · change read (matrixScale geo.vol rows.raised) A =
      jetMatrixScale vol (fun B => (1 : K) • jetMatrixMul (jetMatrixMul h J) h B) A
    simp only [one_smul, read_matrixScale]
    exact matrixScale_agrees hc.vol hraised A hA
  · change read (convolution geo.vol rows.wave) A = jetMul vol W A
    rw [read_convolution]
    exact mul_agrees hc.vol hw A hA

def lagTrace (geo : GeometryRows K) (half : K) : ℕ → K :=
  trace geo.h (fun m => (2 : K) • geo.R m - half • geo.T m)

theorem lagrangian_checked {k : ℕ} {half : K} {d : ℕ → Index → K} {u : ℕ → JetMode K}
    {geo : GeometryRows K} {t : ℕ → K} (hc : GeometryCorrect k half d u geo)
    (ht : MaskAgree k t (lagTrace geo half)) :
    Agree k (read (convolution geo.vol t)) (jetLagrangianAt 1 2 half (-1) (read d) (read u)) := by
  have htrace : Agree k (read t) (jetTrace (canonicalInverse u)
      (fun A => (2 : K) • canonicalRicci half d u A - half • canonicalGrad d u A)) :=
    ht.toSubsets.trans ((Agree.of_eq (read_trace _ _)).trans
      (trace_agrees hc.h ((hc.R.map ((2 : K) • ·)).map₂ (hc.T.map (half • ·)) (· - ·))))
  intro A hA
  change read (convolution geo.vol t) A =
    jetMul (canonicalVolume half u) (jetTrace (canonicalInverse u)
      (fun B => (2 : K) • canonicalRicci half d u B - half • canonicalGrad d u B)) A
  rw [read_convolution]
  exact mul_agrees hc.vol htrace A hA

omit [DecidableEq K] in
def correct (den half : K) (w : ℕ → K) (u E : ℕ → JetMode K) (n m : ℕ) : JetMode K :=
  den ^ maskRank m • u m + if maskRank m = n + 2 then
    jetDeDonder half (den ^ (maskRank m - 1) * w m) (E m) else 0

omit [DecidableEq K] in
theorem correct_checked {den half : K} {w : ℕ → K} {d : ℕ → Index → K} {n : ℕ}
    {u E v : ℕ → JetMode K} (hb : ∀ A : Subset, A.card ≤ 5)
    (he : Agree (n + 2) (read E) (jetEulerAt 1 2 half (-1) (read d) (read u)))
    (hv : MaskAgree 5 v (correct den half w u E n)) :
    read v = fun A => den ^ A.card • read u A + if A.card = n + 2 then
      jetDeDonder half (den ^ (A.card - 1) * read w A)
        (jetEulerAt 1 2 half (-1) (read d) (read u) A) else 0 := by
  funext A
  rw [hv.toSubsets A (hb A)]
  have hr : maskRank (maskOf A) = A.card := by simp only [maskRank, fromMask_maskOf]
  change den ^ maskRank (maskOf A) • read u A + _ = _
  simp only [read, hr]
  congr 1
  split
  · rename_i hA
    exact congrArg (jetDeDonder half (den ^ (A.card - 1) * w (maskOf A)))
      (he A hA.le)
  · rfl

end QG.Scalar.Scattering.RecoilCertificatePolynomial
