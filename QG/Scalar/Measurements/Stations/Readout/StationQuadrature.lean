import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
import QG.Scalar.Measurements.Stations.Readout.StationVacuumMean

/-! Returned ordinary quadratures on the actual sharp writer input. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.StationFlags QG.Scalar.Fields
open QG.Scalar.Integration (splitUnitary_pair)
open private stationOrdinaryLift stationOrdinaryLift_op stationReturnedSharp stationReturnedSharp_apply
  stationReturnedAxis_derivative stationReturnedResidual_commutes stationLeft_mul
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private response_stone_continuous response_moving_clock_deriv
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
variable {lab : Apparatus x}

private def stationScaledOrbit (lab : Apparatus x) (f : Amp) (t : ℝ) : Unitary lab.H lab.H :=
  stationOrdinaryLift lab f (Real.sqrt 2 * t)

private theorem stationLift_stone (w : Field x) (lab : Apparatus x) {f : Amp} (hf : Amplitude f) :
    ∃ A : Spectrum lab.H, Stone A (stationOrdinaryLift lab f) ∧
      ∀ a b z, Graph (w.freeΦ f).operator a z →
        Graph A.operator (lab.split.pair a b) (lab.split.pair z b) := by
  obtain ⟨A,hA,hProduct⟩ := stationSpectrumOnLeft lab.split (w.freeΦ f)
  have h (t : ℝ) (v : lab.H.E) : stationOrdinaryLift lab f t v = A.bounded (wave t) v := by
    have hc : unitaryOp (x.F.D (t • f)) = (w.freeΦ f).bounded (wave t) :=
      ContinuousLinearMap.ext ((w.ordinary _ hf).1 t)
    exact DFunLike.congr_fun ((stationOrdinaryLift_op lab f t).trans (by rw [hc, hA])) v
  exact ⟨A, stoneOfGroup _ h, hProduct⟩

private theorem stationLift_zero (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (lab : Apparatus x) (f : Amp) (v : lab.H.E) :
    stationOrdinaryLift lab f 0 v = v := by
  have h : unitaryOp (stationOrdinaryLift lab f 0) = 1 := by
    rw [stationOrdinaryLift_op]
    apply onTotal (pairTotal lab.split)
    rintro ⟨a,b⟩
    rw [lab.split.first, one_apply_eq_self]
    congr 1
    change x.F.D (0 • f) a = a
    rw [hS, zero_smul]
    exact S.displacement_zero a
  exact DFunLike.congr_fun h v

private theorem stationLift_scaled (lab : Apparatus x) (b : ℝ) (f : Amp) (t : ℝ) (v : lab.H.E) :
    stationScaledOrbit lab (b • f) t v = stationScaledOrbit lab f (b * t) v := by
  have h : unitaryOp (stationScaledOrbit lab (b • f) t) =
      unitaryOp (stationScaledOrbit lab f (b * t)) := by
    simp only [stationScaledOrbit, stationOrdinaryLift_op, ← mul_smul,
      mul_assoc, mul_comm t b]
  exact DFunLike.congr_fun h v

private theorem stationLift_scaled_derivative (lab : Apparatus x) {f : Amp} {v z : lab.H.E}
    (h : HasDerivAt (fun t => stationScaledOrbit lab f t v) (Complex.I • z) 0) (b : ℝ) :
    HasDerivAt (fun t => stationScaledOrbit lab (b • f) t v) (Complex.I • (b • z)) 0 := by
  have hs : HasDerivAt (fun t : ℝ => b * t) b 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul b
  have h' : HasDerivAt (fun t => stationScaledOrbit lab f t v) (Complex.I • z) (b * 0) := by
    simpa only [mul_zero] using h
  have hD := (h'.scomp 0 hs).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => stationLift_scaled lab b f t v)
  simpa only [smul_comm b Complex.I] using hD

private theorem stationLift_add_derivative (w : Field x) (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (lab : Apparatus x) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) {v y z : lab.H.E}
    (hy : HasDerivAt (fun t => stationScaledOrbit lab f t v) (Complex.I • y) 0)
    (hz : HasDerivAt (fun t => stationScaledOrbit lab g t v) (Complex.I • z) 0) :
    HasDerivAt (fun t => stationScaledOrbit lab (f + g) t v) (Complex.I • (y + z)) 0 := by
  let P := stationScaledOrbit lab f
  let Q := stationScaledOrbit lab g
  let p (t : ℝ) := Complex.exp (Complex.I * (((Real.sqrt 2 * t)^2 * (pairAmp f g).im : ℝ) : ℂ))
  have hP₀ (u : lab.H.E) : P 0 u = u := by
    simpa only [P, stationScaledOrbit, mul_zero] using stationLift_zero S hS lab f u
  have hQ₀ (u : lab.H.E) : Q 0 u = u := by
    simpa only [Q, stationScaledOrbit, mul_zero] using stationLift_zero S hS lab g u
  obtain ⟨A,hA,_⟩ := stationLift_stone w lab hf
  have hPcont (u : lab.H.E) : ContinuousAt (fun t => P t u) 0 := by
    have hh : Continuous (fun t : ℝ => Real.sqrt 2 * t) := by fun_prop
    exact ((response_stone_continuous hA u).comp hh).continuousAt
  have hY : HasDerivAt (fun t => P t (Q 0 v)) (Complex.I • y) 0 := by rwa [hQ₀]
  have hPQ := response_moving_clock_deriv P hPcont hz hY
  have hp : HasDerivAt p 0 0 := by
    have hlin : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t) (Real.sqrt 2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (Real.sqrt 2)
    simpa [p] using (((hlin.pow 2).mul_const (pairAmp f g).im).ofReal_comp.const_mul Complex.I).cexp
  have hProd (t : ℝ) : p t • P t (Q t v) = stationScaledOrbit lab (f + g) t v := by
    let a := Real.sqrt 2 * t
    have hPair : (pairAmp (a • f) (a • g)).im = a^2 * (pairAmp f g).im := by
      change (pairAmp ((a : ℂ) • f) ((a : ℂ) • g)).im = _
      rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
        ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hOp : p t • (unitaryOp (P t) * unitaryOp (Q t)) =
        unitaryOp (stationScaledOrbit lab (f + g) t) := by
      apply onTotal (pairTotal lab.split)
      rintro ⟨u,k⟩
      simp only [P, Q, stationScaledOrbit, stationOrdinaryLift_op, smul_apply, mul_apply_eq_comp, lab.split.first]
      let J := pairWith lab.split k
      change p t • J (x.F.D (a • f) (x.F.D (a • g) u)) = J (x.F.D (a • (f + g)) u)
      rw [hS]
      change p t • J (S.displacement (a • f) (S.displacement (a • g) u)) =
        J (S.displacement (a • (f + g)) u)
      rw [S.displacement_mul (line_valid hf a) (line_valid hg a), map_smul, smul_smul,
        ordinaryPhase, hPair, ← smul_add, show p t * _ = (1 : ℂ) by
          dsimp only [p, a]
          rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero], one_smul]
    exact DFunLike.congr_fun hOp v
  have hD := (hp.smul hPQ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hProd t).symm)
  simpa only [p, mul_zero, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, Complex.exp_zero,
    hP₀, zero_mul, mul_zero, zero_smul, one_smul, zero_add, add_zero, smul_add] using hD

private theorem stationLift_finset_derivative (w : Field x) (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (lab : Apparatus x)
    {α : Type} (s : Finset α) (f : α → Amp) (y : α → lab.H.E) (v : lab.H.E)
    (hf : ∀ i ∈ s, Amplitude (f i))
    (hy : ∀ i ∈ s, HasDerivAt (fun t => stationScaledOrbit lab (f i) t v)
      (Complex.I • y i) 0) :
    Amplitude (∑ i ∈ s, f i) ∧
      HasDerivAt (fun t => stationScaledOrbit lab (∑ i ∈ s, f i) t v)
        (Complex.I • ∑ i ∈ s, y i) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, smul_zero]
    refine ⟨zero_amplitude, (hasDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq ?_⟩
    apply Filter.Eventually.of_forall
    intro t
    have hOp : unitaryOp (stationScaledOrbit lab 0 t) = 1 := by
      rw [stationScaledOrbit, stationOrdinaryLift_op]
      apply onTotal (pairTotal lab.split)
      rintro ⟨a,b⟩
      rw [lab.split.first, one_apply_eq_self]
      congr 1
      change x.F.D ((Real.sqrt 2 * t) • 0) a = a
      rw [hS, smul_zero]
      exact S.displacement_zero a
    exact DFunLike.congr_fun hOp v
  | @insert i s hi ih =>
    have hFi := hf i (Finset.mem_insert_self i s)
    have hYi := hy i (Finset.mem_insert_self i s)
    obtain ⟨hFs,hYs⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨amplitude_add hFi hFs, stationLift_add_derivative w S hS lab hFi hFs hYi hYs⟩


variable {N : ℕ} {k : Scale N} {T : OscFrame w k.Ports}
variable {R : Columns lab.equipment (RegisterIndex k)}
variable {I : Finset k.Ports} {key : Key k} {F : Unitary lab.H lab.H}
variable {G : ℝ → AxisIndex ↥I → Amp} {encode : Iso k.Message lab.equipment}

private theorem stationLift_pair_derivative (w : Field x) (lab : Apparatus x) {f : Amp}
    (hf : Amplitude f) {a z : x.H.E} (e : lab.equipment.E)
    (hz : Graph (w.freeΦ (Real.sqrt 2 • f)).operator a z) :
    HasDerivAt (fun t => stationScaledOrbit lab f t (lab.split.pair a e))
      (Complex.I • lab.split.pair z e) 0 := by
  have hs := w.ordinary _ (line_valid hf (Real.sqrt 2))
  let J := pairWith lab.split e
  have hD := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hs.2 _ _).mpr hz)
  change HasDerivAt (fun t => J (x.F.D (t • (Real.sqrt 2 • f)) a)) (J (Complex.I • z)) 0 at hD
  rw [map_smul] at hD
  apply hD.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  change stationOrdinaryLift lab f (Real.sqrt 2 * t) (lab.split.pair a e) = _
  rw [stationOrdinaryLift, splitUnitary_pair]
  change lab.split.pair (x.F.D ((Real.sqrt 2 * t) • f) a) e = _
  simp only [J, mul_comm (Real.sqrt 2) t, mul_smul]
  rfl

private theorem stationReturnedResidual_derivative (w : Field x) (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (e : lab.equipment.E) (he : ‖e‖ = 1)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    {r : Amp} (hr : Amplitude r) (hOrth : ∀ j, (pairAmp (G 0 j) r).im = 0)
    {a z : x.H.E} (hz : Graph (w.freeΦ (Real.sqrt 2 • r)).operator a z) :
    HasDerivAt
      (fun t => stationScaledOrbit lab r t (stationReturnedSharp D F (lab.split.pair a e)))
      (Complex.I • stationReturnedSharp D F (lab.split.pair z e)) 0 := by
  let U := (stationReturnedSharp D F).toContinuousLinearEquiv.toContinuousLinearMap
  have hD := (U.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (stationLift_pair_derivative w lab hr e hz)
  change HasDerivAt (fun t => U (stationScaledOrbit lab r t (lab.split.pair a e)))
    (U (Complex.I • lab.split.pair z e)) 0 at hD
  rw [map_smul] at hD
  apply hD.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t =>
    DFunLike.congr_fun (stationReturnedResidual_commutes S hS D hF e he hG hr hOrth
      (Real.sqrt 2 * t)).eq (lab.split.pair a e)

/-- All central graph vectors are taken on the same returned sharp input.
The field residual is symplectically orthogonal to the exchanged modes. -/
theorem stationReturnedQuadratureGraph (w : Field x) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (Q : Central (w := w) lab G) (M : LetterMoments R encode)
    {β : Type} [Fintype β] (n : β → k.Ports → ℕ) (y : β → Key k → Bool)
    (v : β → R.rem.E) (d : β → ℂ)
    {e : lab.equipment.E} (he : ‖e‖ = 1)
    (heq : e = ∑ b, d b • R.V (n b,y b) (v b))
    (q : AxisIndex k.Ports → lab.equipment.E) (hq : ∀ j, Graph (M.quad j).operator e (q j))
    {a : x.H.E} (j : AxisIndex (Fin Q.modes)) {p : x.H.E}
    (hp : Graph (w.freeΦ (Real.sqrt 2 • stationReturnedResidual (G 0) (Q.ambient j))).operator a p) :
    Graph (Q.field j).operator (pullOp D.identify (unitaryOp F) (lab.split.pair a e))
      (pullOp D.identify (unitaryOp F)
        (lab.split.pair p e + lab.split.pair a
          (∑ i : ↥I, (stationReturnedCoeff (G 0) (Q.ambient j) (i,false) • q (i.val,false) +
            stationReturnedCoeff (G 0) (Q.ambient j) (i,true) • q (i.val,true))))) := by
  let f := Q.ambient j
  have hf : Amplitude f := by
    rcases j with ⟨j,_|_⟩
    · exact (Q.symplectic.1 j).1
    · exact (Q.symplectic.1 j).2
  let r := stationReturnedResidual (G 0) f
  let b := stationReturnedCoeff (G 0) f
  let U := stationReturnedSharp D F
  let z := U (lab.split.pair a e)
  obtain ⟨hr,hOrth⟩ := stationReturnedResidual_orthogonal (G 0) hG hf
  have hResid := stationReturnedResidual_derivative w S hS D hF e he hG hr hOrth hp
  have hAxis (i : AxisIndex ↥I) :
      HasDerivAt (fun t => stationScaledOrbit lab (G 0 i) t z)
        (Complex.I • U (lab.split.pair a (q (i.1.val,i.2)))) 0 :=
    stationReturnedAxis_derivative D M hF i a n y v d he heq (hq (i.1.val,i.2))
  let V := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (pairWith (QG.Scalar.Records.swapLegs lab.split) a)
  let fPair (i : ↥I) := b (i,false) • G 0 (i,false) + b (i,true) • G 0 (i,true)
  let yPair (i : ↥I) := b (i,false) • q (i.val,false) + b (i,true) • q (i.val,true)
  have hAxisAmp (i : AxisIndex ↥I) : Amplitude (b i • G 0 i) := by
    apply line_valid
    rcases i with ⟨i,_|_⟩
    · exact (hG.1 i).1
    · exact (hG.1 i).2
  have hPairDeriv (i : ↥I) : HasDerivAt (fun t => stationScaledOrbit lab (fPair i) t z)
      (Complex.I • V (yPair i)) 0 := by
    have h := stationLift_add_derivative w S hS lab (hAxisAmp (i,false)) (hAxisAmp (i,true))
      (stationLift_scaled_derivative lab (hAxis (i,false)) (b (i,false)))
      (stationLift_scaled_derivative lab (hAxis (i,true)) (b (i,true)))
    have hPE : V (yPair i) =
        b (i,false) • U (lab.split.pair a (q (i.val,false))) +
        b (i,true) • U (lab.split.pair a (q (i.val,true))) := by
      simp only [yPair, ← Complex.coe_smul, map_add, map_smul]
      rfl
    rw [hPE]
    exact h
  obtain ⟨hAmp,hSum⟩ := stationLift_finset_derivative w S hS lab Finset.univ fPair
    (fun i => V (yPair i)) z (fun i _ => amplitude_add (hAxisAmp (i,false)) (hAxisAmp (i,true)))
    (fun i _ => hPairDeriv i)
  rw [← map_sum] at hSum
  have hAll := stationLift_add_derivative w S hS lab hr hAmp hResid hSum
  have hDecomp : r + ∑ i, fPair i = f := sub_add_cancel _ _
  rw [hDecomp] at hAll
  apply ((stationWave_stone (Q.field j)).2 _ _).mp
  have hSame (t : ℝ) :
      stationWave (Q.field j) t (U (lab.split.pair a e)) =
        stationScaledOrbit lab f t (U (lab.split.pair a e)) := by
    change (Q.field j).bounded (fun r => cis (t*r)) _ = _
    rw [Q.weyl]
    exact (DFunLike.congr_fun (stationOrdinaryLift_op lab f (Real.sqrt 2*t)) _).symm
  have h := hAll.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hSame t)
  have hV : V (∑ i, yPair i) = U (lab.split.pair a (∑ i, yPair i)) := rfl
  rw [hV, ← map_add] at h
  exact h

end QG.Scalar.Measurements.Stations
