import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeUncut
import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeProducts
import QG.Scalar.Dynamics.Radiation.Counting.LargeMomentsTangent
import QG.Scalar.Fields.Transfers.MovingAdditiveGraph
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! Exact normalized coordinate graphs in the freely displaced frame. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory
open private coord_quantum continuous_chargeCoord at4_linear
  jumpMeasure_mean jumpMeasure_integral
  from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private chargeCoordinateGraph from QG.Scalar.Dynamics.Radiation.Counting.LargeChargeProducts

private theorem freeTotal_coord (c : Constants) (i : Index) {n : ℕ} (k : Shell n) :
    at4 (freeTotal c.hbar k) i = ∑ j, at4 (quantum c (k j)) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · change (freeTotal c.hbar k).1 = ∑ j, (c.hbar • nullVec (k j)).1
    rw [freeTotal_time]
    rfl
  · change (freeTotal c.hbar k).2 i = ∑ j, (c.hbar • nullVec (k j)).2 i
    rw [freeTotal_space]
    simp only [nullVec,Prod.smul_snd,WithLp.ofLp_sum,Finset.sum_apply]

private theorem freeCharge_coord_graph {c : Constants} {H : Hilbert} (S : Sectors H)
    (i : Index) {v z : H.E} :
    let w := fun k => at4 (quantum c k) i
    Graph (Spectrum.operator ((sharpAdditiveObservable w (coord_quantum c i).measurable).spectral S)) v z ↔
      Graph ((S.fock c.hbar).charge.mult fun p => (at4 p i : ℂ)) v z := by
  intro w
  have hw := (coord_quantum c i).measurable
  have hm : Measurable (fun p : Four => (at4 p i : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_chargeCoord i).measurable
  change Graph (((sharpAdditiveObservable w hw).spectral S).mult freq) v z ↔ _
  rw [(sharpAdditiveObservable w hw).spectral_graph S freqMeas,
    S.charge_graph (hbar := c.hbar) hm]
  simp only [freq,freeTotal_coord,sharpAdditiveObservable,w]

variable {c : Constants} {x : Realized c}

/-- The coherent scalar in the coordinate graph is the corresponding
component of the physical mean charge. -/
theorem freeClock_charge_center {g : Amp} (hg : Amplitude g) (he : SmoothEnergy (toEnergy c g))
    (i : Index) : (pairAmp g (weightAmp (fun k => at4 (quantum c k) i) g)).re =
      at4 (meanCharge c g) i := by
  have hEq : weightedAmp g (fun _ => (1 : ℝ)) = g := by
    funext k
    exact one_smul ℝ (g k)
  have hPair := charge_label_pairing g (fun _ => (1 : ℝ)) (fun k => at4 (quantum c k) i)
  rw [hEq] at hPair
  change pairAmp g (weightAmp (fun k => at4 (quantum c k) i) g) = _ at hPair
  rw [hPair,Complex.ofReal_re,← jumpMeasure_mean c hg he,
    jumpMeasure_integral c hg i (f := fun z : ℝ => z) continuous_id]
  simp only [one_mul,smul_eq_mul,mul_comm]

/-- Before any fitted-clock replacement, the actual normalized physical
coordinate in the coherent frame is exactly its vertical field plus the
free diagonal charge divided by the count amplitude. The centering in
this identity is the coherent scalar for that coordinate. -/
theorem freeClock_physical_coordinate (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (i : Index) {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    {g : Amp} (hg : Amplitude g) (hgω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g))
    (hgq : Amplitude (weightAmp (fun k => at4 (quantum c k) i) g))
    (hgq₁ : Amplitude (weightAmp (fun k => at4 (quantum c k) i) (weightAmp (labelWeight 1) g)))
    (A : OneDateLadder S (weightAmp (fun k => at4 (quantum c k) i) g))
    {v z f q : x.H.E} (hv : Graph ((S.fock c.hbar).energy.power 1) v z)
    (hf : Graph A.Y.operator v f)
    (hq : Graph ((S.fock c.hbar).charge.mult fun p => (at4 p i : ℂ)) v q) :
    let w := fun k => at4 (quantum c k) i
    let a := (pairAmp g (weightAmp w g)).re
    let U := (S.displacement (s • g)).trans ((S.scaling L).trans x.energyMap.symm)
    Graph (x.C.charge.mult fun p => (((L / s) * at4 p i - s * a : ℝ) : ℂ))
      (U v) (U (f + ((s⁻¹ : ℝ) : ℂ) • q)) := by
  intro w a U
  have hw := (coord_quantum c i).measurable
  let D := S.displacement (s • g)
  have hsω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) (s • g)) := by
    rw [weightAmp_real_smul]
    exact line_valid hgω s
  have hsq : Amplitude (weightAmp w (s • g)) := by
    rw [weightAmp_real_smul]
    exact line_valid hgq s
  have hsq₁ : Amplitude (weightAmp w (weightAmp (labelWeight 1) (s • g))) := by
    rw [weightAmp_real_smul,weightAmp_real_smul]
    exact line_valid hgq₁ s
  obtain ⟨X,hX⟩ := stone_exists _ (ordinary_line S (line_valid (amplitude_smul Complex.I hgq) s))
    (ordinary_continuous S (line_valid (amplitude_smul Complex.I hgq) s))
  have hXs := ordinary_graph_real_smul S s A.vertical hX hf
  have hXs' : Stone X (fun t : ℝ => S.displacement (t • (Complex.I • weightAmp w (s • g)))) := by
    simpa only [weightAmp_real_smul,smul_comm Complex.I s] using hX
  have hAdd := uncapped_charge_displacement c.quantum S hw (line_valid hg s)
    hsω hsq hsq₁ hXs' hv ((freeCharge_coord_graph S i).mpr hq) hXs
  have hMoment : (pairAmp (s • g) (weightAmp w (s • g))).re = s ^ 2 * a := by
    rw [weightAmp_real_smul]
    change (pairAmp ((s : ℂ) • g) ((s : ℂ) • weightAmp w g)).re = _
    rw [pair_smul_left,pair_smul_right,Complex.conj_ofReal,← mul_assoc,← pow_two,
      ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hDisplaced := (freeCharge_coord_graph S i).mp hAdd
  rw [hMoment] at hDisplaced
  let C := (S.fock c.hbar).charge
  let symb (p : Four) : ℂ := ↑(s⁻¹ * at4 p i - s * a)
  have hsymb : Measurable symb := Complex.continuous_ofReal.measurable.comp
    (((continuous_chargeCoord i).measurable.const_mul _).sub_const _)
  have hCoord : Measurable (fun p : Four => (at4 p i : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_chargeCoord i).measurable
  have hSub := graphAdd (hCoord.const_smul (s⁻¹ : ℂ)) measurable_const
    (graphSmul hCoord hDisplaced (s⁻¹ : ℂ)) (graphConst C (D v) (-(↑(s*a) : ℂ)))
  have hSymbol : ((s⁻¹ : ℂ) • (fun p : Four => (at4 p i : ℂ))) + (fun _ => -(↑(s*a) : ℂ)) = symb := by
    funext p
    push_cast
    simp [symb,sub_eq_add_neg]
  have hSum : s⁻¹ • (q + s • f + (s ^ 2 * a) • v) + (-(s*a)) • v =
      f + s⁻¹ • q := by
    rw [smul_add,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul,
      show s⁻¹ * (s ^ 2 * a) = s*a by field_simp [hs.ne']]
    simp only [neg_smul]
    abel
  change Graph (C.mult _) (D v)
    ((s⁻¹ : ℂ) • D (q + s • f + (s ^ 2 * a) • v) + (-(↑(s*a) : ℂ)) • D v) at hSub
  rw [hSymbol,← Complex.ofReal_neg,← Complex.coe_smul,← Complex.coe_smul,← D.map_smul,
    ← D.map_smul,← D.map_add] at hSub
  rw [← Complex.ofReal_inv] at hSub
  change Graph (C.mult symb) (D v)
    (D (s⁻¹ • (q + s • f + (s ^ 2 * a) • v) + (-(s*a)) • v)) at hSub
  rw [hSum] at hSub
  let V := (S.scaling L).trans x.energyMap.symm
  let m (p : Four) := L • p
  have hm : Measurable m := by dsimp only [m]; fun_prop
  have hLaw (u : x.H.E) : C.law u = (marginal x.C.charge hm).spectral.law (V u) := by
    change C.law u = (x.C.charge.law (x.energyMap.symm (S.scaling L u))).map m
    rw [← transportLaw x.Q.charges,LinearIsometryEquiv.apply_symm_apply]
    change C.law u = (x.F.charge.law (S.scaling L u)).map m
    rw [hF,scaled_charge_law c S hL,LinearIsometryEquiv.symm_apply_apply]
  have hMapped := (marginalGraph x.C.charge hm hsymb _ _).mp
    ((transferGraph (fun u => (hLaw u).symm) hsymb _ _).mp hSub)
  have hScaled : symb ∘ m = fun p : Four => (((L / s) * at4 p i - s * a : ℝ) : ℂ) := by
    funext p
    have hAt : at4 (L • p) i = L * at4 p i := by
      exact Fin.cases rfl (fun _ => rfl) i
    dsimp only [symb,Function.comp_apply,m]
    rw [hAt,div_eq_mul_inv]
    ring_nf
  rw [hScaled] at hMapped
  exact hMapped

/-- With the fixed centre supplied by the return, the discrepancy of the
coherent coordinate formula is the scalar centre error. This gives the
actual normalized charge graph at the supplied centre. -/
theorem freeClock_fitted_coordinate (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (i : Index) {L b : ℝ} (hL : 0 < L) (hb : b ≠ 0) (C : Four)
    {g : Amp} (hg : Amplitude g) (hgω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g))
    (hgq : Amplitude (weightAmp (fun k => at4 (quantum c k) i) g))
    (hgq₁ : Amplitude (weightAmp (fun k => at4 (quantum c k) i) (weightAmp (labelWeight 1) g)))
    (A : OneDateLadder S (weightAmp (fun k => at4 (quantum c k) i) g))
    {v z f q : x.H.E} (hv : Graph ((S.fock c.hbar).energy.power 1) v z)
    (hf : Graph A.Y.operator v f)
    (hq : Graph ((S.fock c.hbar).charge.mult fun p => (at4 p i : ℂ)) v q) :
    let s := L * b ^ 2
    let a := (pairAmp g (weightAmp (fun k => at4 (quantum c k) i) g)).re
    let δ := s * a - (b ^ 2)⁻¹ * at4 C i
    let U := (S.displacement (s • g)).trans ((S.scaling L).trans x.energyMap.symm)
    let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
    Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) i).operator
      (U v) (U (f + ((s⁻¹ : ℝ) : ℂ) • q + (δ : ℂ) • v)) := by
  intro s a δ U T
  have hs : 0 < s := mul_pos hL (sq_pos_of_ne_zero hb)
  have hGraph := freeClock_physical_coordinate S hF i hL hs hg hgω hgq hgq₁ A hv hf hq
  change Graph (x.C.charge.mult fun p => (((L / s) * at4 p i - s * a : ℝ) : ℂ))
    (U v) (U (f + ((s⁻¹ : ℝ) : ℂ) • q)) at hGraph
  have hMeas : Measurable (fun p : Four => (((L / s) * at4 p i - s * a : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((continuous_chargeCoord i).measurable.const_mul _).sub_const _)
  have hSum := graphAdd hMeas measurable_const hGraph (graphConst x.C.charge (U v) (δ : ℂ))
  have hSymbol : (fun p : Four => (((L / s) * at4 p i - s * a : ℝ) : ℂ)) + (fun _ => (δ : ℂ)) =
      fun p => (at4 (T p) i : ℂ) := by
    funext p
    have hCoeff : L / s = (b ^ 2)⁻¹ := by dsimp only [s]; field_simp
    simp only [Pi.add_apply,δ,T,at4_linear,hCoeff,← Complex.ofReal_add]
    congr 1
    ring
  rw [hSymbol,← U.map_smul,← U.map_add] at hSum
  exact (chargeCoordinateGraph x.C.charge (T := T) (by dsimp [T]; fun_prop) i _ _).mpr hSum

end QG.Scalar.Dynamics.Radiation
