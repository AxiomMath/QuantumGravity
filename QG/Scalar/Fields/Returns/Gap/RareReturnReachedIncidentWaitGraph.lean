import QG.Scalar.Fields.Transfers.MovingOrderedWaitSummedGraph
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentJointGraph
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

/-! Higher graphs of the installed full shell generator, with a graph
weight distinct from the laboratory energy defining the generator. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory Set
open scoped InnerProductSpace
open private sharpMomentumPhase_wave from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
open ScalarModel Boson Removal Recognition QG.Spectral Scattering
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph
open private movingOrderedWait_boundedShellSum
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitSummedGraph

variable {H : Hilbert} {E X A : Spectrum H} {T : ℕ → Op H} {a ζ : ℝ}

/-- The full shell sum propagates a second maximal graph if its first
inverse maps into the laboratory energy domain and its local conjugation
defects are uniformly bounded. The actual shell overlap gives the signed
time price, including all occupations. -/
theorem rareReturn_incident_wait_weighted_graph (hE : E.nonnegative) (hA : A.nonnegative)
    (D : TrialShellBounds E T a ζ) (hX : X.operator = D.operator)
    {m : ℕ} (hm : 0 < m) (R : Op H)
    (hR : graphInverse A 1 = graphInverse E 1 * R)
    (hRE : Commute R (graphInverse A m))
    (hGP : ∀ j, Commute (graphInverse A m) (E.P (trialShell a j)))
    {K : ℝ} (hK : 0 ≤ K) (B : ℕ → Op H)
    (hB : ∀ j, T j * graphInverse A m = graphInverse A m * B j)
    (hNorm : ∀ j, ‖B j - T j‖ ≤ K) :
    ∀ t v z, Graph (A.power m) v z →
      A.graphBound m ((movingOrderedFreeGroup X).U t v) (Real.exp ((3*K)*|t|)*‖z‖) := by
  let G := graphInverse A
  have hGInj : Function.Injective (G m) := by
    intro v w h
    exact graphUnique ((graphInverse_iff hA m (G m v) v).mpr rfl)
      ((graphInverse_iff hA m (G m v) w).mpr h)
  have hSupport (j : ℕ) : let P := E.P (trialShell a j)
      P*(B j-T j) = B j-T j ∧ (B j-T j)*P = B j-T j := by
    let P := E.P (trialShell a j)
    have hi (S R : Op H) (h : G m*S = G m*R) : S = R := by
      ext1 v
      exact hGInj (DFunLike.congr_fun h v)
    have hL : P*B j = B j := hi _ _ (by
      rw [← mul_assoc,(hGP j).eq,mul_assoc,← hB j,← mul_assoc,(D.support j).1,hB j])
    have hR' : B j*P = B j := hi _ _ (by
      rw [← mul_assoc,← hB j,mul_assoc,(hGP j).eq,← mul_assoc,(D.support j).2,hB j])
    exact ⟨by rw [mul_sub,hL,(D.support j).1],by rw [sub_mul,hR',(D.support j).2]⟩
  obtain ⟨Q,hQN,hQ⟩ := movingOrderedWait_boundedShellSum E D.scale_pos hK _ hSupport hNorm
  have hFree (v : H.E) : Graph E.operator (G 1 v) (R v-G 1 v) := by
    apply (powerOne E _ _).mp
    rw [sub_add_cancel]
    rw [← Nat.cast_one]
    exact (graphInverse_iff hE 1 (G 1 v) (R v)).mpr (DFunLike.congr_fun hR v)
  let L : H.E →ₗ[ℂ] E.operator.domain :=
    (G 1).toLinearMap.codRestrict _ fun v => (hFree v).choose
  let V₀ := D.interaction.comp L
  have hV₀ (v : H.E) : ‖V₀ v‖ ≤ (ζ*(‖R‖+1))*‖v‖ := by
    have hG₁ : ‖G 1 v‖ ≤ ‖v‖ := by
      have h := (inversePowerAt hA (p := 1) zero_le_one).2
      exact ((G 1).le_of_opNorm_le
        (by simpa only [G,graphInverse,Nat.cast_one] using h) v).trans_eq (one_mul _)
    calc
      _ ≤ ζ*‖R v-G 1 v‖ := (trialShellSum_relative D.scale_pos D.price_nonneg E T
        D.support D.price (hFree v)).2
      _ ≤ ζ*(‖R v‖+‖G 1 v‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) D.price_nonneg
      _ ≤ ζ*(‖R‖*‖v‖+‖v‖) := mul_le_mul_of_nonneg_left
        (add_le_add (R.le_opNorm _) hG₁) D.price_nonneg
      _ = _ := by ring
  let V : Op H := R-G 1+V₀.mkContinuous (ζ*(‖R‖+1)) hV₀
  have hV (v : H.E) : V v = R v-G 1 v + ∑' j, T j (G 1 v) := rfl
  have hXG (v : H.E) : Graph X.operator (G 1 v) (V v) := by
    rw [hX]
    have hv : E.operator (L v) = R v-G 1 v := (hFree v).choose_spec
    exact ⟨(L v).property, by rw [hV]; exact congrArg (· + ∑' j, T j (G 1 v)) hv⟩
  have hGG (v : H.E) : G 1 (G m v) = G m (G 1 v) := by
    simp only [G,← graphInverse_add hA,Nat.add_comm]
  have hComm (v : H.E) : V (G m v) - G m (V v) = G m (Q (G 1 v)) := by
    have hS₁ := D.summable (L (G m v))
    have hS₂ := D.summable (L v)
    have hSum := hS₁.hasSum.sub (hS₂.hasSum.mapL (G m))
    have hQS := (hQ (G 1 v)).mapL (G m)
    have hEq (j : ℕ) : T j (G 1 (G m v)) - G m (T j (G 1 v)) =
        G m ((B j-T j) (G 1 v)) := by
      have hj : T j (G m (G 1 v)) = G m (B j (G 1 v)) :=
        DFunLike.congr_fun (hB j) (G 1 v)
      rw [hGG,hj,sub_apply,map_sub]
    rw [hV, hV, map_add, map_sub]
    change R (G m v)-G 1 (G m v) + _ - (G m (R v)-G m (G 1 v) + _) = _
    rw [show R (G m v) = G m (R v) from DFunLike.congr_fun hRE.eq v,
      show G m (G 1 v) = G 1 (G m v) from (hGG v).symm, add_sub_add_left_eq_sub]
    exact (hSum.congr_fun (fun j => (hEq j).symm)).unique hQS
  intro t v z hz
  rw [(graphInverse_iff hA m _ _).mp hz]
  obtain ⟨w,hw,hwB⟩ := propagate_inverse hA (movingOrderedFreeGroup_stone X)
    (movingOrderedFreeGroup X).add m hm V Q hXG hComm t z
  exact ⟨w,(graphInverse_iff hA m _ _).mpr hw,hwB.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hQN (abs_nonneg t))) (norm_nonneg _))⟩

/-- On the laboratory carrier the joint comparison weight is
`1 + L*E_lab + N`. Its first inverse is the first laboratory energy
inverse followed by a commuting contraction. -/
private theorem rareReturn_incident_wait_joint_bridge (S : Sectors H)
    {h L : ℝ} (hh : 0 < h) (hL : 1 ≤ L) (m : ℕ) :
    let E := (S.fock h).energy
    let A := S.jointEnergy (L*h) 1
    ∃ R : Op H, graphInverse A 1 = graphInverse E 1 * R ∧
      Commute R (graphInverse A m) ∧
      ∀ D : Set ℝ, MeasurableSet D → Commute (graphInverse A m) (E.P D) := by
  intro E A
  let C := registrationShell h hh.le
  let J := shellEnergy (L*h) 1
  let r (a : RegistrationShell) : ℂ := (((1+a.1.1)/(1+L*a.1.1+a.1.2) : ℝ) : ℂ)
  have hRatio : IsBoundedBorel r := by
    have he : Measurable (fun a : RegistrationShell => a.1.1) :=
      measurable_fst.comp measurable_subtype_coe
    have hn : Measurable (fun a : RegistrationShell => a.1.2) :=
      measurable_snd.comp measurable_subtype_coe
    refine ⟨Complex.measurable_ofReal.comp
      ((he.const_add 1).div (((he.const_mul L).const_add 1).add hn)), 1, fun a => ?_⟩
    rcases a with ⟨⟨e,n⟩,he,hn⟩
    have hLe := mul_le_mul_of_nonneg_right hL he
    simp only [r,Complex.norm_real,Real.norm_of_nonneg (show
      0 ≤ (1+e)/(1+L*e+n) by positivity [zero_le_one.trans hL])]
    apply (div_le_iff₀ (by positivity [zero_le_one.trans hL] : 0 < 1+L*e+n)).mpr
    linarith
  let R := (C.spectral S).bounded r
  have hEnergy {n : ℕ} (k : Shell n) :
      (freeTotal (L*h) k).1 = L*(freeTotal h k).1 := by
    simp only [freeTotal_time,mul_assoc,Finset.mul_sum]
  refine ⟨R,?_,?_,?_⟩
  · ext v : 1
    apply (graphInverse_iff (S.energyScale hh).nonnegative 1 _ _).mp
    have hp := (graphInverse_iff (S.joint_nonnegative (mul_pos (zero_lt_one.trans_le hL) hh)
      zero_le_one) 1 (graphInverse A 1 v) v).mpr rfl
    apply (S.energy_graph (hbar := h) (powerMeas (1 : ℕ)) _ _).mpr
    intro n
    filter_upwards [C.spectral_bounded S hRatio n v,
      (J.spectral_graph S (powerMeas (1 : ℕ)) _ _).mp hp n] with k hRv hv
    change S.wave n ((C.spectral S).bounded r v) k = _
    rw [hRv,hv,smul_smul]
    congr 1
    have he : 0 ≤ (freeTotal h k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => by positivity
    simp only [r,C,registrationShell,J,shellEnergy_value,hEnergy,mul_one,Nat.cast_one,
      powerSymbol,Real.rpow_one,← Complex.ofReal_mul]
    congr 1
    have hDen : 0 < 1+L*(freeTotal h k).1+(n : ℝ) := by
      positivity [zero_le_one.trans hL]
    simpa only [add_assoc] using div_mul_cancel₀ (1+(freeTotal h k).1) hDen.ne'
  · ext v : 1
    let g := distinguishedGraphInverseSymbol m
    have hg := distinguishedGraphInverseSymbol_borel m
    change R ((J.spectral S).bounded g v) = (J.spectral S).bounded g (R v)
    apply S.ext
    intro n
    filter_upwards [C.spectral_bounded S hRatio n ((J.spectral S).bounded g v),
      C.spectral_bounded S hRatio n v, J.spectral_bounded S hg n (R v),
      J.spectral_bounded S hg n v] with k h₁ h₂ h₃ h₄
    rw [h₁,h₃,h₂,h₄,smul_comm]
  · intro D hD
    ext v : 1
    let g := distinguishedGraphInverseSymbol m
    have hg := distinguishedGraphInverseSymbol_borel m
    rw [← boundedInd E hD]
    change (J.spectral S).bounded g (E.bounded (ind D) v) =
      E.bounded (ind D) ((J.spectral S).bounded g v)
    apply S.ext
    intro n
    filter_upwards [J.spectral_bounded S hg n (E.bounded (ind D) v),
      J.spectral_bounded S hg n v, Sectors.energy_bounded_wave S (h := h) (indBB hD)
        n ((J.spectral S).bounded g v),
      Sectors.energy_bounded_wave S (h := h) (indBB hD) n v] with k h₁ h₂ h₃ h₄
    rw [h₁,h₃,h₂,h₄,smul_comm]

private theorem rareReturn_incident_joint_dilation_phase (S : Sectors H)
    {h L : ℝ} (hL : 0 < L) (t : ℝ) (v : H.E) :
    (S.jointEnergy (L*h) 1).bounded (wave t) (S.scaling L v) =
      S.scaling L ((S.jointEnergy h 1).bounded (wave t) v) := by
  let w (a : ℝ) (k : Space3) := a*‖k‖+1
  have hw (a : ℝ) : Measurable (w a) := by dsimp [w]; fun_prop
  let A := (sharpAdditiveObservable (w (L*h)) (hw _)).spectral S
  let B := (sharpAdditiveObservable (w h) (hw _)).spectral S
  change A.bounded (wave t) (S.scaling L v) = S.scaling L (B.bounded (wave t) v)
  have hEq : A.bounded (wave t) * unitaryOp (S.scaling L) =
      unitaryOp (S.scaling L) * B.bounded (wave t) := by
    apply onTotal S.total
    rintro ⟨f,hf⟩
    change A.bounded (wave t) (S.scaling L (S.expVec f)) =
      S.scaling L (B.bounded (wave t) (S.expVec f))
    rw [S.scalingLaw L hL f hf, sharpMomentumPhase_wave S (hw _) t (dilate_valid hL hf),
      sharpMomentumPhase_wave S (hw _) t hf,
      S.scalingLaw L hL _ (sharpMomentumPhase_valid (hw _) _ hf)]
    congr 1
    funext k j
    have hFreq : w (L*h) k = w h (L • k) := by
      rw [show w h (L • k) = h*‖L • k‖+1 from rfl, norm_smul, Real.norm_of_nonneg hL.le]
      dsimp only [w]
      ring
    simp only [sharpMomentumPhase,Pi.smul_apply,smul_eq_mul,dilate,hFreq]
    ring
  exact DFunLike.congr_fun hEq v

/-- The laboratory graph with multiplier `1 + L*E_lab + N` is
exactly the original joint graph after inverse dilation. -/
theorem rareReturn_incident_joint_dilation (S : Sectors H)
    {h L : ℝ} (hL : 0 < L) (m : ℕ) (v z : H.E) :
    Graph ((S.jointEnergy (L*h) 1).power m) (S.scaling L v) (S.scaling L z) ↔
      Graph ((S.jointEnergy h 1).power m) v z := by
  let A := S.jointEnergy (L*h) 1
  let B := S.jointEnergy h 1
  have hLaw (u : H.E) : A.law (S.scaling L u) = B.law u := by
    let := A.finite (S.scaling L u)
    let := B.finite u
    apply Measure.ext_of_charFun
    funext t
    rw [← waveChar, ← waveChar, ← boundedDiag _ (waveBB t), ← boundedDiag _ (waveBB t)]
    rw [rareReturn_incident_joint_dilation_phase S hL, LinearIsometryEquiv.inner_map_map]
  exact (transferGraph hLaw (powerMeas m) v z).symm

/-- The untruncated wait propagates the physical joint graph with weight
`1 + L*E_lab + N` at its original signed date. The remaining local input
is a uniform bound for the literal shell conjugation defects at that weight. -/
theorem rareReturn_incident_wait_joint_graph (S : Sectors H)
    {h L : ℝ} (hh : 0 < h) (hL : 1 ≤ L)
    (D : TrialShellBounds (S.fock h).energy T a ζ) (hX : X.operator = D.operator)
    {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K) (B : ℕ → Op H)
    (hB : ∀ j, T j * graphInverse (S.jointEnergy (L*h) 1) m =
      graphInverse (S.jointEnergy (L*h) 1) m * B j)
    (hNorm : ∀ j, ‖B j-T j‖ ≤ K) :
    ∀ t v z, Graph ((S.jointEnergy (L*h) 1).power m) v z →
      (S.jointEnergy (L*h) 1).graphBound m ((movingOrderedFreeGroup X).U t v)
        (Real.exp ((3*K)*|t|)*‖z‖) := by
  obtain ⟨R,hR,hComm,hP⟩ := rareReturn_incident_wait_joint_bridge S hh hL m
  exact rareReturn_incident_wait_weighted_graph (S.energyScale hh).nonnegative
    (S.joint_nonnegative (mul_pos (zero_lt_one.trans_le hL) hh) zero_le_one)
    D hX hm R hR hComm (fun _ => hP _ measurableSet_Icc) hK B hB hNorm

/-- Under the stated installed shell bounds, the physical signed wait
at laboratory date `L*t` acts on the exact maximal comoving joint graph. -/
theorem rareReturn_incident_wait_comoving_joint_graph (S : Sectors H)
    {h L : ℝ} (hh : 0 < h) (hL : 1 ≤ L)
    (D : TrialShellBounds (S.fock h).energy T a ζ) (hX : X.operator = D.operator)
    {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K) (B : ℕ → Op H)
    (hB : ∀ j, T j * graphInverse (S.jointEnergy (L*h) 1) m =
      graphInverse (S.jointEnergy (L*h) 1) m * B j)
    (hNorm : ∀ j, ‖B j-T j‖ ≤ K) (t : ℝ) {v z : H.E}
    (hv : Graph ((S.jointEnergy h 1).power m) v z) :
    (S.jointEnergy h 1).graphBound m
      ((S.scaling L).symm ((movingOrderedFreeGroup X).U (-(L*t)/h) (S.scaling L v)))
      (Real.exp ((3*K)*|(L*t)/h|)*‖z‖) := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨y,hy,hyN⟩ := rareReturn_incident_wait_joint_graph S hh hL D hX hm hK B hB hNorm
    (-(L*t)/h) _ _ ((rareReturn_incident_joint_dilation S hpos m v z).mpr hv)
  refine ⟨(S.scaling L).symm y, ?_, ?_⟩
  · apply (rareReturn_incident_joint_dilation S hpos m _ _).mp
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hy
  · simpa only [LinearIsometryEquiv.norm_map,neg_div,abs_neg] using hyN

end QG.Scalar.Fields
