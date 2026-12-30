import QG.Scalar.Geometry.Spacetime.ADMWaveCoercivity
import QG.Scalar.Fields.Slices.ADMSystemEnergy
import QG.Scalar.Fields.Slices.ADMScalarWave
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The local energy balance for the finite family of ADM wave blocks. -/

noncomputable section
open QG.ScalarModel Matrix Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.Scalar.Fields Gauge

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev State := ADMFirstOrderState
private abbrev Form := State →L[ℝ] State →L[ℝ] ℝ

private local instance : IsBoundedSMul ℝ Form :=
  IsBoundedSMul.of_norm_smul_le (fun (a : ℝ) (B : Form) => NormedSpace.norm_smul_le a B)

private def bCoord : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
private def vCoord (i : Axis) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
private def uCoord : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] private theorem bCoord_apply (u : State) : bCoord u = u.1 := rfl
@[simp] private theorem vCoord_apply (i : Axis) (u : State) : vCoord i u = u.2.1 i := rfl
@[simp] private theorem uCoord_apply (u : State) : uCoord u = u.2.2 := rfl

private def coordProduct (x y : State →L[ℝ] ℝ) : Form :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp x y

@[simp] private theorem coordProduct_apply (x y : State →L[ℝ] ℝ) (u v : State) :
    coordProduct x y u v = x u * y v := rfl

private def wavePair (B : Mat3) : Form :=
  coordProduct bCoord bCoord +
    (∑ i : Axis, ∑ j : Axis, B i j • coordProduct (vCoord i) (vCoord j)) + coordProduct uCoord uCoord

private theorem wavePair_apply (h : Mat3) (U Z : State) :
    wavePair h⁻¹ U Z = admWaveEnergyPair h U Z := by
  simp only [wavePair, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, coordProduct_apply,
    smul_eq_mul, bCoord_apply, uCoord_apply, vCoord_apply, admWaveEnergyPair,
    admSpatialPair, dotProduct, mulVec, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def waveMix (B : Mat3) (n : Axis → ℝ) : State →L[ℝ] State :=
  (∑ i : Axis, ∑ j : Axis, (n i * B i j) • (vCoord j).smulRight ((1,0,0) : State)) +
    bCoord.smulRight ((0,n,0) : State)

private def waveSymbol (B : Mat3) (N : ℝ) (V n : Axis → ℝ) : State →L[ℝ] State :=
  -(n ⬝ᵥ V) • ContinuousLinearMap.id ℝ State - N • waveMix B n

private theorem waveSymbol_apply (h : Mat3) (N : ℝ) (V n : Axis → ℝ) (U : State) :
    waveSymbol h⁻¹ N V n U = admWaveSymbol h N V n U := by
  have hm : waveMix h⁻¹ n U = (admSpatialPair h⁻¹ n U.2.1, U.1 • n, 0) := by
    apply Prod.ext
    · simp [waveMix, Prod.fst_sum, admSpatialPair, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    · apply Prod.ext
      · ext i
        simp [waveMix, Prod.snd_sum]
      · simp [waveMix, Prod.snd_sum]
  simp only [waveSymbol, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, hm]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · ext i
      simp [admWaveSymbol, mul_assoc]
    · simp [admWaveSymbol]

private abbrev WaveIndex := Option (Option Axis)

private def stateEntry : WaveIndex → State →L[ℝ] ℝ
  | none => bCoord
  | some none => uCoord
  | some (some k) => vCoord k

private def stateUnit (i : WaveIndex) : State :=
  (if i = none then 1 else 0, fun k => if i = some (some k) then 1 else 0,
    if i = some none then 1 else 0)

private theorem state_expand (U : State) : ∑ i : WaveIndex, stateEntry i U • stateUnit i = U := by
  classical
  apply Prod.ext
  · simp [Prod.fst_sum, stateUnit, mul_ite, stateEntry]
  · apply Prod.ext
    · ext k
      simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, stateUnit, mul_ite, stateEntry]
    · simp [Prod.snd_sum, stateUnit, mul_ite, stateEntry]

private theorem form_expansion (Q : Form) (u v : State) :
    Q u v = ∑ i : WaveIndex, ∑ j : WaveIndex,
      (stateEntry i u * stateEntry j v) * Q (stateUnit i) (stateUnit j) := by
  conv_lhs => rw [← state_expand u, ← state_expand v]
  simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem wavePair_diff_values {h : Four → Mat3} {u v : Four → State} {p : Four}
    (hB : ∀ i j, DifferentiableAt ℝ (fun q => (h q)⁻¹ i j) p)
    (hu : ∀ i, DifferentiableAt ℝ (fun q => stateEntry i (u q)) p)
    (hv : ∀ i, DifferentiableAt ℝ (fun q => stateEntry i (v q)) p) :
    DifferentiableAt ℝ (fun q => wavePair (h q)⁻¹ (u q) (v q)) p := by
  simp only [wavePair_apply, admWaveEnergyPair, admSpatialPair, dotProduct, mulVec]
  refine (((hu none).mul (hv none)).fun_add
    (DifferentiableAt.fun_sum fun i _ => (hu (some (some i))).mul
      (DifferentiableAt.fun_sum fun j _ => (hB i j).mul (hv (some (some j)))))).fun_add
    ((hu (some none)).mul (hv (some none)))

private theorem waveSymbol_diff_values {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {p : Four} (hB : ∀ i j, DifferentiableAt ℝ (fun q => (h q)⁻¹ i j) p)
    (hN : DifferentiableAt ℝ N p) (hV : ∀ i, DifferentiableAt ℝ (fun q => V q i) p)
    (n : Axis → ℝ) (u : State) (i : WaveIndex) :
    DifferentiableAt ℝ
      (fun q => stateEntry i (waveSymbol (h q)⁻¹ (N q) (V q) n u)) p := by
  have hs : DifferentiableAt ℝ (fun q => -(n ⬝ᵥ V q)) p :=
    (DifferentiableAt.fun_sum fun j _ => (differentiableAt_const (n j)).mul (hV j)).neg
  have hrow (i : Axis) : DifferentiableAt ℝ (fun q =>
      ∑ j, (h q)⁻¹ i j * u.2.1 j) p :=
    DifferentiableAt.fun_sum fun j _ => (hB i j).mul_const (u.2.1 j)
  have hb : DifferentiableAt ℝ (fun q => admSpatialPair (h q)⁻¹ n u.2.1) p := by
    unfold admSpatialPair dotProduct mulVec
    exact DifferentiableAt.fun_sum fun i _ => (hrow i).const_mul (n i)
  simp_rw [waveSymbol_apply]
  rcases i with _ | (_ | k)
  · exact (hs.mul_const u.1).fun_sub (hN.mul hb)
  · exact hs.mul_const u.2.2
  · exact (hs.mul_const (u.2.1 k)).fun_sub ((hN.mul_const u.1).mul_const (n k))

private theorem d4_form {Q : Four → Form} {U V : Four → State} {p : Four}
    (hQ : ∀ u v, DifferentiableAt ℝ (fun q => Q q u v) p)
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) (i : Index) :
    d4 (fun q => Q q (U q) (V q)) i p =
      d4 (fun q => Q q (U p) (V p)) i p +
      Q p (fderiv ℝ U p (unit4 i)) (V p) + Q p (U p) (fderiv ℝ V p (unit4 i)) := by
  let u (j : WaveIndex) (q : Four) := stateEntry j (U q)
  let v (j : WaveIndex) (q : Four) := stateEntry j (V q)
  let m (j k : WaveIndex) (q : Four) := Q q (stateUnit j) (stateUnit k)
  have hu (j : WaveIndex) : DifferentiableAt ℝ (u j) p :=
    ((stateEntry j).differentiableAt (x := U p)).comp p hU
  have hv (j : WaveIndex) : DifferentiableAt ℝ (v j) p :=
    ((stateEntry j).differentiableAt (x := V p)).comp p hV
  have hm (j k : WaveIndex) : DifferentiableAt ℝ (m j k) p := hQ _ _
  have hul (j : WaveIndex) : d4 (u j) i p = stateEntry j (fderiv ℝ U p (unit4 i)) := by
    change fderiv ℝ ((stateEntry j) ∘ U) p (unit4 i) = _
    rw [fderiv_comp p (stateEntry j).differentiableAt hU,
      (stateEntry j).fderiv, ContinuousLinearMap.comp_apply]
  have hvl (j : WaveIndex) : d4 (v j) i p = stateEntry j (fderiv ℝ V p (unit4 i)) := by
    change fderiv ℝ ((stateEntry j) ∘ V) p (unit4 i) = _
    rw [fderiv_comp p (stateEntry j).differentiableAt hV,
      (stateEntry j).fderiv, ContinuousLinearMap.comp_apply]
  rw [show (fun q => Q q (U q) (V q)) = (fun q =>
      ∑ j, ∑ k, (u j q * v k q) * m j k q) from funext fun q => form_expansion _ _ _,
    show (fun q => Q q (U p) (V p)) = (fun q =>
      ∑ j, ∑ k, (u j p * v k p) * m j k q) from funext fun q => form_expansion _ _ _,
    form_expansion (Q p) (fderiv ℝ U p (unit4 i)) (V p),
    form_expansion (Q p) (U p) (fderiv ℝ V p (unit4 i))]
  have hadd (j : WaveIndex) : DifferentiableAt ℝ
      (fun q => ∑ k, (u j q * v k q) * m j k q) p :=
    DifferentiableAt.fun_sum fun k _ => ((hu j).mul (hv k)).mul (hm j k)
  have hadd' (j : WaveIndex) : DifferentiableAt ℝ
      (fun q => ∑ k, (u j p * v k p) * m j k q) p :=
    DifferentiableAt.fun_sum fun k _ => (hm j k).const_mul _
  rw [d4_sum _ (fun j _ => hadd j) i, d4_sum _ (fun j _ => hadd' j) i]
  have hsum (j : WaveIndex) : d4 (fun q => ∑ k, (u j q * v k q) * m j k q) i p =
      ∑ k, d4 (fun q => (u j q * v k q) * m j k q) i p :=
    d4_sum _ (fun k _ => ((hu j).mul (hv k)).mul (hm j k)) i
  have hsum' (j : WaveIndex) : d4 (fun q => ∑ k, (u j p * v k p) * m j k q) i p =
      ∑ k, d4 (fun q => (u j p * v k p) * m j k q) i p :=
    d4_sum _ (fun k _ => (hm j k).const_mul _) i
  have hc (j k : WaveIndex) : d4 (fun q => (u j p * v k p) * m j k q) i p =
      (u j p * v k p) * d4 (m j k) i p := by
    rw [d4_mul (differentiableAt_const _) (hm j k)]
    simp [d4]
  have he (j k : WaveIndex) :
      d4 (fun q => (u j q * v k q) * m j k q) i p =
        (u j p * v k p) * d4 (m j k) i p +
        (stateEntry j (fderiv ℝ U p (unit4 i)) * v k p) * m j k p +
        (u j p * stateEntry k (fderiv ℝ V p (unit4 i))) * m j k p := by
    rw [d4_mul (f := fun q => u j q * v k q) ((hu j).mul (hv k)) (hm j k) i,
      d4_mul (hu j) (hv k) i, hul, hvl]
    ring
  simp only [hsum, hsum', hc, he, Finset.sum_add_distrib]
  rfl

private theorem wavePair_symm {h : Mat3} (hh : h.PosDef) (U Z : State) :
    wavePair h⁻¹ U Z = wavePair h⁻¹ Z U := by
  simp only [wavePair_apply, admWaveEnergyPair, admSpatialPair]
  rw [(isHermitian_iff_isSymm.mp hh.inv.1).dotProduct_mulVec_comm (x := U.2.1) (y := Z.2.1)]
  ring

/-- Pointwise divergence identity for the variable-coefficient ADM wave
energy. The coefficient derivatives keep the state frozen at the point. -/
theorem admWave_local_balance {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ADMFirstOrderState} {p : Four} (hh : (h p).PosDef)
    (hB : ∀ i j, DifferentiableAt ℝ (fun q => (h q)⁻¹ i j) p)
    (hN : DifferentiableAt ℝ N p) (hV : ∀ i, DifferentiableAt ℝ (fun q => V q i) p)
    (hU : DifferentiableAt ℝ U p) :
    d4 (fun q => admWaveEnergyPair (h q) (U q) (U q)) 0 p +
        ∑ k, d4 (fun q => admWaveFlux (h q) (N q) (V q) (U q) k) k.succ p =
      d4 (fun q => admWaveEnergyPair (h q) (U p) (U p)) 0 p +
        (∑ k, d4 (fun q => admWaveFlux (h q) (N q) (V q) (U p) k) k.succ p) +
        2 * admWaveEnergyPair (h p) (U p)
          (fderiv ℝ U p (unit4 0) + ∑ k : Axis,
            admWaveSymbol (h p) (N p) (V p) (fun i => axis k i)
              (fderiv ℝ U p (unit4 k.succ))) := by
  let P : Four → Form := fun q => wavePair (h q)⁻¹
  let A (k : Axis) (q : Four) := waveSymbol (h q)⁻¹ (N q) (V q) (fun i => axis k i)
  let Q (k : Axis) : Four → Form := fun q => (P q).bilinearComp (ContinuousLinearMap.id ℝ State) (A k q)
  have hP (u v : State) : DifferentiableAt ℝ (fun q => P q u v) p :=
    wavePair_diff_values hB (fun _ => differentiableAt_const _) (fun _ => differentiableAt_const _)
  have hQ (k : Axis) (u v : State) : DifferentiableAt ℝ (fun q => Q k q u v) p := by
    change DifferentiableAt ℝ (fun q => wavePair (h q)⁻¹ u (A k q v)) p
    exact wavePair_diff_values hB (fun _ => differentiableAt_const _)
      (fun i => waveSymbol_diff_values hB hN hV (fun j => axis k j) v i)

  have hq (k : Axis) (q : Four) (u v : State) :
      Q k q u v = admWaveEnergyPair (h q) u
        (admWaveSymbol (h q) (N q) (V q) (fun i => axis k i) v) := by
    simp only [Q, A, P, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
      wavePair_apply, waveSymbol_apply]
  have hFlux (k : Axis) (q : Four) (u : State) :
      admWaveFlux (h q) (N q) (V q) u k = Q k q u u := (hq k q u u).symm
  simp_rw [hFlux, ← wavePair_apply]
  change d4 (fun q => P q (U q) (U q)) 0 p + (∑ k, d4 (fun q => Q k q (U q) (U q)) k.succ p) = _
  have hPw := d4_form hP hU hU 0
  rw [wavePair_symm hh (fderiv ℝ U p (unit4 0)) (U p)] at hPw
  rw [hPw]
  have hS (k : Axis) (u v : State) : Q k p u v = Q k p v u := by
    rw [hq, hq]
    exact adm_wave_symbol_symmetric hh _ _ _ u v
  have hQw (k : Axis) := d4_form (hQ k) hU hU k.succ
  simp_rw [hS _ (fderiv ℝ U p (unit4 _)) (U p)] at hQw
  simp_rw [hQw, hq, ← wavePair_apply, Finset.sum_add_distrib, map_add, map_sum]
  ring


private theorem wavePair_contDiffOn {h : Four → Mat3} {O : Set Four}
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O) :
    ContDiffOn ℝ 1 (fun p => wavePair (h p)⁻¹) O := by
  exact (contDiffOn_const.add (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (hB i j).smul contDiffOn_const)).add contDiffOn_const

private theorem waveSymbol_contDiffOn {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {O : Set Four} (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O)
    (hN : ContDiffOn ℝ 1 N O) (hV : ∀ i, ContDiffOn ℝ 1 (fun p => V p i) O) (n : Axis → ℝ) :
    ContDiffOn ℝ 1 (fun p => waveSymbol (h p)⁻¹ (N p) (V p) n) O := by
  have hD : ContDiffOn ℝ 1 (fun p => n ⬝ᵥ V p) O :=
    ContDiffOn.sum fun i _ => contDiffOn_const.mul (hV i)
  have hM : ContDiffOn ℝ 1 (fun p => waveMix (h p)⁻¹ n) O := by
    exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (contDiffOn_const.mul (hB i j)).smul contDiffOn_const).add contDiffOn_const
  exact (hD.neg.smul contDiffOn_const).sub (hN.smul hM)

private theorem form_contDiffOn_of_entries {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {O : Set X} {P : X → Form}
    (hc : ∀ i j : WaveIndex, ContDiffOn ℝ 1 (fun p => P p (stateUnit i) (stateUnit j)) O) :
    ContDiffOn ℝ 1 P O := by
  have he : P = fun p => ∑ i : WaveIndex, ∑ j : WaveIndex,
      P p (stateUnit i) (stateUnit j) • coordProduct (stateEntry i) (stateEntry j) := by
    funext p
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [form_expansion (P p) u v]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, coordProduct_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hc i j).smul contDiffOn_const

private theorem d4_fixed_form {P : Four → Form} {p : Four} (hP : DifferentiableAt ℝ P p)
    (i : Index) (u : State) :
    d4 (fun q => P q u u) i p = (fderiv ℝ P p (unit4 i)) u u := by
  unfold d4
  rw [fderiv_clm_apply (hP.clm_apply (differentiableAt_const _)) (differentiableAt_const _),
    fderiv_clm_apply hP (differentiableAt_const _)]
  simp

private theorem form_abs_le (P : Form) (u v : State) :
    |P u v| ≤ ‖P‖ * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((P u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (P.le_opNorm u) (norm_nonneg _))

/-- The coefficient contribution to the energy divergence of a finite
system of ADM wave equations. The rate term is the bound on the system's
right side divided by the norm of its state. -/
def admWaveCoefficientRate (h : Four → Mat3) (N : Function4)
    (V : Four → Axis → ℝ) (L : ℝ) (p : Four) : ℝ :=
  let P (q : Four) := wavePair (h q)⁻¹
  let Q (k : Axis) (q : Four) := (P q).bilinearComp (ContinuousLinearMap.id ℝ State)
    (waveSymbol (h q)⁻¹ (N q) (V q) (fun i => axis k i))
  ‖fderiv ℝ P p (unit4 0)‖ +
    (∑ k : Axis, ‖fderiv ℝ (Q k) p (unit4 k.succ)‖) + 2 * ‖P p‖ * L

private abbrev WaveCoefficients := (Axis → Axis → ℝ) × ℝ × (Axis → ℝ)

private def wavePairOf (w : WaveCoefficients) : Form := wavePair (Matrix.of w.1)

private def waveFluxForm (k : Axis) (w : WaveCoefficients) : Form :=
  (wavePairOf w).bilinearComp (ContinuousLinearMap.id ℝ State)
    (waveSymbol (Matrix.of w.1) w.2.1 w.2.2 (fun i => axis k i))

private theorem wavePairOf_contDiff : ContDiff ℝ 1 wavePairOf := by
  have hEntry (i j : Axis) : ContDiff ℝ 1 (fun w : WaveCoefficients => w.1 i j) := by
    exact (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Axis → ℝ) i).comp contDiff_fst)
  unfold wavePairOf wavePair
  exact (contDiff_const.add (ContDiff.sum fun i _ =>
    ContDiff.sum fun j _ => (hEntry i j).smul contDiff_const)).add contDiff_const

private theorem waveFluxForm_contDiff (k : Axis) : ContDiff ℝ 1 (waveFluxForm k) := by
  let n : Axis → ℝ := fun i => axis k i
  have hEntry (i j : Axis) : ContDiff ℝ 1 (fun w : WaveCoefficients => w.1 i j) := by
    exact (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Axis → ℝ) i).comp contDiff_fst)
  have hV (i : Axis) : ContDiff ℝ 1 (fun w : WaveCoefficients => w.2.2 i) :=
    (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)
  have hN : ContDiff ℝ 1 (fun w : WaveCoefficients => w.2.1) := contDiff_fst.comp contDiff_snd
  have hA : ContDiff ℝ 1 (fun w : WaveCoefficients => waveSymbol (Matrix.of w.1) w.2.1 w.2.2 n) := by
    unfold waveSymbol waveMix dotProduct
    exact ((ContDiff.sum fun i _ => contDiff_const.mul (hV i)).neg.smul contDiff_const).sub
      (hN.smul ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        (contDiff_const.mul (hEntry i j)).smul contDiff_const).add contDiff_const))
  rw [← contDiffOn_univ]
  apply form_contDiffOn_of_entries
  intro i j
  exact ((wavePairOf_contDiff.clm_apply contDiff_const).clm_apply
    (hA.clm_apply contDiff_const)).contDiffOn

set_option maxHeartbeats 4400000 in
private theorem waveForm_derivatives_bound (R : ℝ) (f : WaveCoefficients → Form)
    (hf : ContDiff ℝ 1 f) :
    ∃ C ≥ 0, ∀ z : WaveCoefficients, ‖z‖ ≤ R →
      ∀ v : WaveCoefficients, ‖fderiv ℝ f z v‖ ≤ C * ‖v‖ := by
  let K := Metric.closedBall (0 : WaveCoefficients) R ×ˢ Metric.closedBall (0 : WaveCoefficients) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hF : Continuous (fun q : WaveCoefficients × WaveCoefficients => fderiv ℝ f q.1 q.2) :=
    ((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    ((@continuous_norm Form _).comp hF).continuousOn
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B,hB,fun z hz v => ?_⟩
  by_cases hv : v = 0
  · rw [hv,map_zero,@norm_zero Form _,norm_zero,mul_zero]
  have hv₀ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hNorm : ‖u‖ = 1 := by simp [u,norm_smul,inv_mul_cancel₀ hv₀.ne']
  have hb : ‖fderiv ℝ f z u‖ ≤ B := by
    have hz' : z ∈ Metric.closedBall (0 : WaveCoefficients) R := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have hu' : u ∈ Metric.closedBall (0 : WaveCoefficients) 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hNorm.le
    have hb' := hC (z,u) ⟨hz',hu'⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb').trans (le_max_left C 0))
  have he : v = ‖v‖ • u := by simp [u,smul_smul,mul_inv_cancel₀ hv₀.ne']
  calc
    _ = ‖‖v‖ • fderiv ℝ f z u‖ := by congr 1; rw [← map_smul,← he]
    _ ≤ _ := by
      rw [mul_comm B]
      have h : ‖‖v‖ • fderiv ℝ f z u‖ ≤ ‖‖v‖‖ * ‖fderiv ℝ f z u‖ :=
        ContinuousLinearMap.opNorm_smul_le (‖v‖ : ℝ) (fderiv ℝ f z u)
      rw [Real.norm_of_nonneg hv₀.le] at h
      exact h.trans (mul_le_mul_of_nonneg_left hb hv₀.le)

/-- Uniform bounds on the inverse spatial block, lapse, shift and their
coordinate derivatives bound the coefficient contribution to bulk energy
on every exterior ball. -/
theorem exists_admWaveCoefficientRate_le (R : ℝ) :
    ∃ A ≥ 0, ∀ {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {p : Four},
      let w (q : Four) : WaveCoefficients := (fun i j => (h q)⁻¹ i j,N q,V q)
      DifferentiableAt ℝ w p → ‖w p‖ ≤ R →
      ∀ {D L : ℝ}, 0 ≤ D → 0 ≤ L → (∀ i, ‖fderiv ℝ w p (unit4 i)‖ ≤ D) →
      admWaveCoefficientRate h N V L p ≤ A * (D + L) := by
  obtain ⟨A,hA,hP⟩ := waveForm_derivatives_bound R wavePairOf wavePairOf_contDiff
  choose B hB hQ using fun k => waveForm_derivatives_bound R (waveFluxForm k) (waveFluxForm_contDiff k)
  let K := Metric.closedBall (0 : WaveCoefficients) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hVal : Continuous (fun z => ‖wavePairOf z‖) :=
    (@continuous_norm Form _).comp wavePairOf_contDiff.continuous
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hVal.continuousOn
  let A₁ := A + ∑ k, B k
  let A₂ := 2 * max C 0
  have hA₁ : 0 ≤ A₁ := add_nonneg hA (Finset.sum_nonneg fun k _ => hB k)
  refine ⟨max A₁ A₂,hA₁.trans (le_max_left _ _),?_⟩
  intro h N V p w hw hR D L hD hL hwD
  have hwp : w p ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hR
  have hC' : 2 * ‖wavePairOf (w p)‖ ≤ A₂ :=
    mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC _ hwp).trans (le_max_left C 0))) (by norm_num)
  have hDcomp {f : WaveCoefficients → Form} (hf : DifferentiableAt ℝ f (w p)) (i : Index)
      {A : ℝ} (hA : 0 ≤ A) (hb : ∀ v, ‖fderiv ℝ f (w p) v‖ ≤ A * ‖v‖) :
      ‖fderiv ℝ (f ∘ w) p (unit4 i)‖ ≤ A * D := by
    rw [fderiv_comp (G := Form) p hf hw, ContinuousLinearMap.comp_apply]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (hwD i) hA)
  calc
    admWaveCoefficientRate h N V L p ≤ A₁ * D + A₂ * L := by
      unfold admWaveCoefficientRate A₁
      rw [add_mul, Finset.sum_mul]
      exact add_le_add (add_le_add
        (hDcomp (wavePairOf_contDiff.differentiable one_ne_zero _) 0 hA (hP _ hR))
        (Finset.sum_le_sum fun k _ =>
          hDcomp ((waveFluxForm_contDiff k).differentiable one_ne_zero _) k.succ
            (hB k) (hQ k _ hR))) (mul_le_mul_of_nonneg_right hC' hL)
    _ ≤ max A₁ A₂ * (D + L) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hD)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)

/-- A signed bulk bound with a constant fixed before the spatial ball is
chosen, given uniform coefficient and coercivity bounds. -/
theorem admWaveSystem_bulk_of_bounds {ι : Type*} [Fintype ι] {O K : Set Four}
    (hO : IsOpen O) (hKO : K ⊆ O)
    {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ι → ADMFirstOrderState}
    (hh : ∀ p ∈ O, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O)
    (hN : ContDiffOn ℝ 1 N O) (hV : ∀ i, ContDiffOn ℝ 1 (fun p => V p i) O)
    (hU : ∀ i, DifferentiableOn ℝ (fun q => U q i) O) {L : ℝ} (_hL : 0 ≤ L)
    (hR : ∀ p ∈ K, ∀ i, ‖fderiv ℝ (fun q => U q i) p (unit4 0) +
      ∑ k : Axis, admWaveSymbol (h p) (N p) (V p) (fun j => axis k j)
        (fderiv ℝ (fun q => U q i) p (unit4 k.succ))‖ ≤ L * ‖U p‖)
    {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hM : ∀ p ∈ K, admWaveCoefficientRate h N V L p ≤ m)
    (hLow : ∀ p ∈ K, a * (∑ i, ‖U p i‖ ^ 2) ≤ admWaveSystemEnergy (h p) (U p)) :
    let E : Function4 := fun p => admWaveSystemEnergy (h p) (U p)
    let F (k : Axis) : Function4 := fun p => admWaveSystemFlux (h p) (N p) (V p) (U p) k
    ∀ p ∈ K,
      |d4 E 0 p + ∑ k, d4 (F k) k.succ p| ≤ (Fintype.card ι : ℝ) * m / a * E p := by
  intro E F
  let P (p : Four) := wavePair (h p)⁻¹
  let A (k : Axis) (p : Four) := waveSymbol (h p)⁻¹ (N p) (V p) (fun i => axis k i)
  let Q (k : Axis) (p : Four) := (P p).bilinearComp (ContinuousLinearMap.id ℝ State) (A k p)
  have hP : ContDiffOn ℝ 1 P O := wavePair_contDiffOn hB
  have hA (k : Axis) : ContDiffOn ℝ 1 (A k) O := waveSymbol_contDiffOn hB hN hV _
  have hQ (k : Axis) : ContDiffOn ℝ 1 (Q k) O := form_contDiffOn_of_entries fun i j => by
    change ContDiffOn ℝ 1 (fun p => P p (stateUnit i) (A k p (stateUnit j))) O
    exact (hP.clm_apply contDiffOn_const).clm_apply ((hA k).clm_apply contDiffOn_const)
  have hForm (k : Axis) (p : Four) (u : State) :
      Q k p u u = admWaveFlux (h p) (N p) (V p) u k := by
    simp only [Q, A, P, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
      waveSymbol_apply, wavePair_apply, admWaveFlux]
  let B := admWaveCoefficientRate h N V L
  intro p hp
  have hpo := hKO hp
  have hn := hO.mem_nhds hpo
  have hUd (i : ι) := (hU i p hpo).differentiableAt hn
  have hPD := ((hP.contDiffAt hn).differentiableAt one_ne_zero)
  have hQD (k : Axis) := ((hQ k).contDiffAt hn).differentiableAt one_ne_zero
  let U' (i : ι) := U p i
  let Z (i : ι) := fderiv ℝ (fun q => U q i) p (unit4 0) +
    ∑ k : Axis, admWaveSymbol (h p) (N p) (V p) (fun i => axis k i)
      (fderiv ℝ (fun q => U q i) p (unit4 k.succ))
  let R (i : ι) : ℝ := (fderiv ℝ P p (unit4 0)) (U' i) (U' i) +
    (∑ k : Axis, (fderiv ℝ (Q k) p (unit4 k.succ)) (U' i) (U' i)) + 2 * P p (U' i) (Z i)
  have hPi (i : ι) : ‖U' i‖ ≤ ‖U p‖ := norm_le_pi_norm (U p) i
  have hsq (i : ι) : ‖U' i‖ ^ 2 ≤ ‖U p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hPi i) _
  have hR' (i : ι) : |R i| ≤ m * ‖U p‖ ^ 2 := by
    have he (D : Form) : |D (U' i) (U' i)| ≤ ‖D‖ * ‖U p‖ ^ 2 :=
      (form_abs_le D ..).trans (by
        rw [mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_left (hsq i) (@norm_nonneg Form _ D))
    have hf : |2 * P p (U' i) (Z i)| ≤ 2 * ‖P p‖ * L * ‖U p‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * (‖P p‖ * ‖U' i‖ * ‖Z i‖) := by gcongr; exact form_abs_le _ _ _
        _ ≤ 2 * (‖P p‖ * ‖U p‖ * (L * ‖U p‖)) := by
          gcongr
          · exact hPi i
          · exact hR p hp i
        _ = _ := by ring
    calc
      |R i| ≤ |(fderiv ℝ P p (unit4 0)) (U' i) (U' i)| +
          (∑ k : Axis, |(fderiv ℝ (Q k) p (unit4 k.succ)) (U' i) (U' i)|) +
          |2 * P p (U' i) (Z i)| := (abs_add_le _ _).trans
            (add_le_add_left ((abs_add_le _ _).trans
              (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)) _)
      _ ≤ B p * ‖U p‖ ^ 2 := by
        change _ ≤ (‖fderiv ℝ P p (unit4 0)‖ +
          (∑ k : Axis, ‖fderiv ℝ (Q k) p (unit4 k.succ)‖) + 2 * ‖P p‖ * L) * _
        simp only [add_mul, Finset.sum_mul]
        exact add_le_add (add_le_add (he _) (Finset.sum_le_sum fun k _ => he _)) hf
      _ ≤ m * ‖U p‖ ^ 2 := mul_le_mul_of_nonneg_right
        (hM p hp) (sq_nonneg _)
  have hFdiff (k : Axis) (i : ι) :
      DifferentiableAt ℝ (fun q => admWaveFlux (h q) (N q) (V q) (U q i) k) p := by
    simp_rw [← hForm]
    exact (hQD k).clm_apply (hUd i) |>.clm_apply (hUd i)
  have hEdi (i : ι) : DifferentiableAt ℝ (fun q => admWaveEnergyPair (h q) (U q i) (U q i)) p := by
    simp_rw [← wavePair_apply]
    exact (hPD.clm_apply (hUd i)).clm_apply (hUd i)
  have hBal : d4 E 0 p + ∑ k, d4 (F k) k.succ p = ∑ i, R i := by
    have hLocal (i : ι) := admWave_local_balance (hh p hpo)
      (fun j k => ((hB j k).contDiffAt hn).differentiableAt one_ne_zero)
      ((hN.contDiffAt hn).differentiableAt one_ne_zero)
      (fun j => ((hV j).contDiffAt hn).differentiableAt one_ne_zero) (hUd i)
    have hLocal' (i : ι) : d4 (fun q => admWaveEnergyPair (h q) (U q i) (U q i)) 0 p +
        ∑ k, d4 (fun q => admWaveFlux (h q) (N q) (V q) (U q i) k) k.succ p = R i := by
      simpa only [R, P, U', Z, ← hForm, ← wavePair_apply, d4_fixed_form hPD,
        d4_fixed_form (hQD _)] using hLocal i
    unfold E F admWaveSystemEnergy admWaveSystemFlux
    rw [d4_sum _ (fun i _ => hEdi i)]
    simp_rw [d4_sum _ (fun i _ => hFdiff _ i)]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hLocal' i
  have hNorm : ‖U p‖ ^ 2 ≤ ∑ i, ‖U p i‖ ^ 2 := by
    have hle : ‖U p‖ ≤ Real.sqrt (∑ i, ‖U p i‖ ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      rw [← Real.sqrt_sq (norm_nonneg (U p i))]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (‖U p j‖)) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle _).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (‖U p i‖)))
  rw [hBal]
  calc
    |∑ i, R i| ≤ ∑ i, |R i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, m * ‖U p‖ ^ 2 := Finset.sum_le_sum fun i _ => hR' i
    _ = (Fintype.card ι : ℝ) * m * ‖U p‖ ^ 2 := by simp [mul_assoc]
    _ ≤ (Fintype.card ι : ℝ) * m / a * E p := by
      have hl := (mul_le_mul_of_nonneg_left hNorm ha.le).trans (hLow p hp)
      have hdiv : ‖U p‖ ^ 2 ≤ E p / a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hl)
      calc
        _ ≤ (Fintype.card ι : ℝ) * m * (E p / a) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = _ := by ring


/-- The signed bulk divergence is bounded by the energy of a finite
system when its actual first-order right side is bounded by the state
on a compact patch. The coefficient bound is uniform across the family. -/
theorem admWaveSystem_bulk_on_compact {ι : Type*} [Fintype ι] {O K : Set Four}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ι → ADMFirstOrderState}
    (hh : ∀ p ∈ O, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O)
    (hN : ContDiffOn ℝ 1 N O) (hV : ∀ i, ContDiffOn ℝ 1 (fun p => V p i) O)
    (hU : ∀ i, DifferentiableOn ℝ (fun q => U q i) O) {L : ℝ} (_hL : 0 ≤ L)
    (hR : ∀ p ∈ K, ∀ i, ‖fderiv ℝ (fun q => U q i) p (unit4 0) +
      ∑ k : Axis, admWaveSymbol (h p) (N p) (V p) (fun j => axis k j)
        (fderiv ℝ (fun q => U q i) p (unit4 k.succ))‖ ≤ L * ‖U p‖) :
    let E : Function4 := fun p => admWaveSystemEnergy (h p) (U p)
    let F (k : Axis) : Function4 := fun p => admWaveSystemFlux (h p) (N p) (V p) (U p) k
    ∃ C ≥ 0, ∀ p ∈ K,
      |d4 E 0 p + ∑ k, d4 (F k) k.succ p| ≤ C * E p := by
  intro E F
  let P (p : Four) := wavePair (h p)⁻¹
  let A (k : Axis) (p : Four) := waveSymbol (h p)⁻¹ (N p) (V p) (fun i => axis k i)
  let Q (k : Axis) (p : Four) := (P p).bilinearComp (ContinuousLinearMap.id ℝ State) (A k p)
  have hP : ContDiffOn ℝ 1 P O := wavePair_contDiffOn hB
  have hA (k : Axis) : ContDiffOn ℝ 1 (A k) O := waveSymbol_contDiffOn hB hN hV _
  have hQ (k : Axis) : ContDiffOn ℝ 1 (Q k) O := form_contDiffOn_of_entries fun i j => by
    change ContDiffOn ℝ 1 (fun p => P p (stateUnit i) (A k p (stateUnit j))) O
    exact (hP.clm_apply contDiffOn_const).clm_apply ((hA k).clm_apply contDiffOn_const)
  let B (p : Four) : ℝ := ‖fderiv ℝ P p (unit4 0)‖ +
    (∑ k : Axis, ‖fderiv ℝ (Q k) p (unit4 k.succ)‖) + 2 * ‖P p‖ * L
  have hBc : ContinuousOn B O := by
    have hDP : ContinuousOn (fun p => fderiv ℝ P p (unit4 0)) O :=
      ((hP.fderiv_of_isOpen (m := 0) hO (by norm_num)).continuousOn.clm_apply continuousOn_const)
    have hDQ (k : Axis) : ContinuousOn (fun p => fderiv ℝ (Q k) p (unit4 k.succ)) O :=
      ((hQ k).fderiv_of_isOpen (m := 0) hO (by norm_num)).continuousOn.clm_apply continuousOn_const
    exact ((hDP.norm (E := Form)).add (continuousOn_finsetSum Finset.univ fun k _ =>
        (hDQ k).norm (E := Form))).add
      ((continuousOn_const.mul (hP.continuousOn.norm (E := Form))).mul continuousOn_const)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hBc.mono hKO)
  obtain ⟨a,ha,hLow⟩ := admWaveSystemEnergy_coercive_on_compact (ι := ι) hK h
    (fun p hp => hh p (hKO hp)) (fun i j => (hB i j).continuousOn.mono hKO)
  let m := max 0 M
  have hm : 0 ≤ m := le_max_left _ _
  have hBound (p : Four) (hp : p ∈ K) : admWaveCoefficientRate h N V L p ≤ m := by
    change B p ≤ m
    exact (le_abs_self _).trans ((Real.norm_eq_abs (B p) ▸ hM p hp).trans (le_max_right _ _))
  exact ⟨(Fintype.card ι : ℝ) * m / a, by positivity,
    admWaveSystem_bulk_of_bounds hO hKO hh hB hN hV hU _hL hR ha hm hBound
      (fun p hp => hLow p hp (U p))⟩


/-- The energy and each coordinate flux are continuously differentiable
on the open coefficient patch. -/
theorem admWaveSystem_energy_flux_smooth {ι : Type*} [Fintype ι] {O : Set Four}
    {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ι → ADMFirstOrderState}
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O)
    (hN : ContDiffOn ℝ 1 N O) (hV : ∀ i, ContDiffOn ℝ 1 (fun p => V p i) O)
    (hU : ∀ i, ContDiffOn ℝ 1 (fun p => U p i) O) :
    ContDiffOn ℝ 1 (fun p => admWaveSystemEnergy (h p) (U p)) O ∧
      ∀ k, ContDiffOn ℝ 1 (fun p => admWaveSystemFlux (h p) (N p) (V p) (U p) k) O := by
  have hP := wavePair_contDiffOn hB
  constructor
  · unfold admWaveSystemEnergy
    simp_rw [← wavePair_apply]
    exact ContDiffOn.sum fun i _ => (hP.clm_apply (hU i)).clm_apply (hU i)
  · intro k
    unfold admWaveSystemFlux admWaveFlux
    simp_rw [← wavePair_apply, ← waveSymbol_apply]
    have hA := waveSymbol_contDiffOn hB hN hV (fun j => axis k j)
    exact ContDiffOn.sum fun i _ => (hP.clm_apply (hU i)).clm_apply (hA.clm_apply (hU i))

/-- A uniform Euclidean flux speed exists on every compact ADM patch.
The same speed works for all finite families of wave states. -/
theorem admWaveSystem_flux_on_compact {ι : Type*} [Fintype ι] {K : Set Four}
    (hK : IsCompact K) {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    (hh : ∀ p ∈ K, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) K)
    (hN : ContDiffOn ℝ 1 N K) (hV : ∀ i, ContDiffOn ℝ 1 (fun p => V p i) K) :
    ∃ L > 0, ∀ p ∈ K, ∀ U : ι → ADMFirstOrderState, ∀ v : Space3,
      |∑ k, ⟪v, axis k⟫_ℝ * admWaveSystemFlux (h p) (N p) (V p) U k| ≤
        L * ‖v‖ * admWaveSystemEnergy (h p) U := by
  let P (p : Four) := wavePair (h p)⁻¹
  let A (k : Axis) (p : Four) := waveSymbol (h p)⁻¹ (N p) (V p) (fun i => axis k i)
  let Q (k : Axis) (p : Four) := (P p).bilinearComp (ContinuousLinearMap.id ℝ State) (A k p)
  have hP : ContDiffOn ℝ 1 P K := wavePair_contDiffOn hB
  have hA (k : Axis) : ContDiffOn ℝ 1 (A k) K := waveSymbol_contDiffOn hB hN hV _
  have hQ (k : Axis) : ContDiffOn ℝ 1 (Q k) K := form_contDiffOn_of_entries fun i j =>
    (hP.clm_apply contDiffOn_const).clm_apply ((hA k).clm_apply contDiffOn_const)
  have hForm (p : Four) (k : Axis) (u : State) :
      Q k p u u = admWaveFlux (h p) (N p) (V p) u k := by
    simp only [Q, A, P, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
      waveSymbol_apply, wavePair_apply, admWaveFlux]
  let D (p : Four) := ∑ k : Axis, ‖Q k p‖
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_finsetSum Finset.univ fun k _ => (hQ k).continuousOn.norm (E := Form) :
      ContinuousOn D K)
  obtain ⟨a,ha,hLow⟩ := admWaveSystemEnergy_coercive_on_compact (ι := ι) hK h hh
    (fun i j => (hB i j).continuousOn)
  let L := (|M|+1)/a
  refine ⟨L,by dsimp [L]; positivity,fun p hp U v => ?_⟩
  let S : ℝ := ∑ i, ‖U i‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQi (k : Axis) : |admWaveSystemFlux (h p) (N p) (V p) U k| ≤ ‖Q k p‖ * S := by
    unfold admWaveSystemFlux
    simp_rw [← hForm]
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa only [pow_two, mul_assoc] using (form_abs_le (Q k p) (U i) (U i))
  have hD : D p ≤ |M|+1 := by
    have h := hM p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg (Q k p))] at h
    linarith [le_abs_self M]
  have hAxis (k : Axis) : |⟪v, axis k⟫_ℝ| ≤ ‖v‖ := by
    simpa [axis, PiLp.norm_single] using abs_real_inner_le_norm v (axis k)
  calc
    _ ≤ ∑ k, |⟪v, axis k⟫_ℝ * admWaveSystemFlux (h p) (N p) (V p) U k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ‖v‖ * (‖Q k p‖ * S) := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (hAxis k) (hQi k) (abs_nonneg _) (norm_nonneg _)
    _ = D p * (‖v‖ * S) := by simp only [D, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (|M|+1) * (‖v‖ * S) := mul_le_mul_of_nonneg_right hD (mul_nonneg (norm_nonneg _) hS)
    _ = L * ‖v‖ * (a*S) := by dsimp [L]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hLow p hp U) (by dsimp [L]; positivity)

end QG.Scalar.Geometry
