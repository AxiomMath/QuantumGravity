import QG.Scalar.Measurements.Stations.Readout.StationQuadrature

/-! Exact outgoing covariance and central mean for the returned sharp writer. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationFlags
open QG.Scalar.Fields
open private stationReturnedSharp from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
variable {lab : Apparatus x} {N : ℕ} {k : Scale N} {T : OscFrame w k.Ports}
variable {R : Columns lab.equipment (RegisterIndex k)}
variable {I : Finset k.Ports} {key : Key k} {F : Unitary lab.H lab.H}
variable {G : ℝ → AxisIndex ↥I → Amp} {encode : Iso k.Message lab.equipment}

private theorem stationCovariance_weighted {H : Hilbert} {α : Type} [Fintype α]
    (q : α → H.E) (K : ℝ)
    (hQ : ∀ i j, (⟪q i,q j⟫_ℂ).re = if i = j then K else 0)
    (a b : α → ℝ) :
    (⟪∑ i, a i • q i, ∑ j, b j • q j⟫_ℂ).re = K * ∑ j, a j * b j := by
  simp only [sum_inner, inner_sum, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hQ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem stationSharp_letterCovariance (M : LetterMoments R encode)
    (v : k.Message.E) (hv : ‖v‖ = 1) :
    ∃ q : AxisIndex k.Ports → lab.equipment.E,
      (∀ i, Graph (M.quad i).operator (encode v) (q i)) ∧
      (∀ i, ⟪encode v,q i⟫_ℂ = 0) ∧
      ∀ i j, (⟪q i,q j⟫_ℂ).re = if i = j then 2*(k.level : ℝ)+1 else 0 := by
  obtain ⟨p,q,hGraph,hCent,hCov⟩ := M.common v v
  have hPQ : p = q := funext fun i => QG.Spectral.graphUnique (hGraph i).1 (hGraph i).2
  subst p
  refine ⟨q, fun i => (hGraph i).2, hCent, fun i j => ?_⟩
  have he : ⟪v,v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow]
  have h := congrArg Complex.re (hCov i j)
  have hRe : (⟪q i,q j⟫_ℂ).re = (⟪q j,q i⟫_ℂ).re := by
    rw [← inner_conj_symm (q j) (q i), Complex.conj_re]
  have hLeft (z u : ℂ) : ((z+u)/2).re = (z.re+u.re)/2 := by norm_num [Complex.div_re]
  rw [hLeft, ← hRe, show (_ + _) / (2 : ℝ) = (⟪q i,q j⟫_ℂ).re by ring, he] at h
  by_cases hij : i = j <;> simpa [hij, Complex.add_re, Complex.mul_re] using h

/-- The actual encoded equipment input lies in a finite sum of its
original number columns with the original flag values and multiplicity. -/
theorem stationWriter_finiteColumns {C₅ : Encoder} {Slot : Type} [Fintype Slot]
    (S : StationBatteryData (Fin k.s) Slot) (E : Code k C₅) {L : ℝ} (hL : 0 < L)
    (v : k.Message.E) :
    let R := stationBatteryColumns (ι := k.Ports) x S (stationWriterFlagKey k) hL
    stationEncodedIsometry S E v = ∑ b : k.Codewords × StationLetterIndex k.Ports,
      (⟪ket b.1,E.encode v⟫_ℂ * (stationLetterWeight k.level b.1 b.2 : ℂ)) •
        R.V (stationLetterNumber k.level b.2, fun _ => true) (stationLetterSlotKet S.nominal) := by
  have hK (r : StationLetterIndex k.Ports) :
      (stationBatteryColumns (ι := k.Ports) x S (stationWriterFlagKey k) hL).V
        (stationLetterNumber k.level r, fun _ => true) (stationLetterSlotKet S.nominal) =
      stationLetterKet (Key := Key k) S.nominal k.level r :=
    stationEquipmentColumns_ket (stationLetterNumber k.level r, fun _ => true) S.nominal
  dsimp only
  rw [stationEncodedIsometry_apply, Fintype.sum_prod_type]
  simp only [stationLetterWord, Finset.smul_sum, smul_smul]
  simp_rw [hK]
  congr 1
  funext b
  congr 1
  ext r
  simp only [Finset.mem_univ]

def stationSharpCovariance (k : Scale N) (g : AxisIndex ↥I → Amp) (f h : Amp) : ℝ :=
  2 * (pairAmp (stationReturnedResidual g f) (stationReturnedResidual g h)).re +
    (2*(k.level : ℝ)+1) * ∑ j, stationReturnedCoeff g f j * stationReturnedCoeff g h j

/-- Exact outgoing covariance on the literal returned sharp writer
input. The universal unit logical vector may be coherently encoded. -/
theorem stationReturnedWriterCovariance (w : Field x) (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (Q : Central (w := w) lab G) (M : LetterMoments R encode)
    (u : k.Message.E) (hu : ‖u‖ = 1) {β : Type} [Fintype β]
    (n : β → k.Ports → ℕ) (y : β → Key k → Bool) (v : β → R.rem.E) (d : β → ℂ)
    (heq : encode u = ∑ b, d b • R.V (n b,y b) (v b)) :
    ∃ z : AxisIndex (Fin Q.modes) → lab.H.E,
      (∀ i, Graph (Q.field i).operator
        (pullOp D.identify (unitaryOp F) (lab.split.pair x.o (encode u))) (z i)) ∧
      ∀ i j, (⟪z i,z j⟫_ℂ).re = stationSharpCovariance k (G 0) (Q.ambient i) (Q.ambient j) := by
  let e := encode u
  have he : ‖e‖ = 1 := (encode.norm_map u).trans hu
  have hei : ⟪e,e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he, RCLike.ofReal_one, one_pow]
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hS]; rfl)
  have hoi : ⟪x.o,x.o⟫_ℂ = 1 := by rw [ho]; exact S.vac_unit
  let r i := stationReturnedResidual (G 0) (Q.ambient i)
  let b i := stationReturnedCoeff (G 0) (Q.ambient i)
  have hAmp (i : AxisIndex (Fin Q.modes)) : Amplitude (Q.ambient i) := by
    rcases i with ⟨i,_|_⟩
    · exact (Q.symplectic.1 i).1
    · exact (Q.symplectic.1 i).2
  obtain ⟨p,hp,hpCent,hpCov⟩ := stationVacuumQuadratures w S hS r
    (fun i => (stationReturnedResidual_orthogonal (G 0) hG (hAmp i)).1)
  obtain ⟨q,hq,_,hqCov⟩ := stationSharp_letterCovariance M u hu
  let a (i : AxisIndex (Fin Q.modes)) : lab.equipment.E :=
    ∑ j : AxisIndex ↥I, b i j • q (j.1.val,j.2)
  have hA (i : AxisIndex (Fin Q.modes)) : a i =
      ∑ j : ↥I, (b i (j,false) • q (j.val,false) + b i (j,true) • q (j.val,true)) := by
    simp only [a, Fintype.sum_prod_type, Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  let z i := pullOp D.identify (unitaryOp F) (lab.split.pair (p i) e + lab.split.pair x.o (a i))
  refine ⟨z, fun i => ?_, fun i j => ?_⟩
  · dsimp only [z]
    rw [hA]
    exact stationReturnedQuadratureGraph w S hS D hF hG Q M n y v d he heq q hq i (hp i)
  · change (⟪stationReturnedSharp D F _, stationReturnedSharp D F _⟫_ℂ).re = _
    rw [(stationReturnedSharp D F).inner_map_map]
    have hCent (i : AxisIndex (Fin Q.modes)) : ⟪p i,x.o⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hpCent, map_zero]
    let port (s : AxisIndex ↥I) : AxisIndex k.Ports := (s.1.val,s.2)
    have hPort : Function.Injective port := by
      intro s t h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : AxisIndex k.Ports => p.2) h)
    have hC (s t : AxisIndex ↥I) :
        (⟪q (port s),q (port t)⟫_ℂ).re =
          @ite ℝ (s = t) (Classical.propDecidable _) (2*(k.level : ℝ)+1) 0 := by
      rw [hqCov]
      by_cases hs : s = t
      · subst t
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun e => hs (hPort e)), ite_eq_right hs]
    have hWeighted : (⟪a i,a j⟫_ℂ).re =
        (2*(k.level : ℝ)+1) * ∑ s, b i s * b j s :=
      stationCovariance_weighted (q ∘ port) _ hC (b i) (b j)
    simp only [inner_add_left, inner_add_right, lab.split.inner, hpCent, hCent, hei, hoi,
      mul_one, one_mul, zero_mul, zero_add, add_zero, Complex.add_re, hpCov, hWeighted,
      stationSharpCovariance, r, b]

/-- Uniform outgoing central mean of the actual sharp writer for the
physical quadratic coefficients. -/
theorem stationReturnedWriterMean (w : Field x) (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (Q : Central (w := w) lab G) (M : LetterMoments R encode)
    (u : k.Message.E) (hu : ‖u‖ = 1) {β : Type} [Fintype β]
    (n : β → k.Ports → ℕ) (y : β → Key k → Bool) (v : β → R.rem.E) (d : β → ℂ)
    (heq : encode u = ∑ b, d b • R.V (n b,y b) (v b)) :
    Q.mean (pullOp D.identify (unitaryOp F) (lab.split.pair x.o (encode u)))
      (∑ i, ∑ j, Q.coefficient i j * stationSharpCovariance k (G 0) (Q.ambient i) (Q.ambient j)) := by
  obtain ⟨z,hz,hCov⟩ := stationReturnedWriterCovariance w S hS D hF hG Q M u hu n y v d heq
  exact ⟨z,hz,by simp only [hCov]⟩

end QG.Scalar.Measurements.Stations
