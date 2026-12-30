import QG.Scalar.Measurements.Stations.Readout.StationSharpMean

/-! The covariance recurrence for strong derivative vectors and the
unused equipment quadratures. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {H : Hilbert} {ι : Type}

/-- The field derivative, field covariance, and equipment moments still
available at a prefix of the physical exchange list. -/
structure StationPrefixMoments (orbit : Amp → ℝ → Op H) (B : AxisIndex ι → Op H)
    (unused : Set ι) (v : H.E) (C : Amp → Amp → ℝ) (d : ℝ) where
  field : Amp → H.E
  derivative : ∀ f, Amplitude f → HasDerivAt (fun t => orbit f t v) (Complex.I • field f) 0
  centered : ∀ f, Amplitude f → ⟪v,field f⟫_ℂ = 0
  covariance : ∀ f h, Amplitude f → Amplitude h → (⟪field f,field h⟫_ℂ).re = C f h
  equipmentCentered : ∀ j, j.1 ∈ unused → ⟪v,B j v⟫_ℂ = 0
  cross : ∀ f j, Amplitude f → j.1 ∈ unused → (⟪field f,B j v⟫_ℂ).re = 0
  equipmentCovariance : ∀ j l, j.1 ∈ unused → l.1 ∈ unused →
    (⟪B j v,B l v⟫_ℂ).re = if j = l then d else 0

def stationPrefixCovariance (d : ℝ) {I : Finset ι} (g : AxisIndex ↥I → Amp)
    (C : Amp → Amp → ℝ) (f h : Amp) : ℝ :=
  C (stationReturnedResidual g f) (stationReturnedResidual g h) +
    d * ∑ j, stationReturnedCoeff g f j * stationReturnedCoeff g h j

private theorem stationPrefix_realInner_sum_left {α : Type} [Fintype α]
    (z : α → H.E) (a : α → ℝ) (u : H.E) :
    (⟪∑ j, a j • z j,u⟫_ℂ).re = ∑ j, a j * (⟪z j,u⟫_ℂ).re := by
  simp only [sum_inner, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem stationPrefix_realInner_sum_right {α : Type} [Fintype α]
    (z : α → H.E) (a : α → ℝ) (u : H.E) :
    (⟪u,∑ j, a j • z j⟫_ℂ).re = ∑ j, a j * (⟪u,z j⟫_ℂ).re := by
  simp only [inner_sum, ← Complex.coe_smul, inner_smul_right, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem stationPrefix_realInner_comm (u v : H.E) :
    (⟪u,v⟫_ℂ).re = (⟪v,u⟫_ℂ).re := by
  rw [← inner_conj_symm v u, Complex.conj_re]

private def stationPrefixPort {I : Finset ι} (j : AxisIndex ↥I) : AxisIndex ι :=
  (j.1.val,j.2)

private theorem stationPrefixPort_injective {I : Finset ι} :
    Function.Injective (stationPrefixPort (I := I)) := by
  intro j l h
  have h₂ := @congrArg (AxisIndex ι) Bool _ _ Prod.snd h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) h₂

/-- Once the returned derivative has been transported, this identity
propagates all moments, with the same unused equipment operators. -/
def stationPrefixMoments_step
    {orbit : Amp → ℝ → Op H} {B : AxisIndex ι → Op H}
    {unused : Set ι} {v : H.E} {C : Amp → Amp → ℝ} {d : ℝ}
    (M : StationPrefixMoments orbit B unused v C d)
    {I : Finset ι} (g : AxisIndex ↥I → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (hI : (↑I : Set ι) ⊆ unused) (U : Unitary H H)
    (deriv : ∀ f, Amplitude f →
      HasDerivAt (fun t => orbit f t (U v))
        (Complex.I • U (M.field (stationReturnedResidual g f) +
          ∑ j : AxisIndex ↥I, stationReturnedCoeff g f j • B (j.1.val,j.2) v)) 0)
    (comm : ∀ j : AxisIndex ι, j.1 ∈ unused \ (↑I : Set ι) →
      Commute (unitaryOp U) (B j)) :
    StationPrefixMoments orbit B (unused \ (↑I : Set ι)) (U v)
      (stationPrefixCovariance d g C) d := by
  let r := stationReturnedResidual g
  let b := stationReturnedCoeff g
  let q (j : AxisIndex ↥I) := B (stationPrefixPort j) v
  let e (f : Amp) := ∑ j, b f j • q j
  have hr {f : Amp} (hf : Amplitude f) : Amplitude (r f) :=
    (stationReturnedResidual_orthogonal g hg hf).1
  have hq (j : AxisIndex ↥I) : j.1.val ∈ unused := hI j.1.property
  have hOff (j : AxisIndex ι) (hj : j.1 ∈ unused \ (↑I : Set ι)) :
      B j (U v) = U (B j v) := (DFunLike.congr_fun (comm j hj).eq v).symm
  have hc (f : Amp) : ⟪v,e f⟫_ℂ = 0 := by
    have hz (j : AxisIndex ↥I) : ⟪v,q j⟫_ℂ = 0 :=
      M.equipmentCentered (stationPrefixPort j) (hq j)
    simp only [e, inner_sum, ← Complex.coe_smul, inner_smul_right, hz, mul_zero, Finset.sum_const_zero]
  have hx (f h : Amp) (hf : Amplitude f) : (⟪M.field (r f),e h⟫_ℂ).re = 0 := by
    rw [show e h = ∑ j, b h j • q j from rfl, stationPrefix_realInner_sum_right]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (⟪M.field (r f),q j⟫_ℂ).re = 0 from M.cross _ _ (hr hf) (hq j), mul_zero]
  have he (f h : Amp) : (⟪e f,e h⟫_ℂ).re = d * ∑ j, b f j * b h j := by
    rw [show e f = ∑ j, b f j • q j from rfl, stationPrefix_realInner_sum_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show e h = ∑ j, b h j • q j from rfl, stationPrefix_realInner_sum_right]
    have hDelta (l : AxisIndex ↥I) : (⟪q j,q l⟫_ℂ).re = if j = l then d else 0 := by
      rw [show (⟪q j,q l⟫_ℂ).re =
        if stationPrefixPort j = stationPrefixPort l then d else 0 from
          M.equipmentCovariance _ _ (hq j) (hq l)]
      simp only [stationPrefixPort_injective.eq_iff]
    simp only [hDelta, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  refine ⟨fun f => U (M.field (r f) + e f), deriv, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rw [U.inner_map_map, inner_add_right, M.centered _ (hr hf), hc, add_zero]
  · intro f h hf hh
    rw [U.inner_map_map, inner_add_left, inner_add_right, inner_add_right, Complex.add_re,
      Complex.add_re, Complex.add_re, M.covariance _ _ (hr hf) (hr hh), hx f h hf,
      stationPrefix_realInner_comm (e f) (M.field (r h)), hx h f hh, he]
    simp only [stationPrefixCovariance, r, b, add_zero, zero_add]
  · intro j hj
    rw [hOff j hj, U.inner_map_map]
    exact M.equipmentCentered j hj.1
  · intro f j hf hj
    rw [hOff j hj, U.inner_map_map, inner_add_left, Complex.add_re,
      M.cross _ _ (hr hf) hj.1, zero_add, show e f = ∑ l, b f l • q l from rfl, stationPrefix_realInner_sum_left]
    exact Finset.sum_eq_zero fun l _ => by
      have hne : stationPrefixPort l ≠ j := by
        intro he
        have he' : l.1.val = j.1 := congrArg Prod.fst he
        exact hj.2 (he' ▸ l.1.property)
      rw [show (⟪q l,B j v⟫_ℂ).re = _ from M.equipmentCovariance _ _ (hq l) hj.1,
        ite_eq_right hne, mul_zero]
  · intro j l hj hl
    rw [hOff j hj, hOff l hl, U.inner_map_map]
    exact M.equipmentCovariance j l hj.1 hl.1

end QG.Scalar.Measurements.Stations
