import QG.Scalar.Laboratory.Communication.Offers.ScaledSpares
import QG.Scalar.Laboratory.Communication.Offers.AlignedReset

/-! The original algebraic pilot shift and the aligned ordinary vacuum
columns intertwine positive Fock dilation. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledReset

open ScalarModel Boson Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means pilotShift)
open ScaledLadders ScaledSpares AlignedReset
open private rescale from QG.Scalar.Laboratory.Communication.Controllers.SpareDilation
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {L : ℝ} {m r : ℕ}
  {O : Ordinary A}

theorem pilotShift_scaling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : 0 < L) (hp : A'.p = dilate L ∘ A.p) (y : Means ι) (v : x.H.E) :
    pilotShift A' y (S.scaling L v) = S.scaling L (pilotShift A y v) := by
  let f : Amp := ∑ i, (-y i (-1)) • A.p i
  have hValid (I : Finset ι) : Amplitude (∑ i ∈ I, (-y i (-1)) • A.p i) := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using zero_amplitude
    | @insert i I hi hI =>
      rw [Finset.sum_insert hi]
      exact amplitude_add (amplitude_smul ((-y i (-1) : ℝ) : ℂ) (A.skew.1 i).2) hI
  have hf : Amplitude f := hValid Finset.univ
  have hLabel : dilate L f = ∑ i, (-y i (-1)) • A'.p i := by
    change rescale L (∑ i, (-y i (-1)) • A.p i) = _
    rw [map_sum]
    simp only [hp, Function.comp_apply, ← Complex.coe_smul]
    apply Finset.sum_congr rfl
    intro i _
    exact dilate_smul_amp L _ _
  unfold pilotShift
  rw [hF]
  change S.displacement (∑ i, (-y i (-1)) • A'.p i) (S.scaling L v) =
    S.scaling L (S.displacement f v)
  rw [S.scaling_displacement hL hf, hLabel]

omit [Fintype ι] in
/-- The same enumeration gives exactly the dilated ordinary reset,
including the padded zero columns. -/
theorem ordinaryReset_vec_scaling
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)
    (F : Canonical.Spares.Frame O m) (e : ℕ ≃ Occupations ι m r) (i : ℕ) :
    (ordinaryReset (spareFrame a S b hx hL hq hp F) e).vec i =
      S.scaling L ((ordinaryReset F e).vec i) := by
  have hVac : S.vac = x.o := calc
    S.vac = (S.fock c.hbar).o := rfl
    _ = x.F.o := by rw [hF]
    _ = x.o := (show x.o = x.F.o from x.Q.vacuum).symm
  rw [ordinaryReset_vec, ordinaryReset_vec]
  split_ifs
  · change S.scaling L (F.V 0 (((columns S L F.toColumns).V _).toContinuousLinearMap.adjoint x.o)) = _
    apply congrArg (fun v => S.scaling L (F.V 0 v))
    have hAdj := columns_adjoint S L F.toColumns (fun k => e i (.inl (.inl k))) x.o
    rw [← hVac, S.scaling_vac hL] at hAdj
    rw [hVac] at hAdj
    exact hAdj
  · exact (map_zero (S.scaling L)).symm

/-- The shifted reset columns stay in the transported zero-clock range. -/
theorem ordinaryReset_pilotShift_zero_scaling
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)
    (F : Canonical.Spares.Frame O m) (e : ℕ ≃ Occupations ι m r)
    (T : Columns x.H (Clock r → ℕ)) (y : Means ι)
    (hZero : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0)) :
    ∀ i, pilotShift A' y ((ordinaryReset (spareFrame a S b hx hL hq hp F) e).vec i) ∈
      range ((columns S L T).V 0) := by
  intro i
  rw [ordinaryReset_vec_scaling a S b hx hF hL hq hp, pilotShift_scaling S hF hL hp, columns_range]
  exact mem_image_of_mem (S.scaling L) (hZero i)

end QG.Scalar.Measurements.Laboratory.ScaledReset
