import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockGraphCore
import QG.Boson.Ordinary
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Paired vacuum approximation using the two-vector proof of double-commutant density. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private abbrev D (B : FlatInverse e H I) (t : ℝ) (u : areaMonopolePhysicalLogitRealSpan B t) :
    Unitary x.H x.H := x.F.D (frameRep (u : AreaMonopoleOneBody B t))

private theorem fockWeyl_eq {f : Amp} (hf : Amplitude f) :
    x.F.D f = (faceFockSectors x.F).displacement f := by
  let S := faceFockSectors x.F
  have exp_eq {g : Amp} (hg : Amplitude g) : x.F.expVec g = S.expVec g :=
    S.ext fun n => (x.F.exponential g hg n).trans (S.exponential hg n).symm
  apply QG.Recognition.unitaryOnTotal S.total
  rintro ⟨g, hg⟩
  change x.F.D f (S.expVec g) = S.displacement f (S.expVec g)
  rw [← exp_eq hg, x.F.ordinary f g hf hg, exp_eq (amplitude_add hf hg),
    exp_eq hg, S.ordinary hf hg]
  rfl

private theorem D_mul (B : FlatInverse e H I) (t : ℝ)
    (u v : areaMonopolePhysicalLogitRealSpan B t) :
    unitaryOp (D B t u) * unitaryOp (D B t v) =
      ordinaryPhase (frameRep (u : AreaMonopoleOneBody B t))
        (frameRep (v : AreaMonopoleOneBody B t)) • unitaryOp (D B t (u + v)) := by
  let S := faceFockSectors x.F
  let f := frameRep (u : AreaMonopoleOneBody B t)
  let g := frameRep (v : AreaMonopoleOneBody B t)
  let a := frameRep ((u + v : areaMonopolePhysicalLogitRealSpan B t) : AreaMonopoleOneBody B t)
  have hf : Amplitude f := areaMonopoleFockAmp_valid B t u
  have hg : Amplitude g := areaMonopoleFockAmp_valid B t v
  have ha : Amplitude a := areaMonopoleFockAmp_valid B t (u + v : areaMonopolePhysicalLogitRealSpan B t)
  have hae : a =ᵐ[volume] f + g := frameRep_add _ _
  apply ContinuousLinearMap.ext
  intro z
  change x.F.D f (x.F.D g z) = ordinaryPhase f g • x.F.D a z
  rw [fockWeyl_eq hf, fockWeyl_eq hg,
    fockWeyl_eq ha, S.displacement_mul hf hg,
    S.displacement_congr (amplitude_add hf hg) ha hae.symm]

private theorem D_neg (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    (D B t u).symm = D B t (-u) := by
  let S := faceFockSectors x.F
  let f := frameRep (u : AreaMonopoleOneBody B t)
  let a := frameRep ((-u : areaMonopolePhysicalLogitRealSpan B t) : AreaMonopoleOneBody B t)
  have hf : Amplitude f := areaMonopoleFockAmp_valid B t u
  have ha : Amplitude a := areaMonopoleFockAmp_valid B t (-u : areaMonopolePhysicalLogitRealSpan B t)
  have hae : a =ᵐ[volume] -f := by
    change frameRep (-(u : RealFrameAmbient)) =ᵐ[volume] -frameRep (u : RealFrameAmbient)
    simpa only [neg_one_smul] using frameRep_smul (-1 : ℂ) (u : RealFrameAmbient)
  change (x.F.D f).symm = x.F.D a
  rw [fockWeyl_eq hf, fockWeyl_eq ha, S.displacement_symm hf,
    S.displacement_congr (amplitude_neg hf) ha hae.symm]

private theorem D_zero (B : FlatInverse e H I) (t : ℝ) :
    unitaryOp (D B t 0) = 1 := by
  let S := faceFockSectors x.F
  let a := frameRep (0 : RealFrameAmbient)
  have ha : Amplitude a := areaMonopoleFockAmp_valid B t 0
  have hae : a =ᵐ[volume] (0 : Amp) := by
    simpa only [zero_smul] using frameRep_smul (0 : ℂ) (0 : RealFrameAmbient)
  apply ContinuousLinearMap.ext
  intro z
  change x.F.D a z = z
  rw [fockWeyl_eq ha, S.displacement_congr ha zero_amplitude hae,
    S.displacement_zero]

private theorem D_mul_mem_span (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {A : Op x.H}
    (hA : A ∈ areaMonopoleOrdinaryWeylSpan B t) :
    unitaryOp (D B t u) * A ∈ areaMonopoleOrdinaryWeylSpan B t := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨v, rfl⟩ := hA
    rw [D_mul B t u v]
    exact (areaMonopoleOrdinaryWeylSpan B t).smul_mem _ (Submodule.subset_span ⟨u + v, rfl⟩)
  | zero => simp
  | add A G _ _ hA hG =>
    rw [mul_add]
    exact (areaMonopoleOrdinaryWeylSpan B t).add_mem hA hG
  | smul r A _ hA =>
    rw [mul_smul_comm]
    exact (areaMonopoleOrdinaryWeylSpan B t).smul_mem r hA

private abbrev Pair (Y : Hilbert) := WithLp 2 (Y.E × Y.E)

private def inl (Y : Hilbert) : Y.E →L[ℂ] Pair Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Y.E Y.E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ Y.E Y.E)

private def inr (Y : Hilbert) : Y.E →L[ℂ] Pair Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Y.E Y.E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ Y.E Y.E)

private abbrev fst (Y : Hilbert) : Pair Y →L[ℂ] Y.E := WithLp.fstL 2 ℂ Y.E Y.E
private abbrev snd (Y : Hilbert) : Pair Y →L[ℂ] Y.E := WithLp.sndL 2 ℂ Y.E Y.E

private def columnMap (Y : Hilbert) (a b : Y.E) : Op Y →ₗ[ℂ] Pair Y where
  toFun A := WithLp.toLp 2 (A a, A b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def along (Y : Hilbert) (A : Op Y) (z : Pair Y) : Pair Y :=
  WithLp.toLp 2 (A z.fst, A z.snd)

private theorem two_vector_closure (B : FlatInverse e H I) (t : ℝ) (v : x.H.E)
    (T : Op x.H) (hT : T ∈ generated (areaMonopoleOrdinaryWeyls B t)) :
    columnMap x.H x.F.o v T ∈
      (Submodule.map (columnMap x.H x.F.o v) (areaMonopoleOrdinaryWeylSpan B t)).topologicalClosure := by
  let f := columnMap x.H x.F.o v
  let M := Submodule.map f (areaMonopoleOrdinaryWeylSpan B t)
  let K := M.topologicalClosure
  have : CompleteSpace K := Submodule.isClosed_topologicalClosure M |>.completeSpace_coe
  -- The orbit closure reduces each diagonally acting ordinary Weyl.
  let Q := K.starProjection
  have hinvar (u : areaMonopolePhysicalLogitRealSpan B t) (z : Pair x.H) (hz : z ∈ K) :
      along x.H (unitaryOp (D B t u)) z ∈ K := by
    let U := (D B t u).withLpProdCongr 2 (D B t u)
    have hsub : (M : Set (Pair x.H)) ⊆ U ⁻¹' (K : Set (Pair x.H)) := by
      rintro _ ⟨A, hA, rfl⟩
      exact M.le_topologicalClosure ⟨unitaryOp (D B t u) * A, D_mul_mem_span B t u hA, rfl⟩
    exact closure_minimal hsub (Submodule.isClosed_topologicalClosure M |>.preimage U.continuous) hz
  have hQ (u : areaMonopolePhysicalLogitRealSpan B t) (z : Pair x.H) :
      Q (along x.H (unitaryOp (D B t u)) z) = along x.H (unitaryOp (D B t u)) (Q z) := by
    let U := (D B t u).withLpProdCongr 2 (D B t u)
    change Q (U z) = U (Q z)
    apply K.eq_starProjection_of_mem_of_inner_eq_zero (hinvar u _ (K.starProjection_apply_mem z))
    intro y hy
    have hy' : U.symm y ∈ K := by
      change along x.H (unitaryOp (D B t u).symm) y ∈ K
      rw [D_neg B t u]
      exact hinvar (-u) y hy
    calc
      ⟪U z - U (Q z), y⟫_ℂ = ⟪U (z - Q z), U (U.symm y)⟫_ℂ := by
        rw [map_sub, U.apply_symm_apply]
      _ = ⟪z - Q z, U.symm y⟫_ℂ := U.inner_map_map _ _
      _ = 0 := K.starProjection_inner_eq_zero _ _ hy'
  -- Each of the four operator entries of the projection is in the commutant.
  have hblock (get : Pair x.H →L[ℂ] x.H.E) (put : x.H.E →L[ℂ] Pair x.H)
      (hget : ∀ (A : Op x.H) z, get (along x.H A z) = A (get z))
      (hput : ∀ (A : Op x.H) y, put (A y) = along x.H A (put y)) :
      Commute T (get.comp (Q.comp put)) := by
    apply hT
    have hw (u : areaMonopolePhysicalLogitRealSpan B t) :
        Commute (get.comp (Q.comp put)) (unitaryOp (D B t u)) := by
      apply ContinuousLinearMap.ext
      intro y
      change get (Q (put (unitaryOp (D B t u) y))) = unitaryOp (D B t u) (get (Q (put y)))
      rw [hput, hQ, hget]
    rintro A (⟨u, rfl⟩ | ⟨_, ⟨u, rfl⟩, rfl⟩)
    · exact hw u
    · change Commute (get.comp (Q.comp put)) (unitaryOp (D B t u)).adjoint
      rw [show (unitaryOp (D B t u)).adjoint = unitaryOp (D B t u).symm from
        (D B t u).adjoint_eq_symm, D_neg B t u]
      exact hw (-u)
  have commuteQ (z : Pair x.H) : Q (along x.H T z) = along x.H T (Q z) := by
    have hsplit (w : Pair x.H) : inl x.H w.fst + inr x.H w.snd = w := by
      apply (WithLp.equiv 2 _).injective
      simp [inl, inr]
      rfl
    have hterm (get : Pair x.H →L[ℂ] x.H.E)
        (hget : ∀ (A : Op x.H) z, get (along x.H A z) = A (get z)) :
        get (Q (along x.H T z)) = T (get (Q z)) := by
      conv_lhs => rw [← hsplit (along x.H T z), map_add, map_add]
      change get (Q (inl x.H (T z.fst))) + get (Q (inr x.H (T z.snd))) = _
      rw [show get (Q (inl x.H (T z.fst))) = T (get (Q (inl x.H z.fst))) from
        (DFunLike.congr_fun (hblock get (inl x.H) hget (fun A y => by
          apply (WithLp.equiv 2 _).injective
          simp [inl, along])).eq z.fst).symm]
      rw [show get (Q (inr x.H (T z.snd))) = T (get (Q (inr x.H z.snd))) from
        (DFunLike.congr_fun (hblock get (inr x.H) hget (fun A y => by
          apply (WithLp.equiv 2 _).injective
          simp [inr, along])).eq z.snd).symm]
      rw [← map_add, ← map_add, ← map_add, hsplit]
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (hterm (fst x.H) (fun _ _ => rfl)) (hterm (snd x.H) (fun _ _ => rfl))
  have ho : WithLp.toLp 2 (x.F.o, v) ∈ K := by
    apply M.le_topologicalClosure
    have h1 : (1 : Op x.H) ∈ areaMonopoleOrdinaryWeylSpan B t := by
      rw [← D_zero B t]
      exact Submodule.subset_span ⟨0, rfl⟩
    exact ⟨1, h1, rfl⟩
  refine K.starProjection_eq_self_iff.mp ?_
  change Q (along x.H T (WithLp.toLp 2 (x.F.o, v))) = _
  rw [commuteQ, K.starProjection_eq_self_iff.mpr ho]
  rfl

private def pairedMap (Y : Hilbert) (a : Y.E) : Op Y →ₗ[ℝ] Pair Y where
  toFun A := WithLp.toLp 2 (A a, A.adjoint a)
  map_add' A C := by
    change WithLp.toLp 2 ((A + C) a, (star (A + C)) a) =
      WithLp.toLp 2 ((A + C) a, (star A + star C) a)
    rw [star_add]
  map_smul' r A := by
    change WithLp.toLp 2 (((r : ℂ) • A) a, (star ((r : ℂ) • A)) a) =
      WithLp.toLp 2 (((r : ℂ) • A) a, (((r : ℂ) • star A)) a)
    simp [star_smul]

/-- Every scalar double-commutant operator has simultaneous norm approximation
of its vacuum and adjoint vacuum columns by the same finite Weyl combinations. -/
theorem areaMonopolePairedWeylDensity (B : FlatInverse e H I) (t : ℝ) :
    AreaMonopolePairedWeylDensity B t := by
  let : InnerProductSpace ℝ (Pair x.H) := InnerProductSpace.complexToReal
  let S := areaMonopoleOrdinaryWeylSpan B t
  let p := pairedMap x.H x.F.o
  let M := (S.restrictScalars ℝ).map p
  intro T hT
  -- Test the real subspace of paired columns against real orthogonal vectors.
  have hmem : p T ∈ M.topologicalClosure := by
    rw [← M.orthogonal_orthogonal_eq_closure]
    refine (Mᗮ.mem_orthogonal' _).mpr fun z hz => ?_
    let value (A : Op x.H) : ℂ := ⟪z.fst, A x.F.o⟫_ℂ + ⟪x.F.o, A z.snd⟫_ℂ
    have hp (A : Op x.H) : ⟪z, p A⟫_ℝ = (value A).re := by
      change (⟪z.fst, A x.F.o⟫_ℂ + ⟪z.snd, A.adjoint x.F.o⟫_ℂ).re = (value A).re
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (A z.snd) x.F.o]
      simp only [value, Complex.add_re, Complex.conj_re]
    have hzreal (A : Op x.H) (hA : A ∈ S) : (value A).re = 0 := by
      rw [← hp]
      exact (M.mem_orthogonal' z).mp hz _ ⟨A, hA, rfl⟩
    have hzcomplex (A : Op x.H) (hA : A ∈ S) : value A = 0 := by
      have hIm := hzreal (Complex.I • A) (S.smul_mem _ hA)
      have hv : value (Complex.I • A) = Complex.I * value A := by
        simp only [value, smul_apply, inner_smul_right]
        ring
      rw [hv, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        neg_eq_zero] at hIm
      exact Complex.ext (hzreal A hA) hIm
    have hclosure := two_vector_closure B t z.snd T hT
    let g (w : Pair x.H) : ℂ := ⟪z.fst, w.fst⟫_ℂ + ⟪x.F.o, w.snd⟫_ℂ
    have hg : Continuous g :=
      (continuous_const.inner (fst x.H).continuous).add
        (continuous_const.inner (snd x.H).continuous)
    have hsub : (↑((areaMonopoleOrdinaryWeylSpan B t).map (columnMap x.H x.F.o z.snd)) :
        Set (Pair x.H)) ⊆ g ⁻¹' {0} := by
      rintro _ ⟨A, hA, rfl⟩
      exact hzcomplex A hA
    have hzero : (columnMap x.H x.F.o z.snd T) ∈ g ⁻¹' {0} :=
      closure_minimal hsub (isClosed_singleton.preimage hg) hclosure
    rw [real_inner_comm, hp]
    exact congrArg Complex.re (show value T = 0 from hzero)
  have hpair : areaMonopoleVacuumColumns T ∈
      closure (areaMonopoleVacuumColumns '' S) := by
    have h : (p T).ofLp ∈ closure (areaMonopoleVacuumColumns '' S) := by
      refine map_mem_closure (WithLp.prod_continuous_ofLp 2 x.H.E x.H.E) hmem ?_
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨A, hA, rfl⟩
    exact h
  intro ε hε
  obtain ⟨_, ⟨A, hA, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hpair ε hε
  exact ⟨A, hA, hdist⟩

theorem areaMonopoleOrdinaryWeylGraph_core (B : FlatInverse e H I) (t : ℝ) :
    areaMonopoleOrdinaryWeylGraph B t =
      closure (areaMonopoleVacuumColumns '' generated (areaMonopoleOrdinaryWeyls B t)) :=
  (areaMonopoleOrdinaryWeylGraph_core_iff B t).mp (areaMonopolePairedWeylDensity B t)

end QG.Scalar.Laboratory
