import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeed
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

/-! Keep the full optical spectator of the old label read, and lift
that read at each age and centre with the original product measure. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.BH.OldSource
open QG.Scalar.Records.RotorFubini (productFubini ae_productFubini_coe)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

open private isometry_of_gram from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves

set_option maxHeartbeats 900000
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {s : IdleLaw.Setting} {hr : 0 < r s.1}
  {n m : ℕ} {frames : Canonical.BH.IdleLaw.Frames s n m} {S : Sections x frames}
  (L : Labelled a (r s.1) hr S) (D : Split x.H x.H x.H)

private abbrev labelMeasure := (a.released.placement (r s.1)).labelMeasure

private abbrev Lab := Lp x.H.E 2 (labelMeasure (a := a) (s := s))

private abbrev Recoil := QG.Canonical.BH.IdleLaw.RecoilSpace x.H

private def pairColumn (v z : x.H.E) : Lab (a := a) (s := s) :=
  (pairWith L.split z).compLp (L.labels v)

private theorem pairColumn_ae (v z : x.H.E) :
    pairColumn L v z =ᵐ[labelMeasure (a := a) (s := s)] fun q => L.split.pair (L.labels v q) z :=
  (pairWith L.split z).coeFn_compLp' _

private theorem pairColumn_inner (v z v' z' : x.H.E) :
    ⟪pairColumn L v z, pairColumn L v' z'⟫_ℂ = ⟪D.pair v z, D.pair v' z'⟫_ℂ := by
  rw [L2.inner_def, D.inner, ← L.labels.inner_map_map, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [pairColumn_ae L v z, pairColumn_ae L v' z'] with q h h'
  rw [h, h', L.split.inner]

variable [IsSeparable (labelMeasure (a := a) (s := s))]

private theorem exists_read :
    ∃ T : x.H.E →ₗᵢ[ℂ] Lab (a := a) (s := s),
      ∀ v z, T (D.pair v z) = pairColumn L v z := by
  let K := Hilbert.mk (Lab (a := a) (s := s))
  have h : Matrix.gram ℂ (fun p : x.H.E × x.H.E => D.pair p.1 p.2) =
      Matrix.gram ℂ (fun p : x.H.E × x.H.E => pairColumn L p.1 p.2) := by
    ext v z
    exact (pairColumn_inner L D v.1 v.2 z.1 z.2).symm
  obtain ⟨T, hT⟩ := isometry_of_gram (H := x.H) (K := K) (pairTotal D) h
  exact ⟨T, fun v z => hT (v, z)⟩

/-- The optical spectator stays in its full physical Hilbert space
when the old factor is replaced by its measured labels. -/
def read : x.H.E →ₗᵢ[ℂ] Lab (a := a) (s := s) :=
  (exists_read L D).choose

theorem read_onPair (v z : x.H.E) :
    read L D (D.pair v z) =ᵐ[labelMeasure (a := a) (s := s)]
      fun q => L.split.pair (L.labels v q) z := by
  rw [read, (exists_read L D).choose_spec v z]
  exact pairColumn_ae L v z


variable [SFinite (labelMeasure (a := a) (s := s))]

private abbrev Q := (volume : Measure Four)

private abbrev μ := labelMeasure (a := a) (s := s)

private def atRecoil : Recoil (x := x) →ₗᵢ[ℂ] Lp (Lab (a := a) (s := s)) 2 Q where
  toLinearMap := ((read L D).toContinuousLinearMap.compLpL 2 Q).toLinearMap
  norm_map' v := by
    change ‖(read L D).toContinuousLinearMap.compLp v‖ = ‖v‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [(read L D).toContinuousLinearMap.coeFn_compLp' v] with q hq
    rw [hq]
    exact (read L D).norm_map _

/-- Perform the old label read without changing the recoil variables. -/
def lift : Recoil (x := x) →ₗᵢ[ℂ] Lp x.H.E 2 (measure a (r s.1)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ Prod.swap (p := 2) Measure.measurePreserving_swap).comp
    ((productFubini Q (μ (a := a) (s := s))).symm.toLinearIsometry.comp (atRecoil L D))

theorem lift_fibre (v : Recoil (x := x)) :
    ∀ᵐ q ∂Q, ∀ᵐ p ∂μ (a := a) (s := s), lift L D v (p, q) = read L D (v q) p := by
  let M := μ (a := a) (s := s)
  let G := productFubini (V := x.H.E) Q M
  let y := G.symm (atRecoil L D v)
  have h := Lp.coeFn_compMeasurePreserving y
    (Measure.measurePreserving_swap (μ := M) (ν := Q))
  have hswap := (Measure.measurePreserving_swap (μ := Q) (ν := M)).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod hswap, ae_productFubini_coe y,
    (read L D).toContinuousLinearMap.coeFn_compLp' v] with q hq hc ha
  have hy : G y = atRecoil L D v := G.apply_symm_apply _
  change (atRecoil L D v) q = read L D (v q) at ha
  change ∀ᵐ p ∂M, G y q p = y (q, p) at hc
  rw [hy, ha] at hc
  filter_upwards [hq, hc] with p h₁ h₂
  exact h₁.trans h₂.symm

private theorem lift_read (g : Four → ℂ) (hg : MemLp g 2 Q) (u : x.H.E)
    (v : Recoil (x := x)) (hv : v =ᵐ[Q] fun q => g q • u) :
    lift L D v =ᵐ[measure a (r s.1)] fun p => g p.2 • read L D u p.1 := by
  let M := μ (a := a) (s := s)
  let g' := hg.aestronglyMeasurable.mk
  have hg' : g =ᵐ[Q] g' := hg.aestronglyMeasurable.ae_eq_mk
  have gmeas : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hf : ∀ᵐ q ∂Q, ∀ᵐ p ∂M, lift L D v (p,q) = g' q • read L D u p := by
    filter_upwards [lift_fibre L D v, hv, hg'] with q hq he he'
    rw [he, he', map_smul] at hq
    filter_upwards [hq, Lp.coeFn_smul (g' q) (read L D u)] with p h₁ h₂
    exact h₁.trans h₂
  borelize x.H.E
  have hm : MeasurableSet {p : Front.Fine × Four | lift L D v p = g' p.2 • read L D u p.1} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((gmeas.measurable.comp measurable_snd).smul
        ((Lp.stronglyMeasurable (read L D u)).measurable.comp measurable_fst))
  have hout := (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hf)
  filter_upwards [hout, Measure.quasiMeasurePreserving_snd.ae hg'] with p hp he
  exact hp.trans (congrArg (fun z : ℂ => z • read L D u p.1) he.symm)

/-- Assemble the labelled old field chart on the original split.
The right action is the inherited physical residual action. -/
def chart (hRight : ∀ U : Op x.H, L.split.right.pull U =
    (a.released.placement (r s.1)).residual.right.pull U) : FrozenField.Chart L D where
  read := read L D
  onPair := read_onPair L D
  right := hRight
  lift := lift L D
  liftPair g hg w z v hv := by
    filter_upwards [lift_read L D g hg (D.pair w z) v hv,
      Measure.quasiMeasurePreserving_fst.ae (read_onPair L D w z)] with p hp he
    rw [hp, he]
  liftRead := lift_read L D

end QG.Scalar.Microscopic.PhysicalFrozenChart
