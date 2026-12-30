import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalBlocks
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! The scalar sign on moving coefficients, retaining the hard and filling parities. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base weight
open scoped Classical InnerProductSpace ENNReal

set_option maxHeartbeats 1800000

namespace QG.Scalar.Binding.MovingAttachmentSign

open MovingCellCoefficients
open RowSign (weight)

private theorem weight_perm {n : ℕ} (σ : Spins n) (π : Equiv.Perm (Fin n)) :
    weight (σ ∘ π) = weight σ :=
  Fintype.prod_equiv π _ _ (fun _ => rfl)

private theorem weight_norm {n : ℕ} (σ : Spins n) : ‖weight σ‖ = 1 := by
  unfold weight
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => by split <;> simp

private theorem weight_update_tt {n : ℕ} (σ : Spins n) (j : Fin n) (i l : Axis) :
    weight (Function.update σ j (tt i l)) = weight (Function.update σ j (tt 0 0)) := by
  unfold weight
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = j
  · subst k
    simp [tt, sc]
  · simp [Function.update_of_ne hk]

private def hardSign (a : Cell) : ℂ := (-1) ^ a.hardCount

private theorem hardSign_norm (a : Cell) : ‖hardSign a‖ = 1 := by simp [hardSign]

private def signedRaw {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N)
    (n : ℕ) (i : Internal) (z : MovingCellCoefficients.Base) : Sector n :=
  fun k σ => (hardSign a * weight σ) * raw v n i z k σ

private theorem signedRaw_mem {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N)
    (n : ℕ) (i : Internal) (σ : Spins n) :
    MemLp (fun w : MovingCellCoefficients.Base × Shell n => signedRaw v n i w.1 w.2 σ) 2 volume :=
  ((raw_admissible v).2.2.1 n i σ).const_mul _

private theorem signedRaw_admissible {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N) :
    Admissible a c first N (signedRaw v) := by
  have hv := raw_admissible v
  refine ⟨?_, ?_, signedRaw_mem v, ?_⟩
  · intro n i hi
    funext z k σ
    simp [signedRaw, hv.1 n i hi]
  · intro n i
    have hm := ae_all_iff.mpr fun σ : Spins n =>
      BindingSourceFubini.ae_memLp_fibreSection (signedRaw_mem v n i σ)
    filter_upwards [hv.2.1 n i, hm] with z hz hLp
    refine ⟨⟨hLp, ?_, ?_⟩, ?_⟩
    · intro π
      filter_upwards [hz.1.2.1 π] with k hk σ
      rw [signedRaw, signedRaw, weight_perm, hk]
    · filter_upwards [hz.1.2.2] with k hk σ j
      have h := QG.Boson.screen_smul (hardSign a * weight (Function.update σ j (tt 0 0))) (hk σ j)
      simpa only [Screen, signedRaw, weight_update_tt, Pi.smul_apply, smul_eq_mul] using h
    · filter_upwards [hz.2] with k hk hcut
      funext σ
      simp [signedRaw, hk hcut]
  · apply hv.2.2.2.congr
    intro q
    simp only [signedRaw, norm_mul, hardSign_norm, weight_norm, mul_one, one_mul]

/-- The scalar sign acts on the travelling spins and multiplies by the
hard scalar parity. The even filling occupation contributes no sign. -/
def input {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N) : State a c first N :=
  ofAdmissible (signedRaw_admissible v)

theorem input_raw {a : Cell} {c : Constants} {first N : ℕ} (v : State a c first N)
    (n : ℕ) (i : Internal) (σ : Spins n) :
    (fun w : MovingCellCoefficients.Base × Shell n => raw (input v) n i w.1 w.2 σ) =ᵐ[volume]
      fun w => (hardSign a * weight σ) * raw v n i w.1 w.2 σ :=
  ofAdmissible_raw (signedRaw_admissible v) n i σ

private def travelSign {c : Constants} (x : Realized c) (a : Cell) : Op x.H :=
  hardSign a • unitaryOp x.θ.boundary.symmetry.sign

open private coefficient_allowed travellingWave_ae from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellInternal
open MovingShellRepresentative (shellRepresentatives)

/-- The signed curried sections act on each allowed travelling coordinate. -/
theorem curry_input {a : Cell} {c : Constants} {first N : ℕ} (x : Realized c)
    (v : State a c first N) :
    ∀ᵐ z : Base ∂volume, ∀ i : MovingCellInternal.Allowed N,
      MovingCellSections.curry x (input v) z i =
        travelSign x a (MovingCellSections.curry x v z i) := by
  let w := MovingCellSections.curry x (input v)
  let u := MovingCellSections.curry x v
  have hcoeff (n : ℕ) (i : MovingCellInternal.Allowed N) (σ : Spins n) :
      ∀ᵐ q : Base × Shell n ∂volume,
        MovingCellInternal.coefficient x shellRepresentatives N n (w q.1) i.val q.2 σ =
          (hardSign a * weight σ) *
            MovingCellInternal.coefficient x shellRepresentatives N n (u q.1) i.val q.2 σ := by
    filter_upwards [MovingCellSections.curry_reads x (input v) n i.val σ,
      MovingCellSections.curry_reads x v n i.val σ, input_raw v n i.val σ] with q hw hu hr
    exact hw.trans (hr.trans (congrArg ((hardSign a * weight σ) * ·) hu.symm))
  have hs (n : ℕ) (i : MovingCellInternal.Allowed N) (σ : Spins n) :=
    Measure.ae_ae_of_ae_prod (hcoeff n i σ)
  have he := ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun σ => hs n i σ
  filter_upwards [he] with z hz i
  let T := x.θ.boundary.symmetry
  apply (RowTableSpectrum.sectors x).ext
  intro n
  have h := ae_all_iff.mpr (hz n i)
  rw [coefficient_allowed x shellRepresentatives (n := n) (w z) i,
    coefficient_allowed x shellRepresentatives (n := n) (u z) i] at h
  change x.F.wave n (w z i) =ᵐ[volume] x.F.wave n (hardSign a • T.sign (u z i))
  have hM := (RowTableSpectrum.sectors x).wave_smul n (hardSign a) (T.sign (u z i))
  filter_upwards [h, travellingWave_ae x shellRepresentatives n (w z i),
    travellingWave_ae x shellRepresentatives n (u z i),
    RowSign.wave_sign T n (u z i), hM] with k hk hw hu hs hm
  funext σ
  have hsign : x.F.wave n (hardSign a • T.sign (u z i)) k σ =
      (hardSign a * weight σ) * x.F.wave n (u z i) k σ := by
    change x.F.wave n (hardSign a • T.sign (u z i)) k = _ at hm
    rw [hm]
    change hardSign a * x.F.wave n (T.sign (u z i)) k σ = _
    rw [hs σ, mul_assoc]
  exact (congrFun hw σ).symm.trans ((hk σ).trans
    ((congrArg ((hardSign a * weight σ) * ·) (congrFun hu σ)).trans hsign.symm))

local instance : MeasurableSingletonClass Component where
  measurableSet_singleton
    | .inl j => by
      simpa only [Set.image_singleton] using (measurableSet_singleton j).inl_image
    | .inr j => by
      simpa only [Set.image_singleton] using (measurableSet_singleton j).inr_image

private def occupationWeight (e : Occupation) : ℂ := weight e.2.2

private theorem occupationWeight_measurable : Measurable occupationWeight := by
  rw [measurable_iff_comap_le]
  change _ ≤ ⨅ n, MeasurableSpace.map (Sigma.mk n) inferInstance
  refine le_iInf fun n => MeasurableSpace.comap_le_iff_le_map.mp ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_from_prod_countable_left
    (fun σ : Spins n => (measurable_const : Measurable (fun _ : Shell n => weight σ))))

open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

private theorem occupation_sign {c : Constants} (x : Realized c) (a : Cell) (t : x.H.E) :
    ∀ᵐ e ∂occupationMeasure,
      OccupationRead.read x (travelSign x a t) e =
        (hardSign a * occupationWeight e) * OccupationRead.read x t e := by
  let T := x.θ.boundary.symmetry
  have hwave : ∀ᵐ e ∂occupationMeasure,
      x.F.wave e.1 (T.sign t) e.2.1 e.2.2 = occupationWeight e * x.F.wave e.1 t e.2.1 e.2.2 := by
    apply ae_occupation_iff.mpr
    intro i
    exact (RowSign.wave_sign T i.1 t).mono fun _ h => h i.2
  filter_upwards [hwave, OccupationRead.read_ae x t, OccupationRead.read_ae x (T.sign t),
    Lp.coeFn_smul (hardSign a) (OccupationRead.read x (T.sign t))] with e hw ht hs hm
  change OccupationRead.read x (hardSign a • T.sign t) e = _
  rw [map_smul, hm, Pi.smul_apply, smul_eq_mul, hs, hw, ← ht, mul_assoc]

section WeightedRead

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {f : Y → ℂ} (hf : Measurable f) (hn : ∀ y, ‖f y‖ = 1)

include hf hn in
private theorem weighted_mem (u : Lp ℂ 2 μ) : MemLp (fun y => f y * u y) 2 μ :=
  (Lp.memLp u).of_le (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun y => by rw [norm_mul, hn, one_mul])

private def weighted (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (weighted_mem hf hn u).toLp (fun y => f y * u y)

private theorem weighted_ae (u : Lp ℂ 2 μ) :
    weighted hf hn u =ᵐ[μ] fun y => f y * u y :=
  (weighted_mem hf hn u).coeFn_toLp

private def weightedCLM : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := weighted hf hn
      map_add' u v := by
        apply Lp.ext
        filter_upwards [weighted_ae hf hn (u + v), weighted_ae hf hn u, weighted_ae hf hn v,
          Lp.coeFn_add u v, Lp.coeFn_add (weighted hf hn u) (weighted hf hn v)] with y h₁ h₂ h₃ h₄ h₅
        change weighted hf hn (u + v) y = (weighted hf hn u + weighted hf hn v) y
        rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, mul_add]
      map_smul' z u := by
        apply Lp.ext
        filter_upwards [weighted_ae hf hn (z • u), weighted_ae hf hn u,
          Lp.coeFn_smul z u, Lp.coeFn_smul z (weighted hf hn u)] with y h₁ h₂ h₃ h₄
        change weighted hf hn (z • u) y = (z • weighted hf hn u) y
        rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  refine L.mkContinuous 1 fun u => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [weighted_ae hf hn u] with y hy
  change ‖weighted hf hn u y‖ ≤ ‖u y‖
  rw [hy, norm_mul, hn, one_mul]

end WeightedRead

open MovingFillingFamilies
open MovingFieldGenerators (Ordered product localRead generatorRead generatorRead_ae pairGenerators dense_pairGenerators)
open MovingFieldBridge (bridge physical shellMeasure ae_shell_iff raw_ae)
open private coordinateMap coordinateMap_pair from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum

private def graphWeight (a : Cell) (ze : Base × Ordered a) : ℂ :=
  hardSign a * occupationWeight ze.2.1

private theorem graphWeight_measurable (a : Cell) : Measurable (graphWeight a) :=
  measurable_const.mul (occupationWeight_measurable.comp measurable_snd.fst)

private theorem graphWeight_norm (a : Cell) (ze : Base × Ordered a) :
    ‖graphWeight a ze‖ = 1 := by
  simp only [graphWeight, occupationWeight, norm_mul, hardSign_norm, weight_norm, mul_one]

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

private theorem localRead_sign (z : Base)
    (u : (product (first := first) x a hN).internal.E) :
    ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
      localRead (first := first) x F a hN hmargin z
        (coordinateMap x (N (rowCell a)) (travelSign x a.val) u) e =
        graphWeight a.val (z,e) * localRead (first := first) x F a hN hmargin z u e := by
  let X := product (first := first) x a hN
  let μ := occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)
  let K := localRead (first := first) x F a hN hmargin z
  let T := travelSign x a.val
  let A : X.internal.E →L[ℂ] X.internal.E := coordinateMap x (N (rowCell a)) T
  have hm : Measurable (fun e : Ordered a.val => graphWeight a.val (z,e)) :=
    (graphWeight_measurable a.val).comp (measurable_const.prodMk measurable_id)
  have hn (e : Ordered a.val) : ‖graphWeight a.val (z,e)‖ = 1 := graphWeight_norm a.val (z,e)
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := weightedCLM hm hn
  have hKL : K.comp A = L.comp K := by
    apply ContinuousLinearMap.ext_on (dense_pairGenerators (first := first) x a hN)
    intro v hv
    rcases hv with ⟨⟨t,i⟩,rfl⟩
    let u' := X.split.pair t (X.basis i)
    let w' := X.split.pair (T t) (X.basis i)
    have hp : A u' = w' := coordinateMap_pair x (N (rowCell a)) T t i
    change K (A u') = L (K u')
    rw [hp]
    apply Lp.ext
    filter_upwards [generatorRead_ae (first := first) x F a hN hmargin t i z,
      generatorRead_ae (first := first) x F a hN hmargin (T t) i z, weighted_ae hm hn (K u'),
      Measure.quasiMeasurePreserving_fst.ae (occupation_sign x a.val t)] with e ht hw hL hc
    change K w' e = L (K u') e
    change generatorRead (first := first) x F a t i (z,e) = K u' e at ht
    change generatorRead (first := first) x F a (T t) i (z,e) = K w' e at hw
    change L (K u') e = graphWeight a.val (z,e) * K u' e at hL
    change OccupationRead.read x (T t) e.1 = graphWeight a.val (z,e) * _ at hc
    rw [← hw, hL, ← ht]
    unfold generatorRead
    by_cases hz : a.val.fibreDomain first z.1 z.2
    · rw [ite_eq_left hz, ite_eq_left hz, hc]
      ring
    · simp only [ite_eq_right hz, mul_zero]
  have he : K (A u) = L (K u) := congrArg (fun M : X.internal.E →L[ℂ] Lp ℂ 2 μ => M u) hKL
  filter_upwards [weighted_ae hm hn (K u)] with e hw
  exact (congrArg (fun f : Lp ℂ 2 μ => f e) he).trans hw

/-- The literal graph read acquires the travelling and hard parity factors. -/
theorem graph_read_sign (v : State a.val c first (N (rowCell a))) :
    let B := bridge (first := first) x F a hN hmargin
    ∀ᵐ ze ∂B.graphMeasure,
      B.read (MovingCellSections.curry x (input v)) ze =
        graphWeight a.val ze * B.read (MovingCellSections.curry x v) ze := by
  let X := product (first := first) x a hN
  let B := bridge (first := first) x F a hN hmargin
  let u : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x v
  let w : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x (input v)
  let g (ze : Base × Ordered a.val) := graphWeight a.val ze * B.read u ze
  have hm : Measurable g :=
    (graphWeight_measurable a.val).mul (Lp.stronglyMeasurable (B.read u)).measurable
  change ∀ᵐ ze ∂B.graphMeasure, B.read w ze = g ze
  apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read w)).measurable hm)
  filter_upwards [B.slices u, B.slices w, curry_input x v] with z hu hw hz
  have hz' : w z = coordinateMap x (N (rowCell a)) (travelSign x a.val) (u z) := lp.ext (funext hz)
  filter_upwards [hu, hw, localRead_sign x F a hN hmargin z (u z)] with e h₁ h₂ h₃
  exact h₂.trans ((congrArg (fun y => localRead (first := first) x F a hN hmargin z y e) hz').trans
    (h₃.trans (congrArg (graphWeight a.val (z,e) * ·) h₁.symm)))

open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly
open MovingBlockSymmetrization (orderedCoefficient assemble occupationSector OccupationCoefficients Counts)

private theorem weight_append {n l : ℕ} (t : Spins n) (f : Spins l) :
    weight (Fin.append t f) = weight t * weight f := by
  unfold weight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem weight_scalar (n : ℕ) : weight (fun _ : Fin n => sc) = (-1 : ℂ) ^ n := by
  simp only [weight, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem raw_sign (v : State a.val c first (N (rowCell a))) (n l : ℕ) :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t : Spins n, ∀ f : Spins l,
        MovingFieldBridge.raw x F a hN hmargin (input v) n l q t f =
          (hardSign a.val * weight t) * MovingFieldBridge.raw x F a hN hmargin v n l q t f := by
  let B := bridge (first := first) x F a hN hmargin
  have hg := B.physicalLaw.quasiMeasurePreserving.ae (graph_read_sign x F a hN hmargin v)
  have hbranch := (ae_shell_iff (a := a.val)).mp hg n l
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  filter_upwards [hbranch t f, raw_ae x F a hN hmargin (input v) t f, raw_ae x F a hN hmargin v t f]
    with q hq hL hR
  exact hL.trans (hq.trans (congrArg ((hardSign a.val * weight t) * ·) hR.symm))

private theorem ordered_sign (h10 : 10 ≤ a.val.scaleIndex)
    (v : State a.val c first (N (rowCell a))) (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin (input v) n l) k σ =
        weight σ * orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l) k σ := by
  let E := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  rw [← hmap, E.measurableEmbedding.ae_map_iff]
  have hs := (ae_shell_iff (a := a.val)).mp (MovingPhysicalBlocks.graph_support x F a hN hmargin v) n l
  filter_upwards [raw_sign x F a hN hmargin v n l,
    ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
      (raw_ae x F a hN hmargin v t f).and (hs t f)] with q hq hS σ
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin (input v) n l)
    (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) =
      weight (appendBlocks n a.val.hardCount l s) *
        orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l)
          (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s)
  simp only [orderedCoefficient, Equiv.symm_apply_apply]
  by_cases hh : s.2.1 = fun _ => sc
  · simp only [ite_eq_left hh, hq s.1 s.2.2]
    by_cases hz : MovingFieldBridge.raw x F a hN hmargin v n l q s.1 s.2.2 = 0
    · simp only [hz, mul_zero]
    · have hk := (hS s.1 s.2.2).2 (fun he => hz ((hS s.1 s.2.2).1.trans he))
      have hsupport := hk.support F a h10 rfl
      obtain ⟨_, _, ⟨hl, _⟩, _, _⟩ := hsupport.digit
      change l = MovingFilling.size a.val at hl
      have hf : s.2.2 = (fun _ : Fin l => sc) := funext hsupport.fillingScalar
      have hfill : (-1 : ℂ) ^ l = 1 := by
        rw [hl, (MovingFilling.size_even a.val).neg_one_pow]
      have hw : weight (appendBlocks n a.val.hardCount l s) = hardSign a.val * weight s.1 := by
        change weight (Fin.append s.1 (Fin.append s.2.1 s.2.2)) = _
        rw [hh, hf, weight_append, weight_append, weight_scalar, weight_scalar, hfill, mul_one, mul_comm]
        rfl
      rw [hw]
  · simp only [ite_eq_right hh, mul_zero]

private theorem assemble_sign {n h l : ℕ} {u w : Sector (n + (h + l))}
    (he : ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ, w k σ = weight σ * u k σ) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ, assemble w k σ = weight σ * assemble u k σ := by
  have hp (π : Equiv.Perm (Fin (n + (h + l)))) :=
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  have hπ (π : Equiv.Perm (Fin (n + (h + l)))) :
      w (k ∘ π) (σ ∘ π) = weight σ * u (k ∘ π) (σ ∘ π) := by
    simpa only [weight_perm] using hk π (σ ∘ π)
  simp only [MovingBlockSymmetrization.assemble, symmetrize, Pi.smul_apply, hπ,
    ← Finset.mul_sum, ← mul_div_assoc, smul_eq_mul]
  ring

private theorem occupationSector_sign {h : ℕ} {g f : OccupationCoefficients h}
    (he : ∀ n l, ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      orderedCoefficient (f n l) k σ = weight σ * orderedCoefficient (g n l) k σ)
    (d : ℕ) : ∀ᵐ k : Shell d ∂volume, ∀ σ, occupationSector f d k σ = weight σ * occupationSector g d k σ := by
  have hp (q : Counts h d) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      piece f q k σ = weight σ * piece g q k σ := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_sign (he n l)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  simp only [occupationSector, Finset.sum_apply, hk, Finset.mul_sum]

/-- The signed moving input attaches to the true scalar sign of the physical
Fock vector. The filling occupation is even and all its spins are scalar. -/
theorem attach_sign (h10 : 10 ≤ a.val.scaleIndex)
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin)
    (v : State a.val c first (N (rowCell a))) :
    MovingPhysicalAttachment.attach x F a hN hmargin ho (input v) =
      x.θ.boundary.symmetry.sign (MovingPhysicalAttachment.attach x F a hN hmargin ho v) := by
  let w := MovingPhysicalAttachment.attach x F a hN hmargin ho v
  let w' := MovingPhysicalAttachment.attach x F a hN hmargin ho (input v)
  let T := x.θ.boundary.symmetry
  change w' = T.sign w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (T.sign w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (MovingFieldBridge.raw x F a hN hmargin v) d :=
    MovingBlockSymmetrization.attachOccupations_wave x.F
      (MovingBlockSymmetrization.movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho v) d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (MovingFieldBridge.raw x F a hN hmargin (input v)) d :=
    MovingBlockSymmetrization.attachOccupations_wave x.F
      (MovingBlockSymmetrization.movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho (input v)) d
  have hp := occupationSector_sign (ordered_sign x F a hN hmargin h10 v) d
  filter_upwards [hL, hR, hp, RowSign.wave_sign T d w] with k h₁ h₂ h₃ h₄
  funext σ
  rw [h₂, h₃ σ, h₄ σ, h₁]

/-- The scalar sign preserves the range of the actual moving-cell attachment. -/
theorem attach_range_sign (h10 : 10 ≤ a.val.scaleIndex)
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin) :
    MapsTo x.θ.boundary.symmetry.sign (Set.range (MovingPhysicalAttachment.attach x F a hN hmargin ho))
      (Set.range (MovingPhysicalAttachment.attach x F a hN hmargin ho)) := by
  rintro _ ⟨v,rfl⟩
  exact ⟨input v, attach_sign x F a hN hmargin h10 ho v⟩

end QG.Scalar.Binding.MovingAttachmentSign
