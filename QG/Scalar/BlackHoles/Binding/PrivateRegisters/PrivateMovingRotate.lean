import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation

/-! Rest-rotation covariance on the ordered graph with both spin actions. -/

noncomputable section

set_option maxHeartbeats 1800000

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ComplexConjugate ENNReal Topology

namespace QG.Scalar.Binding.PrivateMovingRotate

open QG.Canonical.BindingRanges (shape)
open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base Ordered)
open MovingFieldBridge (physical shellMeasure ae_shell_iff)
open BindingSourceRotation (spinWeight spinMix)
open MovingAttachmentRotation (restLift sectionRotate occupation_read_rotate orderedRotate
  physical_rotate fibreDomain_rotate signedSpinEntry withMagnetic tripleRotate)
open PrivateSchedule (Schedule digits positive)
open PrivateMovingBridge (orderedRead)
open private Momenta momentumMeasure tripleRotate_preserving shellRotate_inverse signedSpin_recover
  sectionRotate_pairIndicator from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private vacancyShape_isometry from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
  (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private abbrev SectionLp := Lp (PrivateMovingCell.product S a).internal.E 2 (volume : Measure Base)

variable (A : Lorentz) (hA : A.L (1, 0) = (1, 0))

local notation "R" => Rotation.momentum (restLift A hA)

private def sample {a : Cell} {n l : ℕ} (q : Momenta n a.hardCount l)
    (t : Spins n) (f : Spins l) : Ordered a :=
  (⟨n, q.1, t⟩, q.2.1, ⟨l, q.2.2, f⟩)

private theorem ae_sample {a : Cell} {P : Ordered a → Prop}
    (h : ∀ᵐ e ∂shellMeasure a, P e) (n l : ℕ) :
    ∀ᵐ q ∂momentumMeasure n a.hardCount l, ∀ t : Spins n, ∀ f : Spins l, P (sample q t f) :=
  ae_all_iff.mpr fun t => ae_all_iff.mpr fun f => ae_shell_iff.mp h n l t f

private theorem filling_rotate (i : Fin (digits S m)) (l : ℕ) :
    ∀ᵐ k : Shell l ∂volume, ∀ f : Spins l,
      PrivateMovingCell.fill S hm a l i (vacancyShellIsometry R l k) f =
        spinMix R (PrivateMovingCell.fill S hm a l i k) f := by
  let w := PrivateMovingCell.axis S hm a (ket i)
  have hfill : PrivateMovingCell.fill S hm a l i =ᵐ[volume] x.F.wave l w :=
    PrivateMovingCell.fill_ae S hm a i l
  have hfix : x.F.boost A w = w := (PrivateMovingCell.marked S hm a (ket i)).1 A hA
  have hw := BindingSourceRotation.wave_boost_rest x.F A hA l w
  rw [hfix] at hw
  let hR := (vacancyShellIsometry_measurePreserving R l).quasiMeasurePreserving
  filter_upwards [hfill, hR.ae hfill, hR.ae hw] with k hk hkr hwk f
  have hwf := hwk f
  change x.F.wave l w (vacancyShellIsometry R l k) f =
    spinMix R (x.F.wave l w (vacancyShellIsometry (R).symm l (vacancyShellIsometry R l k))) f at hwf
  have hinv : vacancyShellIsometry (R).symm l (vacancyShellIsometry R l k) = k := by
    funext j
    simp
  rw [congrFun hkr f, hwf, hinv, hk]

private abbrev pair (t : x.H.E) (i : MovingComplement.Index (digits S m)) :=
  (PrivateMovingCell.product S a).split.pair t ((PrivateMovingCell.product S a).basis i)

private def pairIndicator (t : x.H.E) (i : MovingComplement.Index (digits S m))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) : SectionLp S a :=
  indicatorConstLp 2 hs hν (pair S a t i)

private theorem indicator_generator (t : x.H.E) (i : MovingComplement.Index (digits S m))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    orderedRead S hm a (pairIndicator S a t i hs hν) =ᵐ[shellMeasure a.val] fun e =>
      if (physical c a.val e).1 ∈ s then PrivateMovingCell.generatorRead S hm a t i (physical c a.val e)
      else 0 := by
  let B := PrivateMovingBridge.bridge S hm a
  let v : PrivateMovingCell.pairGenerators S a := ⟨pair S a t i, ⟨(t, i), rfl⟩⟩
  have he : PrivateMovingCell.pairRead S hm a v =ᵐ[B.graphMeasure]
      PrivateMovingCell.generatorRead S hm a t i := by
    apply B.ae_graph (measurableSet_eq_fun (PrivateMovingCell.measurable_pairRead S hm a v)
      (PrivateMovingCell.measurable_generatorRead S hm a t i))
    exact ae_of_all _ fun z => (PrivateMovingCell.pairRead_ae S hm a v z).trans
      (PrivateMovingCell.generatorRead_ae S hm a t i z).symm
  exact (PrivateMovingBridge.indicator_read S hm a v hs hν).trans
    ((B.physicalLaw.quasiMeasurePreserving.ae he).mono fun e h =>
      congrArg (fun y : ℂ => if (physical c a.val e).1 ∈ s then y else 0) h)

private theorem generator_rotate (t : x.H.E) (i : MovingComplement.Index (digits S m)) (n l : ℕ) :
    ∀ᵐ q ∂momentumMeasure n a.val.hardCount l, ∀ σ : Spins n, ∀ f : Spins l,
      (∑ k : Fin (2 * i.1.2.2.1 + 1),
        conj (signedSpinEntry a.val (restLift A hA) i.1.2.2.1 k i.1.2.2.2) *
          PrivateMovingCell.generatorRead S hm a (x.F.boost A t) (withMagnetic i k)
            (physical c a.val (sample (tripleRotate R q) σ f))) =
      ∑ η : Spins n, ∑ ρ : Spins l, (spinWeight R σ η * spinWeight R f ρ) *
        PrivateMovingCell.generatorRead S hm a t i (physical c a.val (sample q η ρ)) := by
  let g := restLift A hA
  let d : Fin (digits S m) := ⟨i.1.1, i.2.1⟩
  have ht : ∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n,
      OccupationRead.read x (x.F.boost A t) ⟨n, vacancyShellIsometry R n k, σ⟩ =
        spinMix R (fun η => OccupationRead.read x t ⟨n,k,η⟩) σ :=
    ae_all_iff.mpr fun σ => ae_occupation_iff.mp (occupation_read_rotate x A hA t) ⟨n, σ⟩
  have hf : ∀ᵐ q ∂momentumMeasure n a.val.hardCount l, ∀ f : Spins l,
      PrivateMovingCell.fill S hm a l d (vacancyShellIsometry R l q.2.2) f =
        spinMix R (PrivateMovingCell.fill S hm a l d q.2.2) f :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
      (ν := (volume : Measure (Shell a.val.hardCount)).prod (volume : Measure (Shell l)))).ae
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell a.val.hardCount)))
        (ν := (volume : Measure (Shell l)))).ae (filling_rotate S hm a A hA d l))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht, hf] with q htravel hfill σ f
  let j : Fin (2 * i.1.2.2.1 + 1) := ⟨i.1.2.2.2, i.2.2⟩
  let z : Base := (physical c a.val (sample q σ f)).1
  let z' : Base := (physical c a.val (sample (tripleRotate R q) σ f)).1
  have hz' : z' = vacancyIsometryTotals R z :=
    congrArg Prod.fst (physical_rotate c a.val R (sample q σ f))
  have hdomain : a.val.fibreDomain S.first z'.1 z'.2 ↔ a.val.fibreDomain S.first z.1 z.2 := by
    rw [hz']
    exact fibreDomain_rotate a.val S.first R z
  have henergy : z'.1 = z.1 :=
    (congrArg (fun y : Base => y.1) hz').trans (show (vacancyIsometryTotals R z).1 = z.1 from rfl)
  let jac : ℂ := (MovingHardGeometry.hardMeasure c a.val).halfDensity q.2.1
  let J := i.1.2.2.1
  let M (k r : Fin (2 * J + 1)) := signedSpinEntry a.val g J k r
  let H (k : Fin (2 * J + 1)) := PrivateCellHard.hard c a.val i.1.2.1 J k (shape q.2.1)
  let T (η : Spins n) := OccupationRead.read x t ⟨n,q.1,η⟩
  let F := PrivateMovingCell.fill S hm a l d q.2.2
  let κ := a.val.phase b.b z.1 * jac
  have hhard (k : Fin (2 * J + 1)) :
      PrivateCellHard.hard c a.val i.1.2.1 J k (shape (vacancyShellIsometry R _ q.2.1)) =
        ∑ r, M k r * H r := by
    rw [vacancyShape_isometry]
    exact PrivateCellHard.hard_rotate c a.val g i.1.2.1 J k (shape q.2.1) k.isLt
  have hjac : ((MovingHardGeometry.hardMeasure c a.val).halfDensity
      (vacancyShellIsometry R _ q.2.1) : ℂ) = jac :=
    congrArg Complex.ofReal ((MovingHardGeometry.hardMeasure c a.val).rotate R q.2.1)
  have hfwd (k : Fin (2 * J + 1)) :
      PrivateMovingCell.generatorRead S hm a (x.F.boost A t) (withMagnetic i k)
        (physical c a.val (sample (tripleRotate R q) σ f)) =
      if a.val.fibreDomain S.first z.1 z.2 then
        (κ * (spinMix R T σ * spinMix R F f)) * (∑ r, M k r * H r) else 0 := by
    change (if a.val.fibreDomain S.first z'.1 z'.2 then
      a.val.phase b.b z'.1 *
        (OccupationRead.read x (x.F.boost A t) ⟨n,vacancyShellIsometry R n q.1,σ⟩ *
          (((MovingHardGeometry.hardMeasure c a.val).halfDensity (vacancyShellIsometry R _ q.2.1) : ℂ) *
           PrivateMovingCell.fill S hm a l d (vacancyShellIsometry R l q.2.2) f *
           PrivateCellHard.hard c a.val i.1.2.1 J k (shape (vacancyShellIsometry R _ q.2.1))))
      else 0) = _
    rw [hdomain, henergy, htravel σ, hjac, hfill f, hhard]
    congr 1
    dsimp only [κ, T, F]
    ac_rfl
  have horig (η : Spins n) (ρ : Spins l) :
      PrivateMovingCell.generatorRead S hm a t i (physical c a.val (sample q η ρ)) =
      if a.val.fibreDomain S.first z.1 z.2 then κ * (T η * F ρ) * H j else 0 := by
    change (if a.val.fibreDomain S.first z.1 z.2 then
      a.val.phase b.b z.1 * (T η * (jac * F ρ * H j)) else 0) = _
    congr 1
    dsimp only [κ]
    ac_rfl
  by_cases hz : a.val.fibreDomain S.first z.1 z.2
  · simp only [hfwd, horig, ite_eq_left hz]
    let K := κ * (spinMix R T σ * spinMix R F f)
    calc
      _ = K * (∑ k, conj (M k j) * ∑ r, M k r * H r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change conj (M k j) * (K * ∑ r, M k r * H r) =
          K * (conj (M k j) * ∑ r, M k r * H r)
        ac_rfl
      _ = K * H j := by
        rw [show (∑ k, conj (M k j) * ∑ r, M k r * H r) = H j from
          signedSpin_recover a.val g J j H]
      _ = _ := by
        simp only [K, spinMix, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ρ _ => by ac_rfl
  · simp only [hfwd, horig, ite_eq_right hz, mul_zero, Finset.sum_const_zero]

private def RotationLaw (n l : ℕ) (u : SectionLp S a) : Prop :=
  ∀ᵐ q ∂momentumMeasure n a.val.hardCount l, ∀ σ : Spins n, ∀ f : Spins l,
    orderedRead S hm a (sectionRotate x a.val A hA (digits S m) u)
        (sample (tripleRotate R q) σ f) =
      ∑ η : Spins n, ∑ ρ : Spins l, (spinWeight R σ η * spinWeight R f ρ) *
        orderedRead S hm a u (sample q η ρ)

private theorem indicator_rotate (t : x.H.E) (i : MovingComplement.Index (digits S m))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) (n l : ℕ) :
    RotationLaw S hm a A hA n l (pairIndicator S a t i hs hν) := by
  let g := restLift A hA
  let P := vacancyIsometryTotals (R).symm
  let s' := P ⁻¹' s
  let hp := vacancyIsometryTotals_measurePreserving (R).symm
  have hs' : MeasurableSet s' := hs.preimage hp.measurable
  have hν' : volume s' ≠ ∞ := by
    change volume (P ⁻¹' s) ≠ ∞
    rwa [hp.measure_preimage hs.nullMeasurableSet]
  let w (k : Fin (2 * i.1.2.2.1 + 1)) := conj (signedSpinEntry a.val g i.1.2.2.1 k i.1.2.2.2)
  let I := pairIndicator S a t i hs hν
  let I' (k : Fin (2 * i.1.2.2.1 + 1)) :=
    pairIndicator S a (x.F.boost A t) (withMagnetic i k) hs' hν'
  let K := orderedRead S hm a
  have hrot : sectionRotate x a.val A hA (digits S m) I = ∑ k, w k • I' k :=
    sectionRotate_pairIndicator (N := fun _ => digits S m) (first := S.first)
      x a (positive S m) A hA t i hs hν
  have hcoeff : K (sectionRotate x a.val A hA (digits S m) I) =ᵐ[shellMeasure a.val] fun e =>
      ∑ k, w k * (if (physical c a.val e).1 ∈ s' then
        PrivateMovingCell.generatorRead S hm a (x.F.boost A t) (withMagnetic i k) (physical c a.val e)
      else 0) := by
    rw [hrot, map_sum]
    simp only [map_smul]
    have hk (k : Fin (2 * i.1.2.2.1 + 1)) :
        (w k • K (I' k)) =ᵐ[shellMeasure a.val] fun e =>
          w k * (if (physical c a.val e).1 ∈ s' then
            PrivateMovingCell.generatorRead S hm a (x.F.boost A t) (withMagnetic i k) (physical c a.val e)
          else 0) :=
      (Lp.coeFn_smul _ _).trans
        ((indicator_generator S hm a (x.F.boost A t) (withMagnetic i k) hs' hν').mono
          fun e h => congrArg (w k * ·) h)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k => w k • K (I' k)),
      ae_all_iff.mpr hk] with e he hk
    exact he.trans (Finset.sum_congr rfl fun k _ => hk k)
  have hμ := (tripleRotate_preserving R n a.val.hardCount l).quasiMeasurePreserving
  unfold RotationLaw
  filter_upwards [hμ.ae (ae_sample hcoeff n l),
    ae_sample (indicator_generator S hm a t i hs hν) n l,
    generator_rotate S hm a A hA t i n l] with q hleft hright hgen σ f
  rw [hleft σ f]
  let z := (physical c a.val (sample q σ f)).1
  have hbase : (physical c a.val (sample (tripleRotate R q) σ f)).1 =
      vacancyIsometryTotals R z := congrArg Prod.fst (physical_rotate c a.val R (sample q σ f))
  have hmask : (physical c a.val (sample (tripleRotate R q) σ f)).1 ∈ s' ↔ z ∈ s := by
    rw [hbase]
    change P (vacancyIsometryTotals R z) ∈ s ↔ z ∈ s
    rcases z with ⟨E, Q⟩
    simp [P, vacancyIsometryTotals]
  have hread (η : Spins n) (ρ : Spins l) :
      K I (sample q η ρ) = if z ∈ s then
        PrivateMovingCell.generatorRead S hm a t i (physical c a.val (sample q η ρ)) else 0 :=
    hright η ρ
  change _ = ∑ η : Spins n, ∑ ρ : Spins l,
    (spinWeight R σ η * spinWeight R f ρ) * K I (sample q η ρ)
  simp only [hread, hmask]
  by_cases hz : z ∈ s
  · simpa only [ite_eq_left hz, w, g] using hgen σ f
  · simp only [ite_eq_right hz, mul_zero, Finset.sum_const_zero]

private def rotationSubmodule (n l : ℕ) : Submodule ℂ (SectionLp S a) where
  carrier := {u | RotationLaw S hm a A hA n l u}
  zero_mem' := by
    have h := ae_sample (Lp.coeFn_zero ℂ 2 (shellMeasure a.val)) n l
    let K := orderedRead S hm a
    let L : SectionLp S a →L[ℂ] Lp ℂ 2 (shellMeasure a.val) :=
      K.comp (sectionRotate x a.val A hA (digits S m))
    change ∀ᵐ q ∂momentumMeasure n a.val.hardCount l, ∀ σ : Spins n, ∀ f : Spins l,
      L 0 (sample (tripleRotate R q) σ f) =
        ∑ η : Spins n, ∑ ρ : Spins l, (spinWeight R σ η * spinWeight R f ρ) * K 0 (sample q η ρ)
    simp only [map_zero]
    filter_upwards [h, (tripleRotate_preserving R n a.val.hardCount l).quasiMeasurePreserving.ae h]
      with q hq hr σ f
    simp only [hq, hr, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  add_mem' := by
    intro u v hu hv
    let K := orderedRead S hm a
    let L : SectionLp S a →L[ℂ] Lp ℂ 2 (shellMeasure a.val) :=
      K.comp (sectionRotate x a.val A hA (digits S m))
    have hl := (tripleRotate_preserving R n a.val.hardCount l).quasiMeasurePreserving.ae
      (ae_sample (Lp.coeFn_add (L u) (L v)) n l)
    have hk := ae_sample (Lp.coeFn_add (K u) (K v)) n l
    change RotationLaw S hm a A hA n l (u + v)
    filter_upwards [hu, hv, hl, hk] with q hu hv hl hk σ f
    change L (u + v) (sample (tripleRotate R q) σ f) = _
    have hu' := hu σ f
    have hv' := hv σ f
    change L u (sample (tripleRotate R q) σ f) = _ at hu'
    change L v (sample (tripleRotate R q) σ f) = _ at hv'
    rw [map_add L, hl σ f, Pi.add_apply, hu', hv']
    change _ = ∑ η, ∑ ρ, _ * K (u + v) (sample q η ρ)
    simp only [map_add K, hk, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rfl
  smul_mem' := by
    intro z u hu
    let K := orderedRead S hm a
    let L : SectionLp S a →L[ℂ] Lp ℂ 2 (shellMeasure a.val) :=
      K.comp (sectionRotate x a.val A hA (digits S m))
    have hl := (tripleRotate_preserving R n a.val.hardCount l).quasiMeasurePreserving.ae
      (ae_sample (Lp.coeFn_smul z (L u)) n l)
    have hk := ae_sample (Lp.coeFn_smul z (K u)) n l
    change RotationLaw S hm a A hA n l (z • u)
    filter_upwards [hu, hl, hk] with q hu hl hk σ f
    change L (z • u) (sample (tripleRotate R q) σ f) = _
    have hu' := hu σ f
    change L u (sample (tripleRotate R q) σ f) = _ at hu'
    rw [map_smul L, hl σ f, Pi.smul_apply, hu']
    change _ = ∑ η, ∑ ρ, _ * K (z • u) (sample q η ρ)
    simp only [map_smul K, hk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ρ _ => by ac_rfl

private theorem rotationSubmodule_closed (n l : ℕ) :
    IsClosed (rotationSubmodule S hm a A hA n l : Set (SectionLp S a)) := by
  let K := orderedRead S hm a
  let L := K.comp (sectionRotate x a.val A hA (digits S m))
  apply IsSeqClosed.isClosed
  intro u v hu hv
  have hl : Tendsto (fun k => L (u k)) atTop (𝓝 (L v)) :=
    L.continuous.continuousAt.tendsto.comp hv
  obtain ⟨φ, hφ, hleft⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hr : Tendsto (fun k => K (u (φ k))) atTop (𝓝 (K v)) :=
    K.continuous.continuousAt.tendsto.comp (hv.comp hφ.tendsto_atTop)
  obtain ⟨ψ, hψ, hright⟩ := (tendstoInMeasure_of_tendsto_Lp hr).exists_seq_tendsto_ae
  have he (k : ℕ) : RotationLaw S hm a A hA n l (u (φ (ψ k))) := hu (φ (ψ k))
  have hrot := (tripleRotate_preserving R n a.val.hardCount l).quasiMeasurePreserving.ae
    (ae_sample hleft n l)
  change RotationLaw S hm a A hA n l v
  filter_upwards [hrot, ae_sample hright n l, ae_all_iff.mpr he] with q hl hr he σ f
  have hs : Tendsto (fun k => ∑ η : Spins n, ∑ ρ : Spins l, (spinWeight R σ η * spinWeight R f ρ) *
      K (u (φ (ψ k))) (sample q η ρ)) atTop (𝓝 (∑ η : Spins n, ∑ ρ : Spins l,
        (spinWeight R σ η * spinWeight R f ρ) * K v (sample q η ρ))) :=
    tendsto_finsetSum _ fun η _ => tendsto_finsetSum _ fun ρ _ =>
      tendsto_const_nhds.mul (hr η ρ)
  exact tendsto_nhds_unique ((hl σ f).comp hψ.tendsto_atTop)
    (hs.congr fun k => (he k σ f).symm)

private theorem ordered_rotate (u : SectionLp S a) (n l : ℕ) : RotationLaw S hm a A hA n l u := by
  let G := rotationSubmodule S hm a A hA n l
  have hG := rotationSubmodule_closed S hm a A hA n l
  change u ∈ G
  refine Lp.induction (by simp) (fun v => v ∈ G) ?_ ?_ hG u
  · intro v s hs hν
    let I := indicatorMap (E := (PrivateMovingCell.product S a).internal.E) hs hν.ne
    let V := G.comap I.toLinearMap
    have hV : IsClosed (V : Set (PrivateMovingCell.product S a).internal.E) :=
      hG.preimage I.continuous
    let W := PrivateMovingCell.pairGenerators S a
    have hgen : W ⊆ (V : Set (PrivateMovingCell.product S a).internal.E) := by
      rintro _ ⟨⟨t,i⟩,rfl⟩
      exact indicator_rotate S hm a A hA t i hs hν.ne n l
    exact closure_minimal (Submodule.span_le.mpr hgen) hV
      (PrivateMovingCell.dense_pairGenerators S a v)
  · intro f g _ _ _ hf hg
    exact G.add_mem hf hg

/-- The actual extracted raw coefficients rotate by both finite spin matrices
after the inverse rotation of the travel, hard, and filling momenta. -/
theorem raw_rotate (v v' : MovingCellCoefficients.State a.val c S.first (digits S m))
    (hv : MovingCellSections.curry x v' = sectionRotate x a.val A hA (digits S m)
      (MovingCellSections.curry x v)) (n l : ℕ) :
    ∀ᵐ q ∂momentumMeasure n a.val.hardCount l, ∀ t : Spins n, ∀ f : Spins l,
      PrivateMovingBridge.raw S hm a v' n l q t f =
        ∑ η : Spins n, ∑ ρ : Spins l, (spinWeight R t η * spinWeight R f ρ) *
          PrivateMovingBridge.raw S hm a v n l (tripleRotate (R).symm q) η ρ := by
  have hinv (q : Momenta n a.val.hardCount l) : tripleRotate R (tripleRotate (R).symm q) = q := by
    rcases q with ⟨t,k,f⟩
    simp only [tripleRotate, shellRotate_inverse]
  have hμ := (tripleRotate_preserving (R).symm n a.val.hardCount l).quasiMeasurePreserving
  have hl (u : MovingCellCoefficients.State a.val c S.first (digits S m)) :
      ∀ᵐ q ∂momentumMeasure n a.val.hardCount l, ∀ t : Spins n, ∀ f : Spins l,
        PrivateMovingBridge.raw S hm a u n l q t f =
          orderedRead S hm a (MovingCellSections.curry x u) (sample q t f) :=
    ae_all_iff.mpr fun t => ae_all_iff.mpr fun f =>
      (PrivateMovingBridge.raw_ae S hm a u t f).trans
        (Filter.EventuallyEq.symm (ae_shell_iff.mp
          (PrivateMovingBridge.orderedRead_ae S hm a (MovingCellSections.curry x u)) n l t f))
  filter_upwards [hl v', hμ.ae (hl v),
    hμ.ae (ordered_rotate S hm a A hA (MovingCellSections.curry x v) n l)] with q hleft hr hrot t f
  rw [hleft t f, hv]
  have he := hrot t f
  rw [hinv q] at he
  rw [he]
  exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ρ _ =>
    congrArg ((spinWeight R t η * spinWeight R f ρ) * ·) (hr η ρ).symm

end QG.Scalar.Binding.PrivateMovingRotate
