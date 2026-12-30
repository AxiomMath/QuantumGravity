import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.PhaseSpace.Spectator

/-! The physical polygon read on the packed carrier, with the joint
carrier energy and momentum measured in the original Fock wave. -/

noncomputable section

open Filter MeasureTheory Set
open MeasureTheory.Measure (QuasiMeasurePreserving)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonRead

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open QG.Canonical.PolygonView
open QG.Scalar.Scattering (assembleFockOperator assembleFockOperator_wave
  fock_sector_diagonal_hasSum sectorInner_diag_re)

variable {c : Constants} {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  (P : QG.Canonical.BH.IdleLaw.Opening B s)

abbrev Slot := QG.ScalarModel.BH.IdleLaw.Slot

abbrev Base := Mat3 × Space3 × ℝ × Shape41
abbrev Coefficients := Lp x.H.E 2 (QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ)

/-- The supplied packed slot spaces have their coefficient norms in the
original product measure. The insertion acts on their full Hilbert sum. -/
structure Insertion where
  space : Slot → Hilbert
  put : lp (fun z => (space z).E) 2 →ₗᵢ[ℂ] x.H.E
  read : ∀ z, (space z).E →ₗᵢ[ℂ] Coefficients P

namespace Insertion

variable {P} (D : Insertion P)

private def slotIso (z : Slot) : (D.space z).E →ₗᵢ[ℂ] lp (fun z => (D.space z).E) 2 where
  toLinearMap := lp.lsingle (E := fun z => (D.space z).E) 2 z
  norm_map' u := by
    change ‖lp.single (E := fun z => (D.space z).E) 2 z u‖ = ‖u‖
    exact lp.norm_single (E := fun z => (D.space z).E) (by norm_num : 0 < (2 : ℝ≥0∞)) z u

def slotInsertion (z : Slot) : (D.space z).E →ₗᵢ[ℂ] x.H.E :=
  D.put.comp (slotIso D z)

private def pull := D.put.toContinuousLinearMap.adjoint

def view (z : Slot) : x.H.E →L[ℂ] Coefficients P :=
  (D.read z).toContinuousLinearMap.comp ((lp.evalCLM ℂ (fun z => (D.space z).E) 2 z).comp D.pull)

def focus : Op x.H :=
  D.put.toContinuousLinearMap.comp D.pull

def part (z : Slot) : Op x.H :=
  (D.slotInsertion z).toContinuousLinearMap.comp (D.slotInsertion z).toContinuousLinearMap.adjoint

private theorem leftInverse {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (V : K →ₗᵢ[ℂ] x.H.E) (u : K) :
    V.toContinuousLinearMap.adjoint (V u) = u := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact V.inner_map_map _ _

private theorem projection_of_isometry {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (V : K →ₗᵢ[ℂ] x.H.E) :
    Body.project (V.toContinuousLinearMap.comp V.toContinuousLinearMap.adjoint) := by
  constructor
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · ext v
    change V (V.toContinuousLinearMap.adjoint (V (V.toContinuousLinearMap.adjoint v))) =
      V (V.toContinuousLinearMap.adjoint v)
    rw [leftInverse V]

theorem focus_projection : Body.project D.focus :=
  projection_of_isometry D.put

theorem part_projection (z : Slot) : Body.project (D.part z) :=
  projection_of_isometry (D.slotInsertion z)

private theorem slot_adjoint (z : Slot) (v : x.H.E) :
    (D.slotInsertion z).toContinuousLinearMap.adjoint v = D.pull v z := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (ContinuousLinearMap.adjoint_inner_right D.put.toContinuousLinearMap
    (lp.single (E := fun z => (D.space z).E) 2 z u) v).symm.trans
    (lp.inner_single_left z u (D.pull v))

theorem part_apply (z : Slot) (v : x.H.E) :
    D.part z v = D.slotInsertion z (D.pull v z) := by
  change D.slotInsertion z ((D.slotInsertion z).toContinuousLinearMap.adjoint v) = _
  rw [slot_adjoint]

theorem parts_apart : Pairwise (fun z z' => D.part z * D.part z' = 0) := by
  intro z z' h
  ext v
  change D.part z (D.part z' v) = 0
  rw [part_apply, part_apply]
  change D.slotInsertion z ((D.put.toContinuousLinearMap.adjoint
    (D.put (lp.single (E := fun z => (D.space z).E) 2 z' (D.pull v z')))) z) = 0
  rw [leftInverse D.put, lp.single_apply_ne 2 z' _ h, map_zero]

theorem parts_sum (v : x.H.E) : HasSum (fun z => D.part z v) (D.focus v) := by
  have hs := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (D.pull v)).mapL
    D.put.toContinuousLinearMap
  exact hs.congr_fun fun z => D.part_apply z v

theorem view_total (v : x.H.E) : HasSum (fun z => ‖D.view z v‖^2) (‖D.focus v‖^2) := by
  have hs := (lp.hasSum_norm (p := 2) (by norm_num) (D.pull v))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  change HasSum (fun z => ‖D.read z (D.pull v z)‖^2) (‖D.put (D.pull v)‖^2)
  simpa only [LinearIsometry.norm_map] using hs

end Insertion

section Chart

variable {μ : Measure Mat3} {shape : Shape41 → Order} (A : Chart s μ shape)

def rowCharge (a : Row) : Four := (a.energy, a.momentum)

def carrierCharge {n : ℕ} (k : Shell n) (σ : Spins n) : Four :=
  (carrierE c (r s.1) k σ, carrierP c (r s.1) k σ)

/-- On the actual ordered legs the charge of the selected clock
particles is the row energy and momentum, including the scalar leg. -/
theorem chart_charge_of_indices {n : ℕ} {k : Shell n} {σ : Spins n} {a : Row}
    (i : Fin 16 ↪ Fin n) (l : Option (Fin n)) (ha : a ∈ A.domain l.isSome)
    (hLeg : ∀ j, σ (i j) ≠ sc ∧ c.length • k (i j) = (A.momenta a).1 j)
    (hScalar : match l with
      | none => a.scalar = 0
      | some j => σ j = sc ∧ c.length • k j = a.scalar)
    (hIndices : {j | j ∈ clockParticles c (r s.1) k σ} =
      Set.range i ∪ {j | l = some j}) :
    carrierCharge (c := c) (s := s) k σ = rowCharge a := by
  have hTT (j : Fin 16) : frequency c (k (i j)) = ‖(A.momenta a).1 j‖ := by
    rw [← (hLeg j).2, norm_smul, Real.norm_of_nonneg (show 0 ≤ c.length from Real.sqrt_nonneg _)]
    rfl
  cases l with
  | none =>
    have hSet : clockParticles c (r s.1) k σ = Finset.univ.map i := by
      ext j
      change j ∈ {j | j ∈ clockParticles c (r s.1) k σ} ↔ _
      rw [hIndices]
      simp
    apply Prod.ext
    · change (∑ j ∈ clockParticles c (r s.1) k σ, frequency c (k j)) = a.energy
      rw [hSet, Finset.sum_map]
      simp_rw [hTT]
      simpa only [Chart.momenta, coordinates, hScalar, norm_zero, add_zero] using A.charge ha
    · change c.length • (∑ j ∈ clockParticles c (r s.1) k σ, k j) = a.momentum
      rw [hSet, Finset.sum_map, Finset.smul_sum]
      simp_rw [fun j => (hLeg j).2]
      simpa only [Chart.momenta, coordinates, hScalar, add_zero] using A.momentum ha
  | some l =>
    have hn : l ∉ Finset.univ.map i := by
      intro hl
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hl
      exact (hLeg j).1 hScalar.1
    have hSet : clockParticles c (r s.1) k σ = insert l (Finset.univ.map i) := by
      ext j
      change j ∈ {j | j ∈ clockParticles c (r s.1) k σ} ↔ _
      rw [hIndices]
      simp
    have hS : frequency c (k l) = ‖a.scalar‖ := by
      rw [← hScalar.2, norm_smul, Real.norm_of_nonneg (show 0 ≤ c.length from Real.sqrt_nonneg _)]
      rfl
    apply Prod.ext
    · change (∑ j ∈ clockParticles c (r s.1) k σ, frequency c (k j)) = a.energy
      rw [hSet, Finset.sum_insert hn, Finset.sum_map, add_comm, hS]
      simpa only [hTT, Chart.momenta, coordinates] using A.charge ha
    · change c.length • (∑ j ∈ clockParticles c (r s.1) k σ, k j) = a.momentum
      rw [hSet, Finset.sum_insert hn, Finset.sum_map, smul_add, Finset.smul_sum, add_comm, hScalar.2]
      simp_rw [fun j => (hLeg j).2]
      exact A.momentum ha

/-- Exact chart push-forward, in the momenta of the ordered TT legs
and the optional scalar. -/
theorem chart_lintegral {odd : Bool} (g : CarrierMomenta → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ a, g (A.momenta a) ∂((rows μ odd).restrict (A.domain odd)).withDensity
      (fun a => ENNReal.ofReal (jacobian shape A.scale A.density a)) =
    ∫⁻ q, g q ∂(momenta odd).restrict (A.momenta '' A.domain odd) := by
  obtain ⟨_, _, h⟩ := A.changeOfVariables
  rw [show (momenta odd).restrict (A.momenta '' A.domain odd) = _ from (h odd).2.symm]
  exact (lintegral_map hg (A.measurable odd).2.2).symm

end Chart

section CarrierEvent

private theorem measurable_clockGroup (σ : Component) :
    MeasurableSet {k : Space3 | clockGroup (r s.1) σ (frequency c k)} := by
  have hF : Measurable (frequency c) := by unfold frequency; fun_prop
  by_cases h : σ = sc
  · have he : {k : Space3 | clockGroup (r s.1) σ (frequency c k)} =
        frequency c ⁻¹' Icc ((r s.1) ^ (54/100 : ℝ)) ((r s.1) ^ (56/100 : ℝ)) := by
      ext k
      simp [clockGroup, h]
    rw [he]
    exact hF measurableSet_Icc
  · have he : {k : Space3 | clockGroup (r s.1) σ (frequency c k)} =
        frequency c ⁻¹' Ioi ((r s.1) ^ (4/5 : ℝ)) := by
      ext k
      simp [clockGroup, h]
    rw [he]
    exact hF measurableSet_Ioi

theorem carrierCharge_measurable {n : ℕ} (σ : Spins n) :
    Measurable (fun k => carrierCharge (c := c) (s := s) k σ) := by
  have h (i : Fin n) : MeasurableSet {k : Shell n | clockGroup (r s.1) (σ i) (frequency c (k i))} := by
    exact (measurable_pi_apply (X := fun _ : Fin n => Space3) i)
      (measurable_clockGroup (c := c) (s := s) (σ i))
  unfold carrierCharge carrierE carrierP clockParticles
  simp only [Finset.sum_filter]
  apply Measurable.prodMk
  · apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (h i) (by unfold frequency; fun_prop) measurable_const
  · exact (show Measurable (fun _ : Shell n => c.length) from measurable_const).smul
      (Finset.measurable_sum _ fun i _ =>
      Measurable.ite (h i) (measurable_pi_apply i) measurable_const)

private theorem carrierCharge_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Shell n) (σ : Spins n) :
    carrierCharge (c := c) (s := s) (k ∘ π) (σ ∘ π) = carrierCharge (c := c) (s := s) k σ := by
  unfold carrierCharge carrierE carrierP clockParticles
  simp only [Finset.sum_filter, Function.comp_apply]
  apply Prod.ext
  · exact Equiv.sum_comp π (fun i => if clockGroup (r s.1) (σ i) (frequency c (k i))
      then frequency c (k i) else 0)
  · exact congrArg (fun v : Space3 => c.length • v)
      (Equiv.sum_comp π (fun i => if clockGroup (r s.1) (σ i) (frequency c (k i))
        then k i else 0))

private theorem carrierCharge_spin {n : ℕ} (k : Shell n) (σ τ : Spins n)
    (h : ∀ i, σ i = sc ↔ τ i = sc) :
    carrierCharge (c := c) (s := s) k σ = carrierCharge (c := c) (s := s) k τ := by
  suffices clockParticles c (r s.1) k σ = clockParticles c (r s.1) k τ by
    simp only [carrierCharge, carrierE, carrierP, this]
  apply Finset.ext
  intro i
  simp [clockParticles, clockGroup, Ne, h]

private def masked (S : Set Four) {n : ℕ} (g : Sector n) : Sector n :=
  fun k σ => if carrierCharge (c := c) (s := s) k σ ∈ S then g k σ else 0

private theorem masked_valid {S : Set Four} (hs : MeasurableSet S) {n : ℕ} {g : Sector n}
    (hg : SymmetricSector g) : SymmetricSector (masked (c := c) (s := s) S g) := by
  refine ⟨fun σ => ?_, fun π => ?_, ?_⟩
  · exact (hg.1 σ).indicator ((carrierCharge_measurable (c := c) (s := s) σ) hs).nullMeasurableSet
  · filter_upwards [hg.2.1 π] with k hk σ
    simp only [masked, carrierCharge_perm, hk]
  · filter_upwards [hg.2.2] with k hk σ i
    have hTensor (l m : Axis) :
        carrierCharge (c := c) (s := s) k (Function.update σ i (tt l m)) =
        carrierCharge (c := c) (s := s) k (Function.update σ i (tt 0 0)) := by
      apply carrierCharge_spin
      intro j
      by_cases hj : j = i
      · subst j
        simp [tt, sc]
      · simp [Function.update_of_ne hj]
    by_cases h : carrierCharge (c := c) (s := s) k (Function.update σ i (tt 0 0)) ∈ S
    · simpa only [Screen, masked, hTensor, ite_eq_left h] using hk σ i
    · simp [Screen, masked, hTensor, h]

private theorem masked_bound {S : Set Four} (hs : MeasurableSet S) {n : ℕ} {g : Sector n}
    (hg : SymmetricSector g) :
    (sectorInner (masked (c := c) (s := s) S g) (masked (c := c) (s := s) S g)).re ≤
      (1 : ℝ)^2 * (sectorInner g g).re := by
  rw [one_pow, one_mul, sectorInner_diag_re, sectorInner_diag_re]
  apply integral_mono
  · exact integrable_finsetSum _ fun σ _ => ((masked_valid hs hg).1 σ).integrable_norm_pow (by decide)
  · exact integrable_finsetSum _ fun σ _ => (hg.1 σ).integrable_norm_pow (by decide)
  intro k
  exact Finset.sum_le_sum fun σ _ => by
    by_cases h : carrierCharge (c := c) (s := s) k σ ∈ S <;> simp [masked, h]

private def sectors (x : Realized c) : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem masked_add (S : Set Four) (n : ℕ) (u v : x.H.E) :
    masked (c := c) (s := s) S (x.F.wave n (u + v)) =ᵐ[volume]
      masked (c := c) (s := s) S (x.F.wave n u) + masked (c := c) (s := s) S (x.F.wave n v) := by
  filter_upwards [(sectors x).wave_add n u v] with k hk
  funext σ
  by_cases h : carrierCharge (c := c) (s := s) k σ ∈ S
  · simpa only [sectors, masked, Pi.add_apply, Pi.smul_apply, h, ite_true] using congrFun hk σ
  · simp [masked, h]

private theorem masked_smul (S : Set Four) (n : ℕ) (a : ℂ) (u : x.H.E) :
    masked (c := c) (s := s) S (x.F.wave n (a • u)) =ᵐ[volume]
      a • masked (c := c) (s := s) S (x.F.wave n u) := by
  filter_upwards [(sectors x).wave_smul n a u] with k hk
  funext σ
  by_cases h : carrierCharge (c := c) (s := s) k σ ∈ S
  · simpa only [sectors, masked, Pi.add_apply, Pi.smul_apply, h, ite_true] using congrFun hk σ
  · simp [masked, h]

/-- The joint carrier event is multiplication in the original Cartesian
Fock representation, using the scalar/TT clock selector in each sector. -/
def jointCut {S : Set Four} (hs : MeasurableSet S) : Op x.H :=
  assembleFockOperator x.F (fun n v => masked (c := c) (s := s) S (x.F.wave n v))
    (fun n v => masked_valid hs (x.F.valid n v)) (fun n v => masked_bound hs (x.F.valid n v))
    (masked_add S) (masked_smul S) zero_le_one

theorem jointCut_wave {S : Set Four} (hs : MeasurableSet S) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (jointCut (s := s) hs v) k σ =
      if carrierCharge (c := c) (s := s) k σ ∈ S then x.F.wave n v k σ else 0 :=
  (assembleFockOperator_wave x.F _ _ _ _ _ zero_le_one n v).mono fun _ h => congrFun h

theorem jointCut_sector_sum {S : Set Four} (hs : MeasurableSet S) (v : x.H.E) :
    HasSum (fun n => ∫ k : Shell n, ∑ σ : Spins n,
      if carrierCharge (c := c) (s := s) k σ ∈ S then ‖x.F.wave n v k σ‖^2 else 0)
      (‖jointCut (s := s) hs v‖^2) := by
  apply (fock_sector_diagonal_hasSum x.F _).congr_fun
  intro n
  rw [sectorInner_diag_re]
  apply integral_congr_ae
  filter_upwards [jointCut_wave (s := s) hs n v] with k hk
  apply Finset.sum_congr rfl
  intro σ _
  rw [hk]
  by_cases h : carrierCharge (c := c) (s := s) k σ ∈ S <;> simp [h]

end CarrierEvent

private def carrierPrefix (c : Constants) (odd : Bool) (p : CarrierMomenta) :
    Shell (16 + scalarCount odd) :=
  Fin.append (fun j => c.length⁻¹ • p.1 j) (fun _ => c.length⁻¹ • p.2)

private theorem carrierPrefix_qmp (c : Constants) (odd : Bool) :
    QuasiMeasurePreserving (carrierPrefix c odd) (momenta odd) volume := by
  have hc : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
  have hscale (d : ℕ) : QuasiMeasurePreserving (fun k : Shell d => c.length⁻¹ • k) volume volume :=
    Measure.quasiMeasurePreserving_smul _ (inv_ne_zero hc)
  cases odd with
  | false =>
    have hp : QuasiMeasurePreserving (Prod.fst : CarrierMomenta → Shell 16)
        (momenta false) volume := by
      change QuasiMeasurePreserving Prod.fst
        ((volume : Measure (Shell 16)).prod (Measure.dirac (0 : Space3))) volume
      exact Measure.quasiMeasurePreserving_fst
    have he : carrierPrefix c false = fun p => c.length⁻¹ • p.1 := by
      funext p i
      exact Fin.append_left _ _ i
    rw [he]
    exact (hscale 16).comp hp
  | true =>
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Space3)
    have he : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piUnique (fun _ : Fin 1 => Space3)).symm e
    have hp : MeasurePreserving
        (fun p : CarrierMomenta => Fin.append p.1 (e.symm p.2)) (momenta true) volume :=
      (QG.Scalar.Scattering.fin_append_volume_preserving (V := Space3) 16 1).comp
        ((MeasurePreserving.id (volume : Measure (Shell 16))).prod he)
    have hprefix : carrierPrefix c true =
        (fun k : Shell 17 => c.length⁻¹ • k) ∘ (fun p => Fin.append p.1 (e.symm p.2)) := by
      funext p i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [carrierPrefix, scalarCount, Pi.smul_apply]
      · intro j
        change Fin 1 at j
        have hscalar : e.symm p.2 j = p.2 := by
          rw [Subsingleton.elim j (default : Fin 1)]
          exact e.apply_symm_apply p.2
        change Fin.append (fun l : Fin 16 => c.length⁻¹ • p.1 l) (fun _ : Fin 1 => c.length⁻¹ • p.2)
          (Fin.natAdd 16 j) = c.length⁻¹ • Fin.append p.1 (e.symm p.2) (Fin.natAdd 16 j)
        rw [Fin.append_right, Fin.append_right, hscalar]
    rw [hprefix]
    exact (hscale 17).comp hp.quasiMeasurePreserving

/-- Ordered insertion preserves Cartesian null sets, including the even
sector where the optional scalar has its zero-momentum atom. -/
theorem ordered_sampling (c : Constants) (odd : Bool) (n : ℕ) (t : Set CarrierMomenta) :
    QuasiMeasurePreserving
      (fun p : CarrierMomenta × Shell n => insertMomenta c odd p.1 p.2)
      (((momenta odd).restrict t).prod volume) volume := by
  let : SFinite (momenta odd) := by
    cases odd
    · change SFinite ((volume : Measure (Shell 16)).prod (Measure.dirac (0 : Space3)))
      infer_instance
    · change SFinite ((volume : Measure (Shell 16)).prod (volume : Measure Space3))
      infer_instance
  have h := MeasureTheory.QuasiMeasurePreserving.prodMap (carrierPrefix_qmp c odd)
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving
  have hfull : QuasiMeasurePreserving (fun p : CarrierMomenta × Shell n =>
      insertMomenta c odd p.1 p.2) ((momenta odd).prod volume) volume :=
    (QG.Scalar.Scattering.fin_append_volume_preserving (V := Space3)
      (16 + scalarCount odd) n).quasiMeasurePreserving.comp h
  exact hfull.mono_left (Measure.absolutelyContinuous_of_le
    (Measure.prod_mono Measure.restrict_le_self le_rfl))

section Ordered
variable {μ : Measure Mat3} {shape : Shape41 → Order} (A : Chart s μ shape)

def jacobianWeight (a : Row) : ℝ≥0∞ :=
  ENNReal.ofReal (jacobian shape A.scale A.density a)

theorem jacobian_pos {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    0 < jacobian shape A.scale A.density a := by
  obtain ⟨δ, hδ, h⟩ := A.changeOfVariables
  obtain ⟨hd, hderiv⟩ := (h odd).1 a ha
  have hscale := (A.regular odd a ha).2.2.2.2.2.2.2.2.1
  exact div_pos (mul_pos hd (pow_pos hscale _)) (hδ.trans_le hderiv)

theorem chart_factor_pos {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) (n : ℕ) :
    0 < A.factor c odd n a := by
  have hj := jacobian_pos A ha
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hN : 0 < (((16 + scalarCount odd + n).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact Real.sqrt_pos.2 (div_pos (mul_pos (div_pos hN hn) hj) (pow_pos hl _))

/-- The literal chart transports null exceptional sets from ordered momenta
back to the chart rows. Positivity removes the Jacobian weight on its domain. -/
theorem chart_pull_ae {odd : Bool}
    (hj : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    {q : CarrierMomenta → Prop}
    (h : ∀ᵐ p ∂(momenta odd).restrict (A.momenta '' A.domain odd), q p) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → q (A.momenta a) := by
  have jac : ∀ᵐ a ∂(rows μ odd).restrict (A.domain odd), jacobianWeight A a ≠ 0 :=
    (ae_restrict_mem (A.measurableDomain odd)).mono fun _ ha =>
      (ENNReal.ofReal_pos.mpr (jacobian_pos A ha)).ne'
  obtain ⟨_, _, hmap⟩ := A.changeOfVariables
  have hp : MeasurePreserving A.momenta (((rows μ odd).restrict (A.domain odd)).withDensity
      (jacobianWeight A)) ((momenta odd).restrict (A.momenta '' A.domain odd)) :=
    ⟨(A.measurable odd).2.2, (hmap odd).2⟩
  exact (ae_restrict_iff' (A.measurableDomain odd)).mp
    ((withDensity_absolutelyContinuous' hj jac).ae_le (hp.quasiMeasurePreserving.ae h))

/-- The inverse chart transports almost-everywhere row identities to the
ordered momentum image with its original restricted measure. -/
theorem chart_push_ae {odd : Bool} {q : Row → Prop}
    (h : ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → q a) :
    ∀ᵐ p ∂(momenta odd).restrict (A.momenta '' A.domain odd), q (A.read odd p) := by
  let ν := ((rows μ odd).restrict (A.domain odd)).withDensity (jacobianWeight A)
  have ha : ∀ᵐ a ∂ν, a ∈ A.domain odd :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (A.measurableDomain odd))
  have hleft : A.read odd ∘ A.momenta =ᵐ[ν] id :=
    ha.mono fun _ hx => A.recovers hx
  obtain ⟨_, _, hmap⟩ := A.changeOfVariables
  have hm : Measure.map A.momenta ν = (momenta odd).restrict (A.momenta '' A.domain odd) :=
    (hmap odd).2
  have hp : MeasurePreserving (A.read odd) ((momenta odd).restrict (A.momenta '' A.domain odd)) ν := by
    refine ⟨(A.measurable odd).2.1, ?_⟩
    have hmeas : Measurable A.momenta := (A.measurable odd).2.2
    rw [← hm, Measure.map_map (A.measurable odd).2.1 hmeas,
      Measure.map_congr hleft, Measure.map_id]
  exact hp.quasiMeasurePreserving.ae ((withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_iff' (A.measurableDomain odd)).mpr h))

def coordinatesOnly (a : Row) : Base :=
  (a.frame, a.momentum, a.energy, a.shape)

def IsOccupied (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → Occupied A c k σ

def orderedWave (odd : Bool) (n : ℕ) (v : x.H.E) (p : CarrierMomenta) (k : Shell n)
    (j : Spins n) (τ : Fin 16 → Axis × Axis) : ℂ :=
  x.F.wave (16 + scalarCount odd + n) v (insertMomenta c odd p k) (insertSpins odd τ j)

def OrderedEq (v u : x.H.E) : Prop :=
  ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      orderedWave odd n v (A.momenta a) k j τ = orderedWave odd n u (A.momenta a) k j τ

def OrderedMomentumEq (v u : x.H.E) : Prop :=
  ∀ odd, ∀ᵐ p ∂(momenta odd).restrict (A.momenta '' A.domain odd),
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      orderedWave odd n v p k j τ = orderedWave odd n u p k j τ

theorem orderedMomentumEq_of_rows {v u : x.H.E} (h : OrderedEq A v u) :
    OrderedMomentumEq A v u := by
  intro odd
  filter_upwards [chart_push_ae A (h odd), ae_restrict_mem (A.measurable odd).1] with p hp hmem
  have hright : A.momenta (A.read odd p) = p := A.rightInverse odd hmem
  simpa only [hright] using hp

/-- Measurability of the chart density and reconstruction from ordered
samples on the occupied symmetric Fock space. -/
structure OrderedCoordinates : Prop where
  jacobianMeasurable : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))
  determines : ∀ (v u : x.H.E), IsOccupied A v → IsOccupied A u → OrderedMomentumEq A v u → v = u

theorem orderedCut_wave (C : OrderedCoordinates (c := c) (x := x) A)
    {S : Set Four} (hs : MeasurableSet S) (v : x.H.E) (odd : Bool) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
        orderedWave odd n (jointCut (s := s) hs v) (A.momenta a) k j τ =
        if carrierCharge (c := c) (s := s) (insertMomenta c odd (A.momenta a) k)
          (insertSpins odd τ j) ∈ S then orderedWave odd n v (A.momenta a) k j τ else 0 := by
  have h (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae (jointCut_wave (x := x) (s := s) hs (16 + scalarCount odd + n) v))
  have hall := ae_all_iff.mpr h
  exact (chart_pull_ae A (C.jacobianMeasurable odd) hall).mono fun _ ha hd n =>
    (ha hd n).mono fun _ hk j τ => hk (insertSpins odd τ j)

theorem occupied_jointCut {S : Set Four} (hs : MeasurableSet S) {v : x.H.E}
    (h : IsOccupied A v) : IsOccupied A (jointCut (s := s) hs v) := by
  intro n
  filter_upwards [h n, jointCut_wave (s := s) hs n v] with k hk hcut σ hv
  apply hk σ
  intro hz
  apply hv
  simp [hcut, hz]

end Ordered

section Coefficients
variable {P : QG.Canonical.BH.IdleLaw.Opening B s}

def baseCharge (a : Base) : Four := (a.2.2.1, a.2.1)

theorem baseCharge_measurable : Measurable baseCharge :=
  measurable_snd.snd.fst.prodMk measurable_snd.fst

def rowMask (S : Set Four) (u : Coefficients P) (a : Base) : x.H.E :=
  if baseCharge a ∈ S then u a else 0

theorem rowMask_memLp {S : Set Four} (hs : MeasurableSet S) (u : Coefficients P) :
    MemLp (rowMask S u) 2 (QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ) :=
  (Lp.memLp u).indicator (baseCharge_measurable hs).nullMeasurableSet

theorem coefficient_norm_sq (u : Coefficients P) :
    ‖u‖ ^ 2 = ∫ a, ‖u a‖ ^ 2 ∂QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

theorem rowMask_norm {S : Set Four} (hs : MeasurableSet S) (u v : Coefficients P)
    (h : ⇑v =ᵐ[QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ] rowMask S u) :
    ‖v‖ ^ 2 = ∫ g, ∫ k, ∫ ζ, ∫ y, if (ζ,k) ∈ S then ‖u (g,k,ζ,y)‖ ^ 2 else 0
      ∂volume ∂volume ∂volume ∂P.frame.μ := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let f : Base → ℝ := fun a => ‖rowMask S u a‖ ^ 2
  have hf : Integrable f (QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ) :=
    (rowMask_memLp hs u).integrable_norm_pow (by decide)
  calc
    ‖v‖ ^ 2 = ∫ a, f a ∂QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ := by
      rw [coefficient_norm_sq]
      exact integral_congr_ae (h.mono fun _ ha => congrArg (fun v : x.H.E => ‖v‖ ^ 2) ha)
    _ = _ := by
      unfold QG.Canonical.BH.IdleLaw.polygonMeasure at hf ⊢
      rw [integral_prod f hf]
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae] with g hg
      rw [integral_prod _ hg]
      apply integral_congr_ae
      filter_upwards [hg.prod_right_ae] with k hk
      rw [integral_prod _ hk]
      apply integral_congr_ae
      exact ae_of_all _ fun ζ => integral_congr_ae (ae_of_all _ fun y => by
        change ‖(if (ζ,k) ∈ S then u (g,k,ζ,y) else 0)‖ ^ 2 = _
        split_ifs
        · rfl
        · simp)

end Coefficients

section Physical

variable {P : QG.Canonical.BH.IdleLaw.Opening B s} (D : Insertion P)

/-- The physical embedding allows measurable row cuts in the larger
coefficient spaces that contain the packed profiles. -/
structure Embedding where
  space : Slot → Hilbert
  put : ∀ z, (space z).E →ₗᵢ[ℂ] x.H.E
  read : ∀ z, (space z).E →ₗᵢ[ℂ] Coefficients P
  apart : ∀ z z', z ≠ z' → ∀ (u : (space z).E) (u' : (space z').E),
    ⟪put z u, put z' u'⟫_ℂ = 0
  includePacked : ∀ z, (D.space z).E → (space z).E
  packedPut : ∀ z u, put z (includePacked z u) = D.slotInsertion z u
  packedRead : ∀ z u, read z (includePacked z u) = D.read z u
  rowCut : ∀ z (u : (space z).E) (S : Set Four), MeasurableSet S →
    ∃ u' : (space z).E,
      ⇑(read z u') =ᵐ[QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ] rowMask S (read z u)
  occupied : ∀ z u, IsOccupied P.polygonChart (put z u)
  selected : ∀ z u odd, ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      orderedWave odd n (put z u) (P.polygonChart.momenta a) k j τ ≠ 0 →
      let p := insertMomenta c odd (P.polygonChart.momenta a) k
      let σ := insertSpins odd τ j
      ∃ (i : Fin 16 ↪ Fin (16 + scalarCount odd + n)) (l : Option (Fin (16 + scalarCount odd + n))),
        l.isSome = odd ∧
        (∀ j, σ (i j) ≠ sc ∧ c.length • p (i j) = (P.polygonChart.momenta a).1 j) ∧
        (match l with
         | none => a.scalar = 0
         | some j => σ j = sc ∧ c.length • p j = a.scalar) ∧
        {j | j ∈ clockParticles c (r s.1) p σ} = Set.range i ∪ {j | l = some j}
  coefficient : ∀ odd z (u : (space z).E), ∀ᵐ a ∂rows P.frame.μ odd,
    a ∈ P.polygonChart.domain odd → P.polygonChart.armAt a.shape = arm z →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      P.polygonChart.factor c odd n a • orderedWave odd n (put z u) (P.polygonChart.momenta a) k j τ =
      P.polygonChart.profile odd a τ • x.F.wave n (read z u (coordinatesOnly a)) k j
  offArm : ∀ odd z (u : (space z).E), ∀ᵐ a ∂rows P.frame.μ odd,
    a ∈ P.polygonChart.domain odd → P.polygonChart.armAt a.shape ≠ arm z →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      orderedWave odd n (put z u) (P.polygonChart.momenta a) k j τ = 0
  packedOccupied : ∀ v, IsOccupied P.polygonChart (D.focus v)
  support : ∀ z v, ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
    D.view z v (g,k,ζ,y) ≠ 0 →
      P.polygonChart.armAt y = arm z ∧ P.polygonChart.hasScalarFiber g k ζ y
  mateView : ∀ z v, ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
    D.view z (mate x v) (g,-k,ζ,P.polygonChart.mirror y) = mate x (D.view z v (g,k,ζ,y))

namespace Embedding

variable {D} (E : Embedding D)

private theorem baseProjection_qmp (odd : Bool) :
    QuasiMeasurePreserving coordinatesOnly (rows P.frame.μ odd)
      (QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let : SFinite (scalarMeasure odd) := by cases odd <;> unfold scalarMeasure <;> simp only
    [Bool.false_eq_true, ite_false, ite_true] <;> infer_instance
  have h : QuasiMeasurePreserving (Prod.fst : Shape41 × Space3 → Shape41)
      ((volume : Measure Shape41).prod (scalarMeasure odd)) volume :=
    Measure.quasiMeasurePreserving_fst
  exact MeasureTheory.QuasiMeasurePreserving.prodMap (MeasurePreserving.id P.frame.μ).quasiMeasurePreserving
    (MeasureTheory.QuasiMeasurePreserving.prodMap
      (MeasurePreserving.id (volume : Measure Space3)).quasiMeasurePreserving
      (MeasureTheory.QuasiMeasurePreserving.prodMap (MeasurePreserving.id (volume : Measure ℝ)).quasiMeasurePreserving h))

private theorem ordered_cut_compare (C : OrderedCoordinates (c := c) (x := x) P.polygonChart)
    {S : Set Four} (hs : MeasurableSet S) (z : Slot) (u u' : (E.space z).E)
    (hr : ⇑(E.read z u') =ᵐ[QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ]
      rowMask S (E.read z u)) :
    OrderedEq P.polygonChart (jointCut (s := s) hs (E.put z u)) (E.put z u') := by
  intro odd
  filter_upwards [orderedCut_wave P.polygonChart C hs (E.put z u) odd,
    E.selected z u odd, E.coefficient odd z u, E.coefficient odd z u',
    E.offArm odd z u, E.offArm odd z u', (baseProjection_qmp (P := P) odd).ae hr]
    with a hcut hsel hco hco' hoff hoff' hrow ha n
  have hfactor : P.polygonChart.factor c odd n a ≠ 0 :=
    (chart_factor_pos P.polygonChart ha n).ne'
  by_cases harm : P.polygonChart.armAt a.shape = arm z
  · have hzero : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa [sectors] using (sectors x).wave_smul n (0 : ℂ) (0 : x.H.E)
    filter_upwards [hcut ha n, hsel ha n, hco ha harm n, hco' ha harm n, hzero]
      with k hc hi hc₁ hc₂ h0 j τ
    have he : orderedWave odd n (jointCut (s := s) hs (E.put z u))
        (P.polygonChart.momenta a) k j τ =
        if rowCharge a ∈ S then orderedWave odd n (E.put z u)
          (P.polygonChart.momenta a) k j τ else 0 := by
      rw [hc]
      by_cases hz : orderedWave odd n (E.put z u) (P.polygonChart.momenta a) k j τ = 0
      · simp [hz]
      obtain ⟨i,l,hl,hleg,hscalar,hindices⟩ := hi j τ hz
      have hd : a ∈ P.polygonChart.domain l.isSome := by simpa only [hl] using ha
      rw [chart_charge_of_indices P.polygonChart i l hd hleg (by cases l <;> exact hscalar) hindices]
    apply (smul_right_injective (M := ℂ) hfactor)
    dsimp only
    rw [he, hc₂ j τ, hrow]
    change _ = _ • x.F.wave n (if rowCharge a ∈ S then _ else 0) k j
    by_cases hm : rowCharge a ∈ S
    · simpa only [hm, ite_true] using hc₁ j τ
    · simp only [hm, ite_false, smul_zero]
      rw [show x.F.wave n (0 : x.H.E) k j = 0 from congrFun h0 j, smul_zero]
  · filter_upwards [hcut ha n, hoff ha harm n, hoff' ha harm n] with k hc hz hz' j τ
    simp [hc j τ, hz j τ, hz' j τ]

theorem put_rowCut (C : OrderedCoordinates (c := c) (x := x) P.polygonChart)
    {S : Set Four} (hs : MeasurableSet S) (z : Slot) (u u' : (E.space z).E)
    (hr : ⇑(E.read z u') =ᵐ[QG.Canonical.BH.IdleLaw.polygonMeasure P.frame.μ]
      rowMask S (E.read z u)) :
    jointCut (s := s) hs (E.put z u) = E.put z u' :=
  C.determines _ _ (occupied_jointCut P.polygonChart hs (E.occupied z u)) (E.occupied z u')
    (orderedMomentumEq_of_rows P.polygonChart (E.ordered_cut_compare C hs z u u' hr))

include E in
theorem identifies : QG.Canonical.PolygonView.Identifies P.polygonChart D.focus D.part
    (fun z v g k ζ y => D.view z v (g,k,ζ,y)) where
  occupied := E.packedOccupied
  support := E.support
  coefficient odd z v := by
    have h := E.coefficient odd z (E.includePacked z (D.pull v z))
    rw [E.packedPut, E.packedRead, ← D.part_apply] at h
    exact h
  offArm odd z v := by
    have h := E.offArm odd z (E.includePacked z (D.pull v z))
    rw [E.packedPut, ← D.part_apply] at h
    exact h
  mateView := E.mateView

private theorem orthogonal_hasSum_norm {g : Slot → x.H.E} {v : x.H.E}
    (hs : HasSum g v) (horth : Pairwise fun z z' => ⟪g z,g z'⟫_ℂ = 0) :
    HasSum (fun z => ‖g z‖ ^ 2) (‖v‖ ^ 2) := by
  have h (z : Slot) : ⟪g z, v⟫_ℂ = ⟪g z,g z⟫_ℂ := by
    have hz := hs.mapL (innerSL ℂ (g z))
    exact hz.tsum_eq.symm.trans (tsum_eq_single z fun z' hn => horth hn.symm)
  have hi := Complex.hasSum_re (hs.mapL (innerSL ℂ v))
  have ht (z : Slot) : (⟪v,g z⟫_ℂ).re = ‖g z‖ ^ 2 := by
    rw [← inner_conj_symm (𝕜 := ℂ) v (g z), Complex.conj_re, h z]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (g z)
  have hi' : HasSum (fun z => (⟪v,g z⟫_ℂ).re) (‖v‖ ^ 2) := by
    have hv : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [← hv]
    exact hi
  exact hi'.congr_fun fun z => (ht z).symm

include E in
/-- Resolve the actual joint carrier event for a vector in the packed image. -/
theorem resolve (C : OrderedCoordinates (c := c) (x := x) P.polygonChart)
    (v : x.H.E) (hv : D.focus v = v) (S : Set Four) (hs : MeasurableSet S) :
    HasSum (fun n => ∫ k : Shell n, ∑ j : Spins n,
      if (carrierE c (r s.1) k j, carrierP c (r s.1) k j) ∈ S
      then ‖x.F.wave n v k j‖ ^ 2 else 0)
    (∑' z, ∫ g, ∫ k, ∫ ζ, ∫ y,
       if (ζ,k) ∈ S then ‖D.view z v (g,k,ζ,y)‖ ^ 2 else 0
       ∂volume ∂volume ∂volume ∂P.frame.μ) := by
  choose u' hu' using fun z => E.rowCut z (E.includePacked z (D.pull v z)) S hs
  have hp (z : Slot) : jointCut (s := s) hs (D.part z v) = E.put z (u' z) := by
    rw [D.part_apply, ← E.packedPut]
    exact E.put_rowCut C hs z _ _ (hu' z)
  have hsum : HasSum (fun z => E.put z (u' z)) (jointCut (s := s) hs v) := by
    have h := (D.parts_sum v).mapL (jointCut (s := s) hs)
    rw [hv] at h
    exact h.congr_fun fun z => (hp z).symm
  have hnorm := orthogonal_hasSum_norm hsum (fun z z' hz => E.apart z z' hz (u' z) (u' z'))
  have hnorm' : HasSum (fun z => ∫ g, ∫ k, ∫ ζ, ∫ y,
      if (ζ,k) ∈ S then ‖D.view z v (g,k,ζ,y)‖ ^ 2 else 0
      ∂volume ∂volume ∂volume ∂P.frame.μ) (‖jointCut (s := s) hs v‖ ^ 2) :=
    hnorm.congr_fun (fun (z : Slot) => by
      have h := hu' z
      rw [E.packedRead] at h
      change ⇑(E.read z (u' z)) =ᵐ[_] rowMask S (D.view z v) at h
      rw [LinearIsometry.norm_map, ← (E.read z).norm_map (u' z)]
      exact (rowMask_norm hs _ _ h).symm)
  rw [hnorm'.tsum_eq]
  exact jointCut_sector_sum (s := s) hs v

def polygonRead (C : OrderedCoordinates (c := c) (x := x) P.polygonChart) :
    QG.Canonical.BH.IdleLaw.PolygonRead P where
  view := D.view
  focus := D.focus
  total := D.view_total
  projection := D.focus_projection
  part := D.part
  parts := ⟨D.part_projection, D.parts_apart, D.parts_sum⟩
  physical := E.identifies
  resolve v hv S hs := E.resolve C v hv S hs

end Embedding
end Physical


section Travelling

open QG.Canonical.BH.IdleLaw

variable {P : QG.Canonical.BH.IdleLaw.Opening B s}
  {b : Radius} {p : Body.Calibration b} (G : QG.Canonical.BH.IdleLaw.Feed p P)

/-- A square-integrable actual continued field supplies the recoil
representative for the travelling coefficient equation. -/
theorem places_of_continued (K : PolygonRead P) (v y : x.H.E) (hy : K.focus y = y)
    (h : ∀ z, ∀ᵐ g ∂P.frame.μ,
      ∃ h₂ : ∀ a : QG.Canonical.PartnerFrame.Signs, MemLp (fieldContinued G v g a z) 2 volume,
        ∀ w, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y' ∂volume,
          ⟪w,K.view z y (g,k,ζ,y')⟫_ℂ =
            ∑ e : QG.Canonical.PartnerFrame.Signs, ∑ b : Bool,
              QG.Canonical.PartnerEntry.scalarFourier e b *
                clockRadial P z e (QG.Canonical.BH.IdleLaw.waveCoefficient G w
                  ((h₂ (e.1,b)).toLp (fieldContinued G v g (e.1,b) z)) k) ζ y') :
    places G K v y := by
  refine ⟨hy, fun z => ?_⟩
  filter_upwards [h z] with g hg
  obtain ⟨h₂, hread⟩ := hg
  exact ⟨fun a => (h₂ a).toLp (fieldContinued G v g a z), fun a => (h₂ a).coeFn_toLp, hread⟩

/-- When the feed uses the canonical recoil transform, the coefficient of
an integrable continued field is given by the signed recoil kernel. -/
theorem continued_kernel (hR : G.recoil = QG.Scalar.Microscopic.RecoilTransform.canonical x.H)
    (v : x.H.E) (g : Mat3) (a : QG.Canonical.PartnerFrame.Signs) (z : Slot)
    (h₂ : MemLp (fieldContinued G v g a z) 2 volume)
    (h₁ : Integrable (fieldContinued G v g a z)) :
    ∀ᵐ q : Four ∂volume, G.recoil.fourier (h₂.toLp (fieldContinued G v g a z)) q =
      recoilFourier (H := x.H) (fieldContinued G v g a z) q.1 q.2 := by
  rw [hR]
  exact QG.Scalar.Microscopic.RecoilTransform.kernel_of_memLp x.H h₂ h₁

end Travelling

end QG.Scalar.Microscopic.PhysicalPolygonRead
