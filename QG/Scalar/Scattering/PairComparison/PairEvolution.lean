import QG.Scalar.Scattering.PairComparison.PairCompression
import QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup
import QG.Scalar.Scattering.PairComparison.EnergyExhaustion
import QG.Boson.Characteristics

/-! The physical auxiliary comparison group and its Stone spectrum. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Nat Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private def occupationBelow (x : Realized c) (n : ℕ) : Submodule ℂ x.H.E :=
  (x.F.number.P (Iic (n : ℝ)) - 1).ker

def energyBelow (x : Realized c) (D : ℝ) : Submodule ℂ x.H.E :=
  (x.F.energy.P (Iic D) - 1).ker

private theorem mem_occupationBelow (n : ℕ) (v : x.H.E) :
    v ∈ occupationBelow x n ↔ finiteCount x n v := sub_eq_zero

theorem mem_energyBelow (D : ℝ) (v : x.H.E) :
    v ∈ energyBelow x D ↔ boundedEnergy x D v := sub_eq_zero

theorem isClosed_energyBelow (D : ℝ) : IsClosed (energyBelow x D : Set x.H.E) :=
  isClosed_eq ((x.F.energy.P (Iic D)).continuous.sub continuous_id) continuous_const

namespace OneStepCollisionLift

variable (L : OneStepCollisionLift x)

private theorem compression_core_at_energy (D : ℝ) (n : ℕ) (v : x.H.E)
    (hv : finiteCount x n v) :
    ∃ u : collisionCoreSubmodule x, boundedEnergy x D u ∧ finiteCount x n u ∧
      ∀ N, n+1 ≤ N → L.compression D N v = L.operator u := by
  let P := x.F.energy.P (Iic D)
  have hn : x.F.number.P (Iic (n : ℝ)) v = v := hv
  let u : collisionCoreSubmodule x := ⟨P v, by
    change x.F.energy.P (Iic D) v ∈ collisionCore x
    simpa only [hn] using collisionCore_project_mem x n D v⟩
  have hE : boundedEnergy x D u := by
    change P (P v) = P v
    simpa only [inter_self, mul_apply_eq_comp] using
      (DFunLike.congr_fun (x.F.energy.inter (Iic D) (Iic D)
        measurableSet_Iic measurableSet_Iic) v).symm
  have hN : finiteCount x n u := by
    change finiteCount x n (x.F.energy.P (Iic D) v)
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact charge_cut_count (measurable_fst measurableSet_Iic) hv
  refine ⟨u,hE,hN,fun N hN' => ?_⟩
  rw [← L.compression_apply_energyCut D N v]
  exact L.compression_eq_core u hE hN hN'

/-- The energy-cut dynamics uses the fixed collision blocks at every finite
occupation and leaves the parts above the energy cut fixed. -/
def countAction (D : ℝ) : FiniteCount.Action x.H where
  core := occupationBelow x
  mono := fun n m h v hv =>
    (mem_occupationBelow m v).mpr (finiteCount_mono h ((mem_occupationBelow n v).mp hv))
  dense := (dense_collisionCore x).mono (by
    rintro v ⟨n, _, _, hn⟩
    exact mem_iUnion.mpr ⟨n, (mem_occupationBelow n v).mpr hn⟩)
  compression := L.compression D
  selfAdjoint := L.compression_selfAdjoint D
  C := L.compressionConstant D
  C_pos := L.compressionConstant_pos D
  norm_le := L.compression_norm_le D
  propagate := by
    intro N n v h hv
    obtain ⟨u, _, hu, he⟩ :=
      compression_core_at_energy L D n v ((mem_occupationBelow n v).mp hv)
    rw [he N h]
    exact (mem_occupationBelow (n+1) _).mpr (L.count u hu)
  consistent := by
    intro N n v h hv
    obtain ⟨u, _, _, he⟩ :=
      compression_core_at_energy L D n v ((mem_occupationBelow n v).mp hv)
    exact (he N h).trans (he (n+1) le_rfl).symm

private theorem exp_preserves_agrees {H : Hilbert} (V : Submodule ℂ H.E)
    (hV : IsClosed (V : Set H.E)) (B C : Op H) (hp : ∀ w ∈ V, B w ∈ V)
    (he : ∀ w ∈ V, B w = C w) {v : H.E} (hv : v ∈ V) :
    exp B v ∈ V ∧ exp B v = exp C v := by
  have hpow : ∀ j : ℕ, (B ^ j) v ∈ V ∧ (B ^ j) v = (C ^ j) v := by
    intro j
    induction j with
    | zero => simpa using And.intro hv (rfl : v = v)
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih.2]
      exact ⟨hp _ ih.1, he _ ih.1⟩
  let a (D : Op H) (j : ℕ) : H.E := (j !⁻¹ : ℂ) • ((D ^ j) v)
  have hs (D : Op H) : HasSum (a D) (exp D v) := by
    simpa only [a, ContinuousLinearMap.apply_apply, map_smul] using
      (ContinuousLinearMap.apply ℂ H.E v).hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) D)
  have hae (j : ℕ) : a B j = a C j := congrArg ((j !⁻¹ : ℂ) • ·) (hpow j).2
  have hm (j : ℕ) : a B j ∈ V := V.smul_mem _ (hpow j).1
  refine ⟨hV.mem_of_tendsto (hs B) (Eventually.of_forall fun s => V.sum_mem fun j _ => hm j), ?_⟩
  exact (hs B).unique ((hs C).congr_fun hae)

private theorem evolve_compression {d D : ℝ} (h : d ≤ D) (N : ℕ)
    (t : ℝ) {v : x.H.E} (hv : boundedEnergy x d v) :
    boundedEnergy x d ((countAction L D).evolve N t v) ∧
      (countAction L D).evolve N t v = (countAction L d).evolve N t v := by
  let B (r : ℝ) : Op x.H := t • (Complex.I • L.compression r N)
  have hb (w : x.H.E) (hw : w ∈ energyBelow x d) : B D w ∈ energyBelow x d := by
    change t • (Complex.I • L.compression D N w) ∈ energyBelow x d
    exact Submodule.smul_of_tower_mem _ t (Submodule.smul_mem _ Complex.I
      ((mem_energyBelow d _).mpr (L.compression_preserves_energy h N
        ((mem_energyBelow d _).mp hw))))
  have he (w : x.H.E) (hw : w ∈ energyBelow x d) : B D w = B d w := by
    change t • (Complex.I • L.compression D N w) =
      t • (Complex.I • L.compression d N w)
    rw [L.compression_eq_smaller_energy h N ((mem_energyBelow d _).mp hw)]
  have hspec := exp_preserves_agrees (energyBelow x d) (isClosed_energyBelow d)
    (B D) (B d) hb he ((mem_energyBelow d v).mpr hv)
  exact ⟨(mem_energyBelow d _).mp hspec.1, hspec.2⟩

theorem countGroup_at_energy {d D : ℝ} (h : d ≤ D) (t : ℝ)
    {v : x.H.E} (hv : boundedEnergy x d v) :
    boundedEnergy x d ((countAction L D).unitaryGroup t v) ∧
      (countAction L D).unitaryGroup t v =
        (countAction L d).unitaryGroup t v := by
  have htD := (countAction L D).unitaryGroup_tendsto t v
  have htd := (countAction L d).unitaryGroup_tendsto t v
  have hc (N : ℕ) := evolve_compression L h N t hv
  exact ⟨(mem_energyBelow d _).mp ((isClosed_energyBelow d).mem_of_tendsto htD
    (Eventually.of_forall fun N => (mem_energyBelow d _).mpr (hc N).1)),
    tendsto_nhds_unique htD (htd.congr fun N => (hc N).2.symm)⟩

/-- Exhaustion of the fixed-energy count groups on the same Fock Hilbert
space. The agreement on lower energy bands is exact for every time. -/
def energyFamily : EnergyExhaustion.Family x.H ℝ where
  core := energyBelow x
  mono := fun d D h v hv =>
    (mem_energyBelow D v).mpr (boundedEnergy_mono h ((mem_energyBelow d v).mp hv))
  dense := (dense_collisionCore x).mono (by
    rintro v ⟨_, D, hD, _⟩
    exact mem_iUnion.mpr ⟨D, (mem_energyBelow D v).mpr hD⟩)
  cutoffGroup := fun D => (countAction L D).unitaryGroup
  add := fun D => (countAction L D).unitaryGroup_add
  continuous := fun D => (countAction L D).unitaryGroup_continuous
  preserves := fun {d v} hv t =>
    (mem_energyBelow d _).mpr (countGroup_at_energy L le_rfl t
      ((mem_energyBelow d v).mp hv)).1
  consistent := fun {d D v} h hv t =>
    (countGroup_at_energy L h t ((mem_energyBelow d v).mp hv)).2

/-- The unitary evolution of the finite-count core on the full energy exhaustion. -/
def evolution : ℝ → Unitary x.H x.H :=
  (energyFamily L).unitaryGroup

theorem evolution_core_derivative (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => evolution L t u)
      (Complex.I • L.operator u) 0 := by
  obtain ⟨n,D,huD,huN⟩ := u.property
  apply ((energyFamily L).unitaryGroup_hasDerivAt_iff le_rfl
    ((mem_energyBelow D u).mpr huD) 0).mpr
  have h := (countAction L D).unitaryGroup_hasDerivAt_zero
    ((mem_occupationBelow n u).mpr huN)
  change HasDerivAt (fun t => (countAction L D).unitaryGroup t u)
    (Complex.I • L.compression D (n+1) u) 0 at h
  rwa [L.compression_eq_core u huD huN le_rfl] at h

end OneStepCollisionLift

variable (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)

def pairCountAction (D : ℝ) : FiniteCount.Action x.H :=
  (pairOneStepCollisionLift p A hA).countAction D

def pairEnergyFamily : EnergyExhaustion.Family x.H ℝ :=
  (pairOneStepCollisionLift p A hA).energyFamily

def pairEvolution : ℝ → Unitary x.H x.H :=
  (pairOneStepCollisionLift p A hA).evolution

theorem pairEvolution_core_derivative (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => pairEvolution p A hA t u)
      (Complex.I • pairLiftCoreOperator p A hA u) 0 :=
  (pairOneStepCollisionLift p A hA).evolution_core_derivative u

/-- The Stone spectrum of the constructed group has exactly the maximal
self-adjoint graph of the auxiliary lift. -/
theorem exists_pairSpectrum :
    ∃ S : Spectrum x.H, Stone S (pairEvolution p A hA) ∧
      S.operator = (pairLiftCoreOperator p A hA).closure := by
  let T := pairLiftCoreOperator p A hA
  let G := pairEnergyFamily p A hA
  obtain ⟨S, hS⟩ := Boson.stone_exists (pairEvolution p A hA) G.unitaryGroup_add
    G.unitaryGroup_continuous
  have hK := S.real (fun e => e) measurable_id
  change IsSelfAdjoint S.operator at hK
  have hT := pairLiftCoreOperator_selfAdjoint p A hA
  have hc : T.IsClosable := hT.isClosed.isClosable.leIsClosable T.le_closure
  have hinto : T.closure ≤ S.operator := by
    apply LinearPMap.le_of_le_graph
    change (T.closure.graph : Set (x.H.E × x.H.E)) ⊆ (S.operator.graph : Set (x.H.E × x.H.E))
    rw [← hc.graph_closure_eq_closure_graph]
    apply closure_minimal _ hK.isClosed
    rintro ⟨v,w⟩ hvw
    apply Recognition.graphMem.mp
    obtain ⟨u, huv, huw⟩ := (LinearPMap.mem_graph_iff T).mp hvw
    change (u : x.H.E) = v at huv
    change T u = w at huw
    rw [← huv, ← huw]
    exact (hS.2 _ _).mp (pairEvolution_core_derivative p A hA u)
  have hback : S.operator ≤ T.closure := by
    have hform : T.closure.IsFormalAdjoint S.operator := by
      intro v w
      let v' : S.operator.domain := ⟨v,hinto.1 v.property⟩
      have hv : T.closure v = S.operator v' := hinto.2 rfl
      have hs := LinearPMap.adjoint_isFormalAdjoint hK.dense_domain
      rw [LinearPMap.isSelfAdjoint_def.mp hK] at hs
      exact (congrArg (fun a => ⟪a, (w : x.H.E)⟫_ℂ) hv).trans (hs v' w)
    have hle := hform.le_adjoint hT.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hT] at hle
  exact ⟨S, hS, le_antisymm hback hinto⟩

end QG.Scalar.Scattering
