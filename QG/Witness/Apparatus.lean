import QG.Witness.IdleHistories

/-! Partial expectation in an arbitrary normal apparatus state on a
supplied physical split. Both factors act on their actual legs. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Witness
open ScalarModel Recognition

variable {H K L A : Hilbert}

theorem pairTotal (J : Split H A L) : Total (fun p : H.E × A.E => J.pair p.1 p.2) := by
  apply (totalSpan _).mpr
  have he : Set.range (fun p : H.E × A.E => J.pair p.1 p.2) =
      {v | ∃ x y, v = J.pair x y} := by
    ext v
    exact ⟨fun ⟨p,hp⟩ => ⟨p.1,p.2,hp.symm⟩,fun ⟨x,y,h⟩ => ⟨(x,y),h.symm⟩⟩
  rw [he]
  exact J.full

theorem pairNorm (J : Split H A L) (x : H.E) (y : A.E) :
    ‖J.pair x y‖ = ‖x‖ * ‖y‖ := by
  have he := J.inner x y x y
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_inj,← mul_pow] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp he

def pairWith (J : Split H A L) (y : A.E) : Between H L :=
  let v : H.E →ₗ[ℂ] L.E := {
    toFun x := J.pair x y
    map_add' := by
      intro x z
      apply eqByTotal (pairTotal J)
      intro p
      simp only [inner_add_right,J.inner,add_mul]
    map_smul' := by
      intro c x
      apply eqByTotal (pairTotal J)
      intro p
      simp only [RingHom.id_apply,inner_smul_right,J.inner,mul_assoc] }
  v.mkContinuous ‖y‖ fun x => by
    change ‖J.pair x y‖ ≤ _
    rw [pairNorm,mul_comm]

theorem blankSum (J : Split H A L) (σ : State A) (x : H.E) :
    HasSum (fun n => ‖pairWith J (σ.vec n) x‖ ^ 2) (‖x‖ ^ 2) := by
  change HasSum (fun n => ‖J.pair x (σ.vec n)‖ ^ 2) _
  simpa only [pairNorm,mul_pow,mul_one] using σ.trace_one.mul_left (‖x‖ ^ 2)

def partialExpectation (J : Split H A L) (σ : State A) : Channel H L :=
  let V := fun n => pairWith J (σ.vec n)
  let h := fun x => (blankSum J σ x).summable
  let hb := fun x => (blankSum J σ x).tsum_eq.le
  let W := stack V h hb
  { toOperation := dilation W (stackBound V h hb)
    total := by
      apply operatorDiag
      intro x
      apply (dilatedPair W 1 x x).unique
      change HasSum (fun n => ⟪V n x,(1 : Op L) (V n x)⟫_ℂ) ⟪x,(1 : Op H) x⟫_ℂ
      simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow]
      exact Complex.hasSum_ofReal.mpr (blankSum J σ x) }

theorem blankRead (J : Split H A L) (σ : State A) (T : Op L) (x y : H.E) :
    HasSum (fun n => ⟪J.pair x (σ.vec n),T (J.pair y (σ.vec n))⟫_ℂ)
      ⟪x,(partialExpectation J σ).pull T y⟫_ℂ :=
  dilatedPair (stack (fun n => pairWith J (σ.vec n))
    (fun z => (blankSum J σ z).summable) (fun z => (blankSum J σ z).tsum_eq.le)) T x y

theorem blankFresh (J : Split H A L) (σ : State A) :
    Fresh J σ (partialExpectation J σ).pull := by
  refine ⟨⟨partialExpectation J σ,fun _ => rfl⟩,fun T B => operatorDiag fun x => ?_⟩
  apply (blankRead J σ _ x x).unique
  simp only [mul_apply_eq_comp,J.second,J.first,J.inner,smul_apply,
    inner_smul_right]
  rw [mul_comm]
  exact (readSum σ B).mul_left _

/-- Transport the joint system prepared with this blank by the supplied
unitary. This is the channel before the pointer is read. -/
def apparatusChannel (J : Split H A L) (σ : State A) (U : Unitary L K) : Channel H K where
  pull := (partialExpectation J σ).pull.comp (sandwich U.toLinearIsometry.toContinuousLinearMap)
  cp n B h := (partialExpectation J σ).cp n
      (fun i j => sandwich U.toLinearIsometry.toContinuousLinearMap (B i j)) fun x => by
    simp only [sandwichEntry]
    exact h (U ∘ x)
  normal ρ := by
    obtain ⟨v,hs,hb,he⟩ := (partialExpectation J σ).normal ρ
    refine ⟨U ∘ v,?_,?_,fun T => ?_⟩
    · simpa only [Function.comp_apply,U.norm_map] using hs
    · simpa only [Function.comp_apply,U.norm_map] using hb
    simp only [ContinuousLinearMap.comp_apply,he,sandwichEntry]
    rfl
  total := by
    rw [ContinuousLinearMap.comp_apply, show sandwich U.toLinearIsometry.toContinuousLinearMap 1 =
      1 from operatorDiag fun x => (sandwichEntry _ _ x x).trans (U.inner_map_map x x)]
    exact (partialExpectation J σ).total

theorem channelState (P : Channel H K) (ρ : State H) :
    ∃ τ : State K, ∀ T, ρ.read (P.pull T) = τ.read T := by
  have hp : P.probability ρ = 1 := by simp [Operation.probability,P.total,readOne]
  obtain ⟨τ,_,hτ⟩ := conditionalOfPositive P.toOperation ρ (hp.symm ▸ zero_lt_one)
  simp only [hp,one_smul] at hτ
  exact ⟨τ,hτ⟩

def feed (P : Channel H K) (M : Operation K L) : Operation H L where
  pull := P.pull.comp M.pull
  cp n B h := P.cp n _ (M.cp n B h)
  normal ρ := by
    obtain ⟨τ,hτ⟩ := channelState P ρ
    obtain ⟨v,hs,hb,he⟩ := M.normal τ
    exact ⟨v,hs,hb,fun T => (hτ _).trans (he T)⟩

/-- A contraction on the input leg of a channel. -/
def filterInput (P : Channel H K) (V : Op H) (h : ‖V‖ ≤ 1) : Operation H K where
  pull := (sandwich V).comp P.pull
  cp n B hb x := by
    simp only [ContinuousLinearMap.comp_apply,sandwichEntry]
    exact P.cp n B hb (V ∘ x)
  normal ρ := by
    obtain ⟨k⟩ := hasKraus P.toOperation
    let W := stack k.V k.sum k.bound
    have hb : ‖W.comp V‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (stackBound _ _ _)).trans h)
    have he (T : Op K) : sandwich V (P.pull T) = dilatedPull (W.comp V) T :=
      operatorDiag fun x => (sandwichEntry V _ x x).trans
        ((k.reading T (V x)).unique (dilatedPair _ _ _ _))
    obtain ⟨v,hs,hv,ht⟩ := (dilation (W.comp V) hb).normal ρ
    exact ⟨v,hs,hv,fun T => (congrArg ρ.read (he T)).trans (ht T)⟩

end QG.Witness
