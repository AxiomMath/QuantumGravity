import QG.Witness.Apparatus

/-! A joint unitary, a fixed normal blank, and a spectral pointer on
the apparatus leg. The instrument retains all measurable pointer events. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology Classical
namespace QG.Witness
open ScalarModel Recognition

variable {H K L A B : Hilbert} {Y ι : Type} [MeasurableSpace Y]

theorem normalStrong (M : Operation H K) {l : Filter ι} {F : ι → Op K} {G : Op K}
    {c : ℝ} (hb : ∀ i, ‖F i‖ ≤ c)
    (hs : ∀ v, Tendsto (fun i => F i v) l (𝓝 (G v))) (x : H.E) :
    Tendsto (fun i => M.pull (F i) x) l (𝓝 (M.pull G x)) := by
  obtain ⟨k⟩ := hasKraus M
  let W := stack k.V k.sum k.bound
  have he (T : Op K) : M.pull T = dilatedPull W T :=
    operatorDiag fun v => (k.reading T v).unique (dilatedPair W T v v)
  simp only [he]
  exact (W.adjoint.continuous.tendsto _).comp (amplifyLimits hb hs (W x))

variable (P : PVM B Y) (J : Split K B L)

theorem pointerParts {D : ℕ → Set Y} (hd : ∀ i, MeasurableSet (D i))
    (hp : Pairwise (fun i j => Disjoint (D i) (D j))) (s : Finset ℕ) :
    ‖∑ i ∈ s, P.P (D i)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,sum_apply]
  apply innerProjection
  rw [sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi, P.self (hd i)]
  intro j _ hji
  have h0 : P.P ∅ x = 0 :=
    (summable_const_iff _).mp (P.add (fun _ => ∅) (fun _ => .empty) (fun _ _ _ => by simp) x).summable
  rw [P.pair (hd i) (hd j),Set.disjoint_iff_inter_eq_empty.mp (hp hji.symm),h0,inner_zero_right]

def pointerEvent (D : Set Y) : Operation L K :=
  if hd : MeasurableSet D then
    filterInput J.left (J.right.pull (P.P D)) ((pullNorm _ _).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact P.contract hd x))
  else filterInput J.left 0 (by simp)

theorem pointerPull {D : Set Y} (hd : MeasurableSet D) (T : Op K) :
    (pointerEvent P J D).pull T = J.left.pull T * J.right.pull (P.P D) := by
  rw [pointerEvent,dite_eq_left hd]
  let Q := J.right.pull (P.P D)
  have he : Q.adjoint = Q := by
    dsimp only [Q]
    rw [← pullAdjoint,ContinuousLinearMap.isSelfAdjoint_iff'.mp (P.symm D hd)]
  have hi : P.P D * P.P D = P.P D := by rw [← P.inter _ _ hd hd,Set.inter_self]
  change Q.adjoint.comp ((J.left.pull T).comp Q) = _
  rw [he]
  apply onTotal (pairTotal J)
  intro p
  simp only [Q,ContinuousLinearMap.comp_apply,mul_apply_eq_comp,J.first,J.second]
  rw [← mul_apply_eq_comp,hi]

theorem pointerCountable {D : ℕ → Set Y} (hd : ∀ i, MeasurableSet (D i))
    (hp : Pairwise (fun i j => Disjoint (D i) (D j))) (ρ : State L) (T : Op K) :
    HasSum (fun i => ρ.read ((pointerEvent P J (D i)).pull T))
      (ρ.read ((pointerEvent P J (⋃ i, D i)).pull T)) := by
  let F := fun s : Finset ℕ => ∑ i ∈ s, P.P (D i)
  have hs (x) : Tendsto (fun s => F s x) atTop (𝓝 (P.P (⋃ i, D i) x)) := by
    simp only [F,sum_apply]
    exact P.add D hd hp x
  let U := fun s => J.left.pull T * J.right.pull (F s)
  have hb (s) : ‖U s‖ ≤ ‖J.left.pull T‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((pullNorm _ _).trans (pointerParts P hd hp s)))
  have hl := readLimit (T := J.left.pull T * J.right.pull (P.P (⋃ i, D i))) ρ hb fun x =>
    ((J.left.pull T).continuous.tendsto _).comp
      (normalStrong J.right.toOperation (pointerParts P hd hp) hs x)
  simp only [pointerPull P J (hd _),pointerPull P J (MeasurableSet.iUnion hd)]
  apply hl.congr
  intro s
  change readFunctional ρ (U s) = _
  simp only [U,F,map_sum,Finset.mul_sum]
  rfl

variable [StandardBorelSpace Y]

/-- The supplied channel can already include joint transport. -/
def readPointer (C : Channel H L) (P : PVM B Y) (J : Split K B L) : Instrument H K Unit Y where
  event _ D := feed C (pointerEvent P J D)
  total _ := by
    change C.pull ((pointerEvent P J Set.univ).pull 1) = 1
    rw [pointerPull P J .univ,P.unit,J.left.total,J.right.total,one_mul,C.total]
  countable _ D hd hp ρ T := by
    obtain ⟨τ,hτ⟩ := channelState C ρ
    simp only [feed,ContinuousLinearMap.comp_apply,hτ]
    exact pointerCountable P J hd hp τ T
  settings _ _ _ _ := measurable_const

variable {G : Hilbert}

def apparatus (Jin : Split H A G) (σ : State A) (U : Unitary G L) (Jout : Split K B L)
    (P : PVM B Y) : Instrument H K Unit Y :=
  readPointer (apparatusChannel Jin σ U) P Jout

theorem apparatusRead (Jin : Split H A G) (σ : State A) (U : Unitary G L) (Jout : Split K B L)
    (P : PVM B Y) {D : Set Y} (hd : MeasurableSet D) (T : Op K) (x y : H.E) :
    HasSum (fun n => ⟪U (Jin.pair x (σ.vec n)),
      Jout.left.pull T (Jout.right.pull (P.P D) (U (Jin.pair y (σ.vec n))))⟫_ℂ)
      ⟪x,((apparatus Jin σ U Jout P).event () D).pull T y⟫_ℂ := by
  change HasSum _ ⟪x,(apparatusChannel Jin σ U).pull ((pointerEvent P Jout D).pull T) y⟫_ℂ
  rw [pointerPull _ _ hd]
  apply (blankRead Jin σ (sandwich U.toLinearIsometry.toContinuousLinearMap
    (Jout.left.pull T * Jout.right.pull (P.P D))) x y).congr_fun
  intro n
  rw [sandwichEntry]
  rfl

end QG.Witness
