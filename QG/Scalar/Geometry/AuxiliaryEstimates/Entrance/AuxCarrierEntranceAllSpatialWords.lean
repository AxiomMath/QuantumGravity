import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnularWords
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSecondReadout

/-! Sharp pointwise spatial estimates at every fixed order on the Newton entrance. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem CarrierEntranceSlice.sharp_spatial_and_local_words
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume)
    (n : ℕ) :
    (∃ T A : ℝ, 1 ≤ T ∧ 0 ≤ A ∧ ∀ (x : Space3), T ≤ ‖x‖ →
      ∀ w : List Axis, w.length ≤ n+2 → ∀ j,
        ‖spatialDifferentialWord (auxiliarySlot (a t) j) w x‖ ≤ A / ‖x‖^(w.length+1)) ∧
    (∃ η R C : ℝ, 5/4 ≤ η ∧ 1 ≤ R ∧ 0 ≤ C ∧
      ∀ (r : ℝ) (z : Space3), R ≤ r → η ≤ ‖z‖ → ∀ w : List Axis, w.length = n+1 →
      auxiliaryLocalHessianL4 (entranceSpatialAuxWord w (dilatedAux (a t) r)) z ≤ C/r) := by
  classical
  induction n with
  | zero =>
    obtain ⟨T,A,hT,hA,hFirst⟩ := E.sharp_first_spatial_decay hu t ha hL2
    obtain ⟨U,D,hU,hD,hSecond⟩ := E.sharp_second_spatial_decay hu t ha hL2
    obtain ⟨R,C,hR,hC,hThird⟩ := E.sharp_local_third_L4_of_end hu t ha hA hFirst
    constructor
    · refine ⟨max T U,max A D,hT.trans (le_max_left _ _),hA.trans (le_max_left _ _),?_⟩
      intro x hx w hw j
      have hxT := (le_max_left T U).trans hx
      have hxU := (le_max_right T U).trans hx
      have hdiv {C : ℝ} (h : C ≤ max A D) (p : ℕ) :
          C / ‖x‖^p ≤ max A D / ‖x‖^p :=
        div_le_div_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)
      rcases w with _ | ⟨i,_ | ⟨k,_ | ⟨l,w⟩⟩⟩
      · exact ((hFirst x hxT j).1.trans (by simpa using hdiv (le_max_left A D) 1))
      · exact ((hFirst x hxT j).2 i).trans (hdiv (le_max_left A D) 2)
      · exact (hSecond x hxU j k i).trans (hdiv (le_max_right A D) 3)
      · simp at hw
    · refine ⟨5/4,R,C,le_rfl,hR,hC,?_⟩
      intro r z hr hz w hw
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hw
      exact hThird r z hr hz i
  | succ n ih =>
    obtain ⟨⟨T,A,hT,hA,hPoint⟩,⟨η,R,C,hη,_,hC,hLocal⟩⟩ := ih
    obtain ⟨U,D,hU,hD,hCut⟩ := E.sharp_annular_words_succ hu t ha (n+1) hη hA hC hPoint hLocal
    have hηp : 0 < η := (by norm_num : (0 : ℝ) < 5/4).trans_le hη
    constructor
    · have hEach (w : Fin (n+2) → Axis) :=
        entranceSpatial_next_decay_of_annular ha (List.ofFn w) hηp hU hD
          (fun r z hr hz => hCut r z hr (le_of_eq hz.symm) _ List.length_ofFn)
      choose P hP hGet using hEach
      let M := ∑ w, P w
      have hM : 0 ≤ M := Finset.sum_nonneg fun w _ => hP w
      refine ⟨max T (η*U),max A M,hT.trans (le_max_left _ _),hM.trans (le_max_right _ _),?_⟩
      intro x hx w hw j
      have hxT := (le_max_left T (η*U)).trans hx
      have hxU := (le_max_right T (η*U)).trans hx
      by_cases hShort : w.length ≤ n+2
      · exact (hPoint x hxT w hShort j).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
      · cases w with
        | nil => simp at hShort
        | cons i l =>
          have hl : l.length = n+2 := by simp at hShort hw; omega
          let v : Fin (n+2) → Axis := fun k => l.get (Fin.cast hl.symm k)
          have hv : List.ofFn v = l := by
            apply List.ext_get
            · simpa using hl.symm
            · intro k hk hlk
              simp only [List.getElem_ofFn, v, Fin.val_cast, List.get_eq_getElem]
          have hV : P v ≤ M :=
            Finset.single_le_sum (fun w _ => hP w) (Finset.mem_univ v)
          refine (show _ ≤ P v / ‖x‖^(l.length+2) from ?_).trans ?_
          · simpa only [hv] using hGet v x hxU j i
          · simpa only [List.length_cons, Nat.add_assoc] using
              div_le_div_of_nonneg_right (hV.trans (le_max_right A M))
                (pow_nonneg (norm_nonneg x) (l.length+2))
    · obtain ⟨K,hK,hCover⟩ := exists_auxiliaryLocalHessianL4_le
      refine ⟨η+1/4,U,K*D,by linarith only [hη],hU,mul_nonneg hK hD,?_⟩
      intro r z hr hz w hw
      have hb (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot (dilatedAux (a t) r) j) := by
        rw [funext (auxiliarySlot_dilatedAux _ _ _)]
        exact (ha j).comp (contDiff_id.const_smul r)
      have hh (j : AuxiliarySlot) :=
        (entranceSpatialAuxWord_smooth hb w j).of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
      refine (hCover hh z hz (fun z' hz' => ?_)).trans_eq (by rw [mul_div_assoc])
      exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans
        (hCut r z' hr hz' w hw)

/-- All auxiliary slots have the sharp pointwise spatial decay at every fixed
order. The constants are uniform in position and the finitely many words at
that order, with the carrier, frequency and phase fixed. -/
theorem CarrierEntranceSlice.sharp_spatial_words
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume)
    (n : ℕ) :
    ∃ T A : ℝ, 1 ≤ T ∧ 0 ≤ A ∧ ∀ (x : Space3), T ≤ ‖x‖ →
      ∀ w : List Axis, w.length ≤ n → ∀ j,
        ‖spatialDifferentialWord (auxiliarySlot (a t) j) w x‖ ≤ A / ‖x‖^(w.length+1) := by
  obtain ⟨T,A,hT,hA,h⟩ := (E.sharp_spatial_and_local_words hu t ha hL2 n).1
  exact ⟨T,A,hT,hA,fun x hx w hw => h x hx w (hw.trans (by omega))⟩

theorem CarrierEntranceSlice.sharp_spatial_words_of_graph
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {z : AuxiliaryModeGraph Q}
    (hu : CarrierInput S Q B u) (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j))))
    (t : ℝ) (n : ℕ) :
    let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
    ∃ T A : ℝ, 1 ≤ T ∧ 0 ≤ A ∧ ∀ (x : Space3), T ≤ ‖x‖ →
      ∀ w : List Axis, w.length ≤ n → ∀ j,
        ‖spatialDifferentialWord (auxiliarySlot a j) w x‖ ≤ A / ‖x‖^(w.length+1) := by
  apply E.sharp_spatial_words hu t _ _ n
  · intro j
    exact contDiff_infty.mpr ((E.stationary t).regular _ (auxiliarySlot_mem _ j)).1
  · intro i
    exact (initialCarrier_rate_eLpNorm_le (by decide) le_rfl hu hz t (E.slice t).smooth (E.data t) i).1

end QG.Scalar.Geometry.AuxiliaryPrice
