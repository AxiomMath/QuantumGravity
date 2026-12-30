import QG.Scalar.Measurements.Area.Modular.AreaFrameMenu

/-! Frame subtraction from local trace identities and relative-entropy exhaustion. -/

noncomputable section

open Filter QG.ScalarModel QG.Canonical.AreaSource
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

/-- Ground and mixture relative limits suffice for all subtraction limits when
the local trace identities hold on the same frames. In particular, the cross
expectation of the mixture is exhausted by the weighted entry costs. -/
theorem sameFrame_menu_of_relative_limits {K : Hilbert} {M : Algebra K} {m : ℕ}
    (F : Corners K M) (entry : Option (Fin m) → State K) (ρ : State K)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1)
    (hρ : ∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A)
    (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hz : ∀ i, Restriction F (entry i) (z i))
    (hEqual : ∀ i n, entropy (z i n) = entropy (z none n))
    (hEntryFinite : ∀ i n, vonNeumann (z i n) < ⊤ ∧
      crossEntropy (z i n) (z none n) < ⊤)
    (hMixFinite : ∀ n, vonNeumann (r n) < ⊤ ∧ crossEntropy (r n) (z none n) < ⊤)
    (hEntryTrace : ∀ i n, (crossEntropy (z i n) (z none n)).toReal - entropy (z none n) =
      (relative (z i n) (z none n)).toReal)
    (hMixCross : ∀ n, (crossEntropy (r n) (z none n)).toReal - entropy (z none n) =
      ∑ i, menuWeight p i * ((crossEntropy (z i n) (z none n)).toReal - entropy (z none n)))
    (hMixTrace : ∀ n, entropy (r n) - entropy (z none n) =
      (crossEntropy (r n) (z none n)).toReal - entropy (z none n) -
        (relative (r n) (z none n)).toReal)
    (hLocal : ∀ n, entropy (r n) - entropy (z none n) =
      ∑ i, if 0 < menuWeight p i then menuWeight p i * (relative (z i n) (r n)).toReal else 0)
    (D : ℝ≥0∞) (d a : Option (Fin m) → ℝ≥0∞)
    (hBlank : d none = 0) (hEntryCost : ∀ i, d i ≠ ⊤)
    (hMixCost : D ≠ ⊤)
    (hEntryLim : ∀ i, Tendsto (fun n => relative (z i n) (z none n)) atTop (𝓝 (d i)))
    (hMixLim : Tendsto (fun n => relative (r n) (z none n)) atTop (𝓝 D))
    (hLim : ∀ i, 0 < menuWeight p i →
      Tendsto (fun n => relative (z i n) (r n)) atTop (𝓝 (a i))) :
    let k := ∑ i, menuWeight p i * (d i).toReal
    MenuFrames F entry ρ p (k - D.toReal) k := by
  let k := ∑ i, menuWeight p i * (d i).toReal
  have hEntryToReal i : Tendsto (fun n => (relative (z i n) (z none n)).toReal)
      atTop (𝓝 (d i).toReal) :=
    (ENNReal.continuousAt_toReal (hEntryCost i)).tendsto.comp (hEntryLim i)
  have hMixToReal : Tendsto (fun n => (relative (r n) (z none n)).toReal)
      atTop (𝓝 D.toReal) :=
    (ENNReal.continuousAt_toReal hMixCost).tendsto.comp hMixLim
  have hCross i : Tendsto (fun n => (crossEntropy (z i n) (z none n)).toReal - entropy (z none n))
      atTop (𝓝 (d i).toReal) :=
    (hEntryToReal i).congr (fun n => (hEntryTrace i n).symm)
  have hMixCrossLim : Tendsto (fun n => (crossEntropy (r n) (z none n)).toReal - entropy (z none n))
      atTop (𝓝 k) := by
    simp_rw [hMixCross]
    exact tendsto_finsetSum Finset.univ fun i _ => (hCross i).const_mul _
  have hEntrySub i : FrameSubtraction F (entry i) (entry none) 0 (d i).toReal (d i) := by
    refine ⟨z i, z none, hz i, hz none, fun n =>
      ⟨(hEntryFinite i n).1, (hEntryFinite none n).1, (hEntryFinite i n).2⟩,
      ?_, hCross i, hEntryLim i, hEntryCost i, (sub_self _).symm⟩
    exact tendsto_const_nhds.congr (fun n => by rw [hEqual i n, sub_self])
  have hMixSub : FrameSubtraction F ρ (entry none) (k - D.toReal) k D := by
    exact ⟨r, z none, hr, hz none, fun n =>
      ⟨(hMixFinite n).1, (hEntryFinite none n).1, (hMixFinite n).2⟩,
      (hMixCrossLim.sub hMixToReal).congr (fun n => (hMixTrace n).symm),
      hMixCrossLim, hMixLim, hMixCost, rfl⟩
  exact sameFrame_menu_of_cost_limits F entry ρ hp hpSum hρ r z hr hz
    (k - D.toReal) k D d a hBlank hEntrySub hMixSub rfl hLocal hLim

end QG.Scalar.Laboratory
