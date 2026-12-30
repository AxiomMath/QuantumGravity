import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalOrdered

/-! The fitted projection on the literal opening word, including
the comparison of the original physical colour product. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Witness Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Raise the lower stage before selecting the windows, and use the
same choice for the inner rotation and the controlled splitting. -/
theorem newton_local_choice (c : Constants) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ C : WickVertexCubeFamily N, ∃ first : ℕ, 3 < first ∧
      ∀ j₀ ≥ first, ∀ W : Windows, StageBound c W j₀ →
        ∃ Z : Choice c C q ε j₀ W, ∃ D, NewtonLocalRotation Z D := by
  obtain ⟨N,C,m,hm,choose⟩ := exists_choice c q hε
  obtain ⟨n,groups⟩ := eventually_atTop.mp (newton_local_groups c C)
  refine ⟨N,C,max m n,hm.trans_le (le_max_left _ _),?_⟩
  intro j₀ hj₀ W hW
  obtain ⟨Z⟩ := choose j₀ ((le_max_left _ _).trans hj₀) W hW
  exact ⟨Z,groups j₀ ((le_max_right _ _).trans hj₀) Z⟩

/-- The two local row tests and the global path give the fitted joint
tail for the actual three factors. The same field, signed rows, position
test and endpoint are used for every incident column. -/
theorem newton_local_opening {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H₀ Hg : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T₀ Tg : Bool → ℕ → Op completedHilbert} {C B b : ℝ}
    {U₀ Ug : FactorMap (elementaryBoundary c)}
    {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (localRows : FromRows c s visible first stage K H₀ near T₀ C B U₀.map)
    (globalRows : FromRows c s visible first stage K Hg near Tg C B Ug.map)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first stage (K i) (H₀ i) C)
    (localForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (H₀ i) near d)
    (globalForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (Hg i) near d)
    (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {p θ : ℝ} {x y : Amp}, 320 ≤ p →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (z : Amp) := (completedSectors.displacement (L • z)).trans (completedSectors.scaling L)
      let d := L * normAmp (toEnergy c x)^2
      NewtonColourPair c s visible stage K Hg near false b L p ((1 + L^θ)^p) (L^(1/4:ℝ)) x y →
      ∀ v, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
        (∀ i, NewtonLocalTests c s visible first stage (K i) (H₀ i) near (D i) d L
          (if i then (D false).flow (-1/c.hbar) (U x v) else U x v)) →
        let u := (U y).symm ((Z.regular (U₀.inverse.trans Ug)).map (U x v))
        ‖u - E.P (Iic (L^(1/256:ℝ))) u‖ ≤ L^(-(7/8):ℝ) := by
  have hE := completedSectors.joint_nonnegative c.quantum zero_le_one
  filter_upwards [newton_local_ordered rotation localRows pos hC hB hidden raw localForm hb,
    newton_colour_opening globalRows pos hC hB globalForm hb, eventually_gt_atTop (0:ℝ)]
    with L compare opening hL
  intro p θ x y hp E U d pair v hv hvN tests
  let R : Unitary completedHilbert completedHilbert := Z.inner.map
  let V : Unitary completedHilbert completedHilbert := U₀.map
  refine opening hp pair (R.trans V.symm) v hv hvN ?_
  change ‖V.symm (R (U x v)) - U x v‖ ≤ _
  rw [← V.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨f,g,M,R,hx,_,_,hM,hR,price,⟨hf,_,test⟩,_⟩ := pair
  subst x
  obtain ⟨hw,he,hb',h₁₇,_⟩ := test 0 left_mem_uIcc
  refine compare (hf 0) hw he hb' h₁₇ hvN ?_ tests
  have hA : 0 < (1 + L^θ)^p := by positivity
  have hPrice : (1 + L^θ)^p ≤ L^(1/4:ℝ) :=
    (le_mul_of_one_le_right hA.le (Real.one_le_exp (by positivity : 0 ≤ M+1))).trans
      ((le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity : 0 ≤ R+1))).trans
        price)
  obtain ⟨z,hz,hzN⟩ := newton_projected_power hE (show 0 ≤ p by linarith)
    (by positivity : 0 ≤ L^θ) v
  rw [hv] at hz
  obtain ⟨w,hw,hwN⟩ := powerMono hE (by linarith : (16:ℝ) ≤ p) hz
  exact ⟨w,hw,hwN.trans (hzN.trans ((mul_le_of_le_one_right hA.le hvN).trans hPrice))⟩

end QG.Scalar.Laboratory
