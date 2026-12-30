import QG.Scalar.Scattering.PairComparison.PairInstallation

/-! The original-mark comparison has its own fit. All the window,
reserve, colour, width and frame choices below are independent of
the signed full fit. The adjusted datum is shared. -/

noncomputable section
open Filter Set
open scoped NNReal

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Witness Canonical Canonical.RadialDelay QG.Approximation
open Fields ParticleCalibration AnnularFrame QG.Scalar.Integration.RegisteredContinuation

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} {τ : ℝ}

theorem exists_pairReading (D : SmoothMixedCollision c A τ) (h₀ : A.adjust = 0)
    (C₀ aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : QG.Scalar.Integration.ScheduleInputs) (L cost : ℕ → ℝ)
    (hL : ∀ᶠ j in atTop, 0 < L j) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε δ start : ℝ} (hε : 0 < ε) (hδ : δ ∈ Ioo 0 1) (hstart : 0 < start)
    (fast layer : ℕ) (hlayer : 0 < layer) (highFloor floor : ℝ)
    (d R : Windows → ℝ → ℕ → ℝ)
    (hd : ∀ W α (n : ℕ), d W α n ∈ Ioc (0:ℝ) ((2:ℝ)^(-(n:ℝ))))
    (hR : ∀ W α (n : ℕ), (2:ℝ)^(4*n) ≤ R W α n)
    (σ : ℝ) (q : ℕ) {η : ℝ} (hη : 0 < η)
    (B : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces N length : ℕ → ℕ) (hExtra : ∀ i, PrecompactUnitaryFamily (extra i)) :
    let p := packets (base c)
    let A₀ := adjusted A D.adjustment
    let σ₀ := pairComparisonData p A₀ D.ratio_eq
    let p₀ := pairComparisonPackets p A₀ D.ratio_eq
    ∃ S : PairSelection (x := before c σ₀) p₀ A,
      S.blocks.a ∈ Ioc (0:ℝ) aCap ∧ S.mesh.B < massFloor ∧
      S.mesh.ε = ε ∧ S.design.windows.δ = δ ∧ S.design.windows.fastStart = fast ∧
      highFloor < S.design.windows.high ∧ floor < S.blocks.Eres ∧
      S.fit.region.carrierStart = start ∧
      WindowTests E cost S.design.windows S.blocks.trialPower ∧
      S.design.d = d S.design.windows S.threshold ∧ S.design.D = R S.design.windows S.threshold ∧
      ∃ K : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ),
      ∃ n : ℕ, ∃ C : WickVertexCubeFamily n, ∃ j₀ : ℕ,
      ∃ Z : QG.Scalar.Integration.RegisteredSplitting.Choice c C q η j₀ S.design.windows,
      ∃ U : S.upper, ∃ he : U.fit = S.fit,
      U.frame.massFloor = massFloor ∧ U.frame.high = S.design.windows.high ∧
      U.frame.injection.profile.firstLayer = layer ∧
      ∀ {Q V B' R' O E' : FactorMap (elementaryBoundary c)}, FieldTail Q V B' R' O E' →
      ∀ (m k : ℕ → ℕ) (o s : OperatingData completedHilbert),
      let F := family K.particle (PairSelection.factor (σ := σ₀) (q := p₀) S U he)
        (Z.regular Q) V B' R' O E'
      let plans := QG.Scalar.Integration.registeredPlans F m k
      QG.Scalar.Integration.RegisteredPair F plans.1 plans.2
        (pairOperating p A₀ D.ratio_eq o) (pairOperating p A₀ D.ratio_eq s) ∧
        BookPair c A₀ := by
  intro p A₀ σ₀ p₀
  have g : GeneratorLaw (x := before c σ₀) p₀ A₀ false :=
    pairComparisonRealization_generator p A₀ D.ratio_eq
  obtain ⟨a,ha',b,hb,hprice⟩ :=
    exists_clocked_pair_selection D h₀ g C₀ aCap (massFloor/2) ha (half_pos hm)
  obtain ⟨_,_,_,_,_,hselect⟩ := hprice tariff
  obtain ⟨W,first,high,hbase,hδ',hfast,_,hslow,htest,_,α,_,hfit⟩ :=
    hselect E L cost hL ℓ hℓ hε hδ hstart fast layer highFloor floor
  obtain ⟨S,hb',hε',hW,hd',hR',ha'',hfirst,hfloor,_,_,_,hstart',hα,hcal⟩ :=
    hfit _ _ (hd W α) (hR W α)
  have hlt : S.mesh.B < massFloor := hb'.trans_lt (hb.2.trans_lt (half_lt_self hm))
  obtain ⟨K⟩ := hcal σ
  refine ⟨S,ha''.symm ▸ ha',hlt,hε',by rw [hW,hδ'],by rw [hW,hfast],?_,hfloor,hstart',
    ?_,by rw [hW,hα,hd'],by rw [hW,hα,hR'],K,?_⟩
  · rw [hW]
    exact (le_max_right _ _).trans_lt high
  · rwa [hW,hfirst]
  · apply PairSelection.install D S _ K q hη B extra pieces N length hExtra hlt layer hlayer
    · rwa [hW]
    · rw [hW,hfirst]
      exact hslow

end QG.Scalar.Scattering.RadialRegistration
