import QG.ScalarModel.BlackHoles.Kinetic

/-! Volume V · Resolve the scalar and tensor spectral lists, transfer the two full
registers together, then restrict the reached interior memory. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Canonical.KineticCut
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {Z : Zone b} {M R d : ℝ} {I : Finset Band}

/-- The physical angular types in the fixed origin of the spatial cut.
The two tensor types use the odd and polar tensor harmonics. -/
def OfSpecies (H : Harmonics) (s : Species) (v : Amp) : Prop :=
  ∀ a > (0:ℝ), ∃ n : ℕ, ∃ j : Fin n → ModeIndex, ∃ f : Fin n → Wave,
    (∀ i, (j i).type = s ∧ Amplitude (mode H (j i) (f i))) ∧
      normAmp (v - ∑ i, mode H (j i) (f i)) ≤ a

def speciesCount {X : BankMode x} (tag : Fin X.n → Species) (s : Species) : ℕ :=
  (Finset.univ.filter fun j => tag j = s).card

/-- Unscaled eigenvectors represent the actual physical bank after dilation.
The endpoint is part of the full spectral space. -/
structure SpectralList (H : Harmonics) (X : InteriorRead (x := x) p Z M R d I) where
  species : ∀ j : Band, Fin (X.sub j).n → Species
  axes : ∀ j : Band, Fin (X.sub j).n → Amp
  eigen : ∀ j ∈ I, ∀ a,
    Amplitude (axes j a) ∧ OfSpecies H (species j a) (axes j a) ∧
    (X.sub j).f a =ᵐ[volume] dilate (length c M) (axes j a) ∧
    ∃ value ∈ Set.Icc (1/2:ℝ) 1, ∀ f, Amplitude f →
      radialForm (X.η j) X.χ (kinetic p M) f (axes j a) = value * pairAmp f (axes j a)
  fullAbove : ∀ j ∈ I, ∀ a : Amp, Amplitude a → ∀ value ∈ Set.Icc (1/2:ℝ) 1,
    (∀ f, Amplitude f →
      radialForm (X.η j) X.χ (kinetic p M) f a = value * pairAmp f a) →
    (X.sub j).P (dilate (length c M) a) =ᵐ[volume] dilate (length c M) a
  speciesCounts : ∀ j ∈ I, ∀ s,
    |(speciesCount (species j) s : ℝ) - region p Z M j / 3| ≤ d * R^2
  radial : ∀ y y', ‖y‖ = ‖y'‖ → X.χ y = X.χ y'
  distinctBands : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ∀ a b,
    pairAmp ((X.sub j).f a) ((X.sub k).f b) = 0

theorem SpectralList.atHalf {H : Harmonics} {X : InteriorRead (x := x) p Z M R d I}
    (S : SpectralList H X) {j : Band} (hj : j ∈ I) {a : Amp} (ha : Amplitude a)
    (he : ∀ f, Amplitude f →
      radialForm (X.η j) X.χ (kinetic p M) f a = (1/2:ℝ) * pairAmp f a) :
    (X.sub j).P (dilate (length c M) a) =ᵐ[volume] dilate (length c M) a :=
  S.fullAbove j hj a ha (1/2) (by norm_num) he

variable {W : Hilbert}

/-- Number is cut on the product of the two measured registers. The
field and all unused modes stay outside this cut. -/
def jointPrefix (J : Split x.H x.H W) (cap : ℕ) : Op W :=
  ∑ n ∈ Finset.range (cap+1),
    J.left.pull (x.F.number.P {(n:ℝ)}) *
      J.right.pull (x.F.number.P (Set.Icc 0 ((cap-n:ℕ):ℝ)))

private theorem pair_zero_left (J : Split x.H x.H W) (v : x.H.E) : J.pair 0 v = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), J.inner]
  simp

private theorem pair_zero_right (J : Split x.H x.H W) (u : x.H.E) : J.pair u 0 = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), J.inner]
  simp

theorem jointPrefix_onCounts (J : Split x.H x.H W) (cap n k : ℕ) (u v : x.H.E)
    (hu : ∀ S, MeasurableSet S → x.F.number.P S u = if (n:ℝ) ∈ S then u else 0)
    (hv : ∀ S, MeasurableSet S → x.F.number.P S v = if (k:ℝ) ∈ S then v else 0) :
    jointPrefix J cap (J.pair u v) = if n+k ≤ cap then J.pair u v else 0 := by
  unfold jointPrefix
  rw [sum_apply]
  have off (j : ℕ) (hne : j ≠ n) :
      (J.left.pull (x.F.number.P {(j:ℝ)}) *
        J.right.pull (x.F.number.P (Set.Icc 0 ((cap-j:ℕ):ℝ)))) (J.pair u v) = 0 := by
    change J.left.pull _ (J.right.pull _ (J.pair u v)) = _
    rw [J.second, J.first, hu _ (measurableSet_singleton _)]
    have hmem : (n:ℝ) ∉ ({(j:ℝ)} : Set ℝ) := by
      intro h
      have hnj : n = j := by exact_mod_cast (Set.mem_singleton_iff.mp h)
      exact hne hnj.symm
    simp [hmem, pair_zero_left]
  by_cases hn : n ≤ cap
  · have hmem : n ∈ Finset.range (cap+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    rw [Finset.sum_eq_single_of_mem n hmem (fun j _ hne => off j hne)]
    change J.left.pull _ (J.right.pull _ (J.pair u v)) = _
    rw [J.second, J.first, hu _ (measurableSet_singleton _), hv _ measurableSet_Icc]
    by_cases h : n+k ≤ cap
    · have hk : (k:ℝ) ∈ Set.Icc 0 ((cap-n:ℕ):ℝ) := ⟨by positivity, by exact_mod_cast (by omega : k ≤ cap-n)⟩
      simp [hk, h]
    · have gtk : ((cap-n:ℕ):ℝ) < k := by exact_mod_cast (by omega : cap-n < k)
      simp [Set.mem_Icc, not_le_of_gt gtk, h, pair_zero_right]
  · rw [Finset.sum_eq_zero (fun j hj => off j (by
      have hlt := Finset.mem_range.mp hj
      omega))]
    exact (ite_eq_right (by omega : ¬ n+k ≤ cap)).symm

def clipped (J : Split x.H x.H W) (cap : ℕ) (A : Op W) : Op W :=
  let Q := jointPrefix J cap
  Q * A * Q + ev (J.pair x.o x.o) A • (1-Q)

/-- The ordinary bank projection underlying a standalone capped read.
The joint transfer uses this projection before applying its shared guard. -/
structure OrdinaryBank (e : BankMode x) (cap : ℕ) (capped : Channel x.H x.H) where
  map : Channel x.H x.H
  weyl : ∀ f, Amplitude f → map.pull (unitaryOp (x.F.D f)) =
    Real.exp (-(normAmp (f-e.P f))^2/2) • unitaryOp (x.F.D (e.P f))
  capPull : ∀ A,
    let Q := x.F.number.P (Set.Icc 0 (cap:ℝ))
    capped.pull A = pullOp x.J.symm (map.pull (Q*A*Q + ev x.o A • (1-Q)))

/-- The capped ordinary bank pull in the output register's coordinates. -/
def OrdinaryBank.memory {e : BankMode x} {cap : ℕ} {ideal : Channel x.H x.H}
    (bank : OrdinaryBank e cap ideal) (A : Op x.H) : Op x.H :=
  let Q := x.F.number.P (Set.Icc 0 (cap : ℝ))
  bank.map.pull (Q * A * Q + ev x.o A • (1 - Q))

/-- The physical output already has vacuum in unused directions and a fixed
output on overflow, using the same ordinary bank as the ideal receipt. -/
def Capped (e : BankMode x) (cap : ℕ) (ideal physical : Channel x.H x.H) : Prop :=
  ∃ bank : OrdinaryBank e cap ideal, ∀ A, physical.pull A = physical.pull (bank.memory A)

theorem OrdinaryBank.ofExtract {e : BankMode x} {cap : ℕ} {capped : Channel x.H x.H}
    (h : e.extract cap capped.pull) : Nonempty (OrdinaryBank e cap capped) := by
  obtain ⟨_, V, hV, hcap⟩ := h
  exact ⟨⟨V, hV, hcap⟩⟩

/-- Physical and ordinary transfers of the whole spectral list and one
exterior receiver. Both comparisons act on the original input with its
idle. A single guard on the two recorded factors handles overflow. -/
structure Transfer (X : InteriorRead (x := x) p Z M R d I)
    (exteriorModes : BankMode x) (exterior idealExterior : Channel x.H x.H)
    (V : Iso Letters x.H) (δ : ℝ) where
  ordinaryInterior : OrdinaryBank X.modes ⌈R^6⌉₊ X.read
  ordinaryExterior : OrdinaryBank exteriorModes ⌈R^5⌉₊ idealExterior
  interiorMemory : ∀ A, X.real.pull A = X.real.pull (ordinaryInterior.memory A)
  exteriorMemory : ∀ A, exterior.pull A = exterior.pull (ordinaryExterior.memory A)
  memory : Hilbert
  split : Split x.H x.H memory
  rawPhysical : Channel x.H memory
  rawIdeal : Channel x.H memory
  rawPhysicalProduct : ∀ A B, rawPhysical.pull (split.left.pull A * split.right.pull B) =
    X.real.pull A * exterior.pull B
  rawIdealProduct : ∀ A B, rawIdeal.pull (split.left.pull A * split.right.pull B) =
    pullOp x.J.symm (ordinaryInterior.map.pull A) *
      pullOp x.J.symm (ordinaryExterior.map.pull B)
  physical : Channel x.H memory
  ideal : Channel x.H memory
  physicalCut : ∀ A, physical.pull A = rawPhysical.pull (clipped split ⌈R^6⌉₊ A)
  idealCut : ∀ A, ideal.pull A = rawIdeal.pull (clipped split ⌈R^6⌉₊ A)
  comparison : ErrorLE (isometry V ∘ physical.pull) (isometry V ∘ ideal.pull) δ
  jointMemory : ∃ J : Channel memory memory,
    ProductAction split split ordinaryInterior.memory ordinaryExterior.memory J.pull ∧
      ∀ A, physical.pull A = physical.pull (J.pull (clipped split ⌈R^6⌉₊ A))
  exteriorAfter : ErrorLE (isometry V ∘ physical.pull ∘ split.right.pull)
    (isometry V ∘ exterior.pull) δ

variable {X : InteriorRead (x := x) p Z M R d I}
  {eY : BankMode x} {E E' : Channel x.H x.H} {V : Iso Letters x.H} {δ : ℝ}
  (T : Transfer X eY E E' V δ)

theorem Transfer.interiorCapped (T : Transfer X eY E E' V δ) : Capped X.modes ⌈R^6⌉₊ X.read X.real :=
  ⟨T.ordinaryInterior, T.interiorMemory⟩

theorem Transfer.exteriorCapped (T : Transfer X eY E E' V δ) : Capped eY ⌈R^5⌉₊ E' E :=
  ⟨T.ordinaryExterior, T.exteriorMemory⟩

/-- Read a subspace of the already transferred interior factor. The Weyl
formula specifies the restriction, with vacuum on unused directions. -/
structure Restriction (e : BankMode x) where
  map : Channel x.H x.H
  weyl : ∀ f, Amplitude f → map.pull (unitaryOp (x.F.D f)) =
    Real.exp (-(normAmp (f-e.P f))^2/2) • unitaryOp (x.F.D (e.P f))
  vacuum : ∀ A, ev x.o (map.pull A) = ev x.o A

def Transfer.restrict (T : Transfer X eY E E' V δ) {e : BankMode x} (L : Restriction e) :
    Pull Letters x.H :=
  isometry V ∘ T.physical.pull ∘ T.split.left.pull ∘ L.map.pull

def Transfer.restrictIdeal (T : Transfer X eY E E' V δ) {e : BankMode x} (L : Restriction e) :
    Pull Letters x.H :=
  isometry V ∘ T.ideal.pull ∘ T.split.left.pull ∘ L.map.pull

theorem Transfer.restrictAtCut {e : BankMode x} (L : Restriction e) (A : Op x.H) :
    T.restrict L A = isometry V
      (T.rawPhysical.pull (clipped T.split ⌈R^6⌉₊ (T.split.left.pull (L.map.pull A)))) := by
  exact congrArg (isometry V) (T.physicalCut _)

theorem Transfer.restrictWithExterior {e : BankMode x} (L : Restriction e) (A B : Op x.H) :
    T.physical.pull (T.split.left.pull (L.map.pull A) * T.split.right.pull B) =
      T.rawPhysical.pull
        (clipped T.split ⌈R^6⌉₊ (T.split.left.pull (L.map.pull A) * T.split.right.pull B)) :=
  T.physicalCut _

theorem Transfer.restrictReduced {e : BankMode x} (L : Restriction e)
    {ρ : State Letters} {τ : State T.memory} {σ : State x.H}
    (full : Reduced (isometry V ∘ T.physical.pull) ρ τ) (narrow : Reduced (T.restrict L) ρ σ) :
    Reduced (T.split.left.pull ∘ L.map.pull) τ σ := by
  intro A
  exact (narrow A).trans (full (T.split.left.pull (L.map.pull A))).symm

def Narrow (j : Band) (c₀ η : ℝ) (m n : ℕ) : Prop :=
  ∀ e, contained e (X.sub j) → c₀ * (kinetic p M)^3 ≤ e.n →
    ∃ L : Restriction e, ∀ ρ : State Letters, ∃ σ,
      Reduced (T.restrict L) ρ σ ∧ readKinetic e σ m n (Body.occupation (dagger b.b) j.center) η

end QG.Canonical.KineticCut
