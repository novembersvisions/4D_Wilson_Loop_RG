import CoreLean.WilsonLoop.Core.BoundaryChange
import CoreLean.WilsonLoop.Core.ChangeTerms
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.DiffeomorphOn

/-!
# The domains of the change of variables near the boundary — `prop:boundary-change`(ii)

The change of variables `Ψ_{n+1}` of `def:boundary-field`(iv) (`boundaryChange`,
`Core/BoundaryChange.lean`) is a diffeomorphism between two open sets of functions with values in
`𝔤` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:boundary-change`(ii)):

* `𝒜` is the set of the functions `A` with `g ‖A(b)‖ < 1/160` at every bond;
* `𝒜'` is the preimage of `𝒜` under `Ψ_{n+1}` in the set of the `A'` with `g ‖A'(b)‖ < 1/64` at
  every bond.

This file defines them for functions on any set `β` of bonds, states (ii) for them, and gives
their elementary properties.

## Main definitions

* `CoreLean.WilsonLoop.boundaryDomain g`: `𝒜`.
* `CoreLean.WilsonLoop.boundaryPreDomain g ϑ 𝖲 𝖳 H`: `𝒜'`.
* `CoreLean.WilsonLoop.fluctDomain hG g a`: the fluctuations with `g ‖A‖_∞ ≤ a`, the domain of the
  integral over `A` in `eq:step-identity`.

## Main statements

* `CoreLean.WilsonLoop.isOpen_boundaryDomain`: `𝒜` is open, on a finite set of bonds.
* `CoreLean.WilsonLoop.isCompact_fluctDomain`: the domain of the integral over `A` is compact.
* `CoreLean.WilsonLoop.mapsTo_boundaryChange`: `Ψ_{n+1}` maps `𝒜'` to `𝒜`.
* `CoreLean.WilsonLoop.mem_boundaryDomain_of_forall_le`: `𝒜` contains the functions with
  `g ‖A‖_∞ ≤ t` for `t < 1/160`.
* `CoreLean.WilsonLoop.exists_isDiffeomorphOn_boundaryChange`: `prop:boundary-change`(ii), with
  an absolute constant `K` in the smallness condition `K h ≤ ϑ` on the boundary field.

## Implementation notes

* **The constant of (ii).**  The Core's proof of (ii) asks `‖𝐇(b)‖ ≤ h` with `h ≤ ϑ/C₁₃`,
  `C₁₃ ≥ 2 C_Ψ + 5 ‖φ₁'‖_∞` and `ϑ ≤ 1/64`: the derivative of `ψ_b` differs from the identity by at
  most `(C_Ψ + 11 ‖φ₁'‖_∞/(5 ϑ)) h ≤ 1/2`.  The numbers `C_Ψ` (`eq:product-lipschitz`) and
  `‖φ₁'‖_∞` (`boundaryCutoff`) are absolute, so the statement here has an absolute constant `K`
  with `K h ≤ ϑ`.  Upstream's `C_Ψ` is `256` (`CoreLean.psi_lipschitz`; the Core has `64`), so
  that `K` is at least `512` (ledger #508).
* **The open sets.**  `𝒜'` is open as the intersection of an open ball with the preimage of an
  open set under the map `Ψ_{n+1}`, which is continuous on the ball; this is part of (ii)
  (`IsDiffeomorphOn.isOpen`).

## References

* Core, `prop:boundary-change`(ii) and its proof, `def:boundary-field`(iv), `lem:product`.
-/

open Set Filter Topology

open scoped Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

universe u

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

/-- **The set `𝒜`** of `prop:boundary-change` (Core): the functions `A` on a set `β` of bonds
with values in `𝔤` and `g ‖A(b)‖ < 1/160` at every bond, the operator norm. -/
def boundaryDomain (g : ℝ) : Set (β → LieSpace hG) :=
  {A | ∀ b, g * ‖val (A b)‖ < 1 / 160}

/-- **The set `𝒜'`** of `prop:boundary-change` (Core): the preimage of `𝒜` under the change of
variables `Ψ_{n+1}` (`boundaryChange`) in the set of the functions `A'` with `g ‖A'(b)‖ < 1/64` at
every bond. -/
def boundaryPreDomain (g ϑ : ℝ) (Sb Tb : Set β) (H : β → LieSpace hG) : Set (β → LieSpace hG) :=
  {A' | ∀ b, g * ‖val (A' b)‖ < 1 / 64} ∩ boundaryChange g ϑ Sb Tb H ⁻¹' boundaryDomain g

variable {g ϑ : ℝ} {Sb Tb : Set β} {H A : β → LieSpace hG}

theorem mem_boundaryDomain : A ∈ boundaryDomain g ↔ ∀ b, g * ‖val (A b)‖ < 1 / 160 :=
  Iff.rfl

theorem mem_boundaryPreDomain :
    A ∈ boundaryPreDomain g ϑ Sb Tb H ↔
      (∀ b, g * ‖val (A b)‖ < 1 / 64) ∧ boundaryChange g ϑ Sb Tb H A ∈ boundaryDomain g :=
  Iff.rfl

/-- On `𝒜'`, `g ‖A'(b)‖ ≤ 1/64` at every bond: the hypothesis of the dichotomy of
`prop:boundary-change`(iii) (`boundaryChange_apply_eq_or`). -/
theorem mul_norm_le_of_mem_boundaryPreDomain (hA : A ∈ boundaryPreDomain g ϑ Sb Tb H) (b : β) :
    g * ‖val (A b)‖ ≤ 1 / 64 :=
  (hA.1 b).le

/-- **`Ψ_{n+1}` maps `𝒜'` to `𝒜`.** -/
theorem mapsTo_boundaryChange :
    MapsTo (boundaryChange g ϑ Sb Tb H) (boundaryPreDomain g ϑ Sb Tb H) (boundaryDomain g) :=
  fun _ hA ↦ hA.2

/-- **`𝒜` contains the functions with `g ‖A‖_∞ ≤ t`**, for `t < 1/160` (Core, the end of the
proof of `prop:boundary-change`(ii), with `t = (π/2) C₁₂ ε_n`). -/
theorem mem_boundaryDomain_of_forall_le {t : ℝ} (ht : t < 1 / 160)
    (hA : ∀ b, g * ‖val (A b)‖ ≤ t) : A ∈ boundaryDomain g :=
  fun b ↦ (hA b).trans_lt ht

/-! ### The fluctuations of a given size -/

variable (hG) in
/-- **The fluctuations `A` with `g ‖A‖_∞ ≤ a`** (Core, `thm:step-identity`): the functions on `β`
with values in `𝔤` with `g ‖A(b)‖ ≤ a` at every `b`, the norm being the operator norm of the
matrix `A(b)`.  The integral over `A` in `eq:step-identity` is over this set at
`a = (π/2) C₁₂ ε_n`; it is the closed, variable-radius sibling of `𝒜` (`boundaryDomain`). -/
def fluctDomain (g a : ℝ) : Set (β → LieSpace hG) :=
  {A | ∀ b, g * ‖val (A b)‖ ≤ a}

theorem mem_fluctDomain {a : ℝ} : A ∈ fluctDomain hG g a ↔ ∀ b, g * ‖val (A b)‖ ≤ a :=
  Iff.rfl

theorem isClosed_fluctDomain (g a : ℝ) : IsClosed (fluctDomain hG (β := β) g a) := by
  simp only [fluctDomain, Set.ofPred_forall]
  exact isClosed_iInter fun b ↦ isClosed_le
    (continuous_const.mul ((continuous_val.comp (continuous_apply b)).norm)) continuous_const

theorem measurableSet_fluctDomain [Finite β] (g a : ℝ) :
    MeasurableSet (fluctDomain hG (β := β) g a) :=
  (isClosed_fluctDomain g a).measurableSet

/-- **The domain of the integral over `A` is compact**: the functions `A` with `g ‖A(b)‖ ≤ a` at
every bond, for `g > 0` (on any set of bonds: `𝔤` is finite-dimensional, and the set is a product
of closed balls). -/
theorem isCompact_fluctDomain {g : ℝ} (hg : 0 < g) (a : ℝ) :
    IsCompact (fluctDomain hG (β := β) g a) := by
  have hK : IsCompact (val (hG := hG) ⁻¹' Metric.closedBall 0 (a / g)) :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 val_injective))
      |>.isCompact_preimage (isCompact_closedBall _ _)
  have e : fluctDomain hG (β := β) g a =
      Set.univ.pi fun _ ↦ val (hG := hG) ⁻¹' Metric.closedBall 0 (a / g) := by
    ext A
    simp [mem_fluctDomain, le_div_iff₀ hg, mul_comm]
  rw [e]
  exact isCompact_univ_pi fun _ ↦ hK

/-- The set `𝒜` contains `A = 0`. -/
theorem zero_mem_boundaryDomain (g : ℝ) : (0 : β → LieSpace hG) ∈ boundaryDomain g :=
  fun _ ↦ by simp

/-- The domain contains `A = 0` for `a ≥ 0`. -/
theorem zero_mem_fluctDomain {a : ℝ} (ha : 0 ≤ a) : (0 : β → LieSpace hG) ∈ fluctDomain hG g a :=
  fun _ ↦ by simpa using ha

/-- The domain grows with `a`. -/
theorem fluctDomain_mono {a a' : ℝ} (h : a ≤ a') :
    fluctDomain hG (β := β) g a ⊆ fluctDomain hG g a' :=
  fun _ hA b ↦ (hA b).trans h

/-- **`𝒜` contains the fluctuations with `g ‖A‖_∞ ≤ a`**, for `a < 1/160`. -/
theorem fluctDomain_subset_boundaryDomain {a : ℝ} (ha : a < 1 / 160) :
    fluctDomain hG (β := β) g a ⊆ boundaryDomain g :=
  fun _ hA ↦ mem_boundaryDomain_of_forall_le ha hA

/-- `𝒜` is open, on a finite set of bonds. -/
theorem isOpen_boundaryDomain [Finite β] (g : ℝ) :
    IsOpen (boundaryDomain (β := β) (hG := hG) g) := by
  have h : boundaryDomain (β := β) (hG := hG) g =
      ⋂ b, (fun A : β → LieSpace hG ↦ g * ‖val (A b)‖) ⁻¹' Iio (1 / 160) := by
    ext A
    simp [boundaryDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun b ↦ isOpen_Iio.preimage
    (continuous_const.mul (continuous_norm_val_apply b))

/-! ### The map of a bond on the ball `g ‖X‖ < 1/64` -/

/-- The weight `ω_b` is `C^∞`. -/
theorem contDiff_boundaryWeight (hϑ : 0 < ϑ) (Tb : Set β) (b : β) :
    ContDiff ℝ ∞ (boundaryWeight (hG := hG) g ϑ Tb b) := by
  refine contDiff_iff_contDiffAt.2 fun X ↦ ?_
  by_cases hb : b ∈ Tb
  swap
  · exact contDiffAt_const.congr_of_eventuallyEq
      (.of_forall fun Z ↦ boundaryWeight_of_notMem hb Z)
  by_cases hX : X = 0
  · have hρ : g * boundaryRho hG X < 4 / 3 * ϑ := by
      have h0 : boundaryRho hG X = 0 :=
        le_antisymm (by simpa [hX] using boundaryRho_le (hG := hG) 0) (boundaryRho_nonneg X)
      rw [h0, mul_zero]
      positivity
    have hev : ∀ᶠ Z in 𝓝 X, g * boundaryRho hG Z < 4 / 3 * ϑ :=
      (continuous_const.mul continuous_boundaryRho).continuousAt.eventually_lt
        continuousAt_const hρ
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hev.mono fun Z hZ ↦ boundaryWeight_eq_zero hϑ hb hZ.le)
  · have e : boundaryWeight g ϑ Tb b = boundaryCutoff ∘ fun Z : LieSpace hG ↦
        g * boundaryRho hG Z / ϑ := funext fun Z ↦ boundaryWeight_of_mem hb Z
    rw [e]
    exact (contDiff_boundaryCutoff (k := ⊤)).contDiffAt.comp X
      ((contDiffAt_const.mul (contDiffAt_boundaryRho hX)).div_const _)

/-- `x ↦ Ψ(f x, h x)` is `C^n` where `f` and `h` are, in the domain of the analyticity of `Ψ`. -/
theorem contDiffAt_psi_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : E → LieSpace hG} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    (hx : ‖val (f x)‖ + ‖val (h x)‖ < Real.log 2) :
    ContDiffAt ℝ ∞ (fun y ↦ LieSpace.psi hG (f y) (h y)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ val (f y)) x :=
    (valL (hG := hG)).contDiff.contDiffAt.comp x hf
  have h2 : ContDiffAt ℝ ∞ (fun y ↦ val (h y)) x :=
    (valL (hG := hG)).contDiff.contDiffAt.comp x hh
  have hA : ContDiffAt ℝ ∞ (fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ↦
      CoreLean.psi w.1 w.2) (val (f x), val (h x)) :=
    (analyticOnNhd_psi (val (f x), val (h x)) hx).contDiffAt.restrict_scalars ℝ
  have h3 : ContDiffAt ℝ ∞ ((fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ↦
      CoreLean.psi w.1 w.2) ∘ fun y ↦ (val (f y), val (h y))) x :=
    ContDiffAt.comp x hA (h1.prodMk h2)
  exact (projL hG).contDiff.contDiffAt.comp x h3

/-- `ψ_b` is `C^∞` on the ball `g ‖X‖ < 1/64`, for `‖H(b)‖ ≤ 1/64`. -/
theorem contDiffAt_boundaryBondMap (hg : 0 < g) (hϑ : 0 < ϑ) {b : β}
    (hH : b ∈ Sb → ‖val (H b)‖ ≤ 1 / 64) {X : LieSpace hG} (hX : g * ‖val X‖ < 1 / 64) :
    ContDiffAt ℝ ∞ (boundaryBondMap g ϑ Sb Tb H b) X := by
  by_cases hb : b ∈ Sb
  swap
  · exact contDiffAt_id.congr_of_eventuallyEq
      (.of_forall fun Z ↦ boundaryBondMap_of_notMem hb Z)
  have hf : boundaryBondMap g ϑ Sb Tb H b =
      fun Z ↦ g⁻¹ • LieSpace.psi hG (g • Z) (-(boundaryWeight g ϑ Tb b Z • H b)) :=
    funext fun Z ↦ boundaryBondMap_of_mem hb Z
  rw [hf]
  have hmem : ‖val (g • X)‖ + ‖val (-(boundaryWeight g ϑ Tb b X • H b))‖ < Real.log 2 := by
    have hlog : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have e1 : ‖val (g • X)‖ < 1 / 64 := by
      rwa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
    have e2 : ‖val (-(boundaryWeight g ϑ Tb b X • H b))‖ ≤ 1 / 64 := by
      rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (boundaryWeight_nonneg _ _ _ _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (boundaryWeight_le_one _ _ _ _ _)).trans (hH hb)
    exact (add_lt_add_of_lt_of_le e1 e2).trans (by linarith)
  exact (contDiffAt_psi_comp (contDiffAt_id.const_smul g)
    ((contDiff_boundaryWeight hϑ Tb b).contDiffAt.smul contDiffAt_const).neg hmem).const_smul g⁻¹

/-- **The mean value inequality along a segment for `f - id`, seen through a linear map `L`**: if
`‖L (Df(z) (y - x) - (y - x))‖ ≤ C` at the points `z` of the segment `[x, y]`, then
`‖L ((f y - y) - (f x - x))‖ ≤ C`. -/
theorem norm_map_sub_sub_sub_le_of_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : E → E} {x y : E} {C : ℝ}
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + s • (y - x)))
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖L (fderiv ℝ f (x + s • (y - x)) (y - x) - (y - x))‖ ≤ C) :
    ‖L ((f y - y) - (f x - x))‖ ≤ C := by
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ ↦ L (f (x + s • (y - x)) - (x + s • (y - x))))
      (L (fderiv ℝ f (x + s • (y - x)) (y - x) - (y - x))) (Set.Icc 0 1) s := by
    intro s hs
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    have h1 := (hd s hs).hasFDerivAt.comp_hasDerivAt s hl
    exact (L.hasFDerivAt.comp_hasDerivAt s (h1.sub hl)).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hder
    fun s hs ↦ hb s (Set.Ico_subset_Icc_self hs)
  simpa [map_sub] using h

/-- **A map whose derivative is within `1/2` of the identity on the ball `g ‖X‖ < r`** moves the
differences of points by at most half their size (operator norms of the matrices). -/
theorem norm_val_sub_sub_sub_le_half {f : LieSpace hG → LieSpace hG} {r : ℝ} (hg : 0 < g)
    (hd : ∀ X : LieSpace hG, g * ‖val X‖ < r → DifferentiableAt ℝ f X)
    (hb : ∀ X : LieSpace hG, g * ‖val X‖ < r → ∀ Y : LieSpace hG,
      ‖val (fderiv ℝ f X Y - Y)‖ ≤ 1 / 2 * ‖val Y‖)
    {X X' : LieSpace hG} (hX : g * ‖val X‖ < r) (hX' : g * ‖val X'‖ < r) :
    ‖val ((f X' - X') - (f X - X))‖ ≤ 1 / 2 * ‖val (X' - X)‖ := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, g * ‖val (X + s • (X' - X))‖ < r := by
    intro s hs
    have e : val (X + s • (X' - X)) = (1 - s) • val X + s • val X' := by
      simp only [map_add, map_smul, map_sub]
      module
    have h1 : ‖val (X + s • (X' - X))‖ ≤ (1 - s) * ‖val X‖ + s * ‖val X'‖ := by
      rw [e]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul_of_nonneg (sub_nonneg.2 hs.2), norm_smul_of_nonneg hs.1]
    have h2 : (1 - s) * ‖val X‖ + s * ‖val X'‖ ≤ max ‖val X‖ ‖val X'‖ := by
      have := mul_le_mul_of_nonneg_left (le_max_left ‖val X‖ ‖val X'‖) (sub_nonneg.2 hs.2)
      have := mul_le_mul_of_nonneg_left (le_max_right ‖val X‖ ‖val X'‖) hs.1
      linarith
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) hg.le).trans_lt ?_
    rcases max_choice ‖val X‖ ‖val X'‖ with h | h
    · rw [h]; exact hX
    · rw [h]; exact hX'
  exact norm_map_sub_sub_sub_le_of_segment (valL (hG := hG)) (fun s hs ↦ hd _ (hseg s hs))
    fun s hs ↦ hb _ (hseg s hs) (X' - X)

/-- **A contraction in the operator norm has a fixed point**: if `T` maps the ball `g ‖X‖ ≤ r` to
itself and halves the differences there, it has a fixed point in the ball.  (The norm of `𝔤` is the
Hilbert–Schmidt norm, so that `T` is not a contraction of the metric space `𝔤`; the minimum of
`‖T X - X‖` on the compact ball is `0`.) -/
theorem exists_fixedPoint_of_half {T : LieSpace hG → LieSpace hG} {r : ℝ} (hg : 0 < g)
    (hr : 0 ≤ r) (hT : ∀ X : LieSpace hG, g * ‖val X‖ ≤ r → g * ‖val (T X)‖ ≤ r)
    (hTc : ContinuousOn T {X : LieSpace hG | g * ‖val X‖ ≤ r})
    (hh : ∀ X X' : LieSpace hG, g * ‖val X‖ ≤ r → g * ‖val X'‖ ≤ r →
      ‖val (T X' - T X)‖ ≤ 1 / 2 * ‖val (X' - X)‖) :
    ∃ X : LieSpace hG, g * ‖val X‖ ≤ r ∧ T X = X := by
  have hK : IsCompact {X : LieSpace hG | g * ‖val X‖ ≤ r} := by
    have h : IsCompact (val (hG := hG) ⁻¹' Metric.closedBall 0 (r / g)) :=
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 val_injective))
        |>.isCompact_preimage (isCompact_closedBall _ _)
    convert h using 1
    ext X
    simp [le_div_iff₀ hg, mul_comm]
  obtain ⟨X, hX, hmin⟩ := hK.exists_isMinOn (f := fun X ↦ ‖val (T X - X)‖) ⟨0, by simpa using hr⟩
    ((continuous_val.comp_continuousOn (hTc.sub continuousOn_id)).norm)
  refine ⟨X, hX, sub_eq_zero.1 (val_injective ?_)⟩
  have h1 : ‖val (T X - X)‖ ≤ ‖val (T (T X) - T X)‖ := hmin (hT X hX)
  have h2 := hh X (T X) hX (hT X hX)
  rw [map_zero, ← norm_le_zero_iff]
  linarith

/-! ### The diffeomorphism -/

/-- **`prop:boundary-change`(ii)** (Core): there is an absolute constant `K` such that, if the
boundary field is small on `𝖲`, `‖H(b)‖ ≤ h` with `K h ≤ ϑ`, and `0 < ϑ ≤ 1/64`, then for every
`g > 0` the change of variables `Ψ_{n+1}` (`boundaryChange`) is a `C^∞` diffeomorphism of the
open set `𝒜'` onto `𝒜`, on any finite set `β` of bonds.

The Core's proof, bond by bond (`Ψ_{n+1}` is the product `Pi.map` of the maps `ψ_b`): on the
ball `D_b` of the `A'` with `g ‖A'‖ < 1/64`, `ψ_b(A') = g⁻¹ Ψ(g A', -ω_b(A') H(b))` is `C^∞`
(`contDiff_boundaryCutoff`, `contDiffAt_boundaryRho`, the analyticity of `Ψ`); by
`eq:product-lipschitz` and `|Dω_b(A')δ| ≤ (11/10) ‖φ₁'‖_∞ g ‖δ‖/ϑ`,
`‖Dψ_b(A')δ - δ‖ ≤ (C_Ψ + 11 ‖φ₁'‖_∞/(5 ϑ)) h ‖δ‖ ≤ ‖δ‖/2`, so that `ψ_b` is injective on the
convex set `D_b` with an invertible derivative, and its image contains the ball of the radius
`1/(128 g)` about `ψ_b(0)`, a point of norm at most `h/g`, hence the ball `g ‖A‖ < 1/160`.  The
bound on `Dψ_b` is `exists_norm_val_fderiv_boundaryBondMap_sub_le` (`Core/ChangeTerms.lean`), with
its constant `C`, and `K = 2 C + 16` serves.  For the image, the proof here solves `ψ_b(X) = A(b)`
as a fixed point of `X ↦ A(b) - (ψ_b(X) - X)` on the ball `g ‖X‖ ≤ 1/80`
(`exists_fixedPoint_of_half`). -/
theorem exists_isDiffeomorphOn_boundaryChange :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} [Fintype β]
      {g ϑ h : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 →
      (∀ b ∈ Sb, ‖val (H b)‖ ≤ h) → K * h ≤ ϑ →
      IsDiffeomorphOn ℝ ∞ (boundaryChange g ϑ Sb Tb H) (boundaryPreDomain g ϑ Sb Tb H)
        (boundaryDomain g) := by
  obtain ⟨C, hC, hD⟩ := exists_norm_val_fderiv_boundaryBondMap_sub_le.{u}
  refine ⟨2 * C + 16, by positivity, ?_⟩
  intro N G hG β _ g ϑ h Sb Tb H hg hϑ hϑ' hH hK
  have hKb : ∀ b ∈ Sb, (2 * C + 16) * ‖val (H b)‖ ≤ ϑ := fun b hb ↦
    (mul_le_mul_of_nonneg_left (hH b hb) (by positivity)).trans hK
  have hH16 : ∀ b ∈ Sb, 16 * ‖val (H b)‖ ≤ ϑ := fun b hb ↦ by
    have := hKb b hb
    have := mul_nonneg hC.le (norm_nonneg (val (H b)))
    linarith
  have hH64 : ∀ b ∈ Sb, ‖val (H b)‖ ≤ 1 / 64 := fun b hb ↦ by
    have := hH16 b hb
    have := norm_nonneg (val (H b))
    linarith
  have hs : ∀ b, ∀ X : LieSpace hG, g * ‖val X‖ < 1 / 64 →
      ContDiffAt ℝ ∞ (boundaryBondMap g ϑ Sb Tb H b) X := fun b X hX ↦
    contDiffAt_boundaryBondMap hg hϑ (hH64 b) hX
  have hdiff : ∀ b, ∀ X : LieSpace hG, g * ‖val X‖ < 1 / 64 →
      DifferentiableAt ℝ (boundaryBondMap g ϑ Sb Tb H b) X := fun b X hX ↦
    (hs b X hX).differentiableAt (by simp)
  -- the derivatives are within `1/2` of the identity
  have hhalf : ∀ b, ∀ X : LieSpace hG, g * ‖val X‖ < 1 / 64 → ∀ Y,
      ‖val (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y - Y)‖ ≤ 1 / 2 * ‖val Y‖ := by
    intro b X hX Y
    by_cases hb : b ∈ Sb
    · have hHϑ : ‖val (H b)‖ ≤ ϑ := by
        have := hH16 b hb
        have := norm_nonneg (val (H b))
        linarith
      refine (hD hg hϑ hϑ' hb hHϑ hX Y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [div_le_iff₀ hϑ]
      have := hKb b hb
      have := norm_nonneg (val (H b))
      linarith
    · have e : boundaryBondMap g ϑ Sb Tb H b = id :=
        funext fun Z ↦ boundaryBondMap_of_notMem hb Z
      rw [e, fderiv_id]
      simp
  have hcontr : ∀ b, ∀ X X' : LieSpace hG, g * ‖val X‖ < 1 / 64 → g * ‖val X'‖ < 1 / 64 →
      ‖val ((boundaryBondMap g ϑ Sb Tb H b X' - X') - (boundaryBondMap g ϑ Sb Tb H b X - X))‖ ≤
        1 / 2 * ‖val (X' - X)‖ := fun b X X' hX hX' ↦
    norm_val_sub_sub_sub_le_half hg (hdiff b) (hhalf b) hX hX'
  have hsmooth : ContDiffOn ℝ ∞ (boundaryChange g ϑ Sb Tb H)
      {A' | ∀ b, g * ‖val (A' b)‖ < 1 / 64} := fun A hA ↦
    ContDiffAt.contDiffWithinAt <| contDiffAt_pi.2 fun b ↦ (hs b (A b) (hA b)).comp A
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β ↦ LieSpace hG) b).contDiff.contDiffAt
  have hopen : IsOpen {A' : β → LieSpace hG | ∀ b, g * ‖val (A' b)‖ < 1 / 64} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun b ↦
      isOpen_lt (continuous_const.mul (continuous_norm_val_apply b)) continuous_const
  refine ⟨hsmooth.continuousOn.isOpen_inter_preimage hopen (isOpen_boundaryDomain g),
    hsmooth.mono Set.inter_subset_left, ?_, ?_, ?_⟩
  · -- injectivity
    intro A hA A' hA' hAA'
    funext b
    have h1 := hcontr b _ _ (hA.1 b) (hA'.1 b)
    have h2 : boundaryBondMap g ϑ Sb Tb H b (A b) = boundaryBondMap g ϑ Sb Tb H b (A' b) :=
      congrFun hAA' b
    rw [h2, sub_sub_sub_cancel_left, ← neg_sub, map_neg, norm_neg] at h1
    have h3 : ‖val (A' b - A b)‖ ≤ 0 := by linarith
    exact (sub_eq_zero.1 (val_injective (by rw [norm_le_zero_iff.1 h3, map_zero]))).symm
  · -- the image
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun A hA ↦ hA.2) fun A hA ↦ ?_
    have hex : ∀ b, ∃ X : LieSpace hG, g * ‖val X‖ < 1 / 64 ∧
        boundaryBondMap g ϑ Sb Tb H b X = A b := by
      intro b
      by_cases hb : b ∈ Sb
      swap
      · exact ⟨A b, (hA b).trans (by norm_num), boundaryBondMap_of_notMem hb _⟩
      have hball : ∀ X : LieSpace hG, g * ‖val X‖ ≤ 1 / 80 → g * ‖val X‖ < 1 / 64 :=
        fun X hX ↦ hX.trans_lt (by norm_num)
      obtain ⟨X, hX, hfix⟩ := exists_fixedPoint_of_half (hG := hG) (g := g) (r := 1 / 80)
        (T := fun X ↦ A b - (boundaryBondMap g ϑ Sb Tb H b X - X)) hg (by norm_num)
        (fun X hX ↦ by
          have h1 : g * ‖val (boundaryBondMap g ϑ Sb Tb H b X) - val X‖ ≤
              (1 + 256 * (g * ‖val X‖)) * ‖val (H b)‖ := by
            rw [boundaryBondMap_of_mem hb]
            exact norm_val_boundaryShift_sub_le hg (boundaryWeight_nonneg _ _ _ _ _)
              (boundaryWeight_le_one _ _ _ _ _) (hX.trans (by norm_num))
              ((hH64 b hb).trans (by norm_num))
          have h2 : (1 + 256 * (g * ‖val X‖)) * ‖val (H b)‖ ≤ 5 * ‖val (H b)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          have h3 := hH16 b hb
          have h4 := hA b
          have h5 : ‖val (A b - (boundaryBondMap g ϑ Sb Tb H b X - X))‖ ≤
              ‖val (A b)‖ + ‖val (boundaryBondMap g ϑ Sb Tb H b X) - val X‖ := by
            rw [map_sub, map_sub]
            exact norm_sub_le _ _
          have h6 := mul_le_mul_of_nonneg_left h5 hg.le
          rw [mul_add] at h6
          linarith)
        (continuousOn_const.sub (ContinuousOn.sub (fun X hX ↦
          (hdiff b X (hball X hX)).continuousAt.continuousWithinAt) continuousOn_id))
        (fun X X' hX hX' ↦ by
          have h1 := hcontr b X X' (hball X hX) (hball X' hX')
          rwa [sub_sub_sub_cancel_left, ← neg_sub, map_neg, norm_neg])
      refine ⟨X, hball X hX, ?_⟩
      have h1 : A b - (boundaryBondMap g ϑ Sb Tb H b X - X) - X = 0 := sub_eq_zero.2 hfix
      rw [sub_sub, sub_add_cancel] at h1
      exact (sub_eq_zero.1 h1).symm
    choose X hX hXA using hex
    have e : boundaryChange g ϑ Sb Tb H X = A := funext hXA
    exact ⟨X, ⟨hX, by rw [Set.mem_preimage, e]; exact hA⟩, e⟩
  · -- the derivative is invertible
    intro A hA
    have hdet : (fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det ≠ 0 := by
      rw [boundaryChange, det_fderiv_piMap]
      exact Finset.prod_ne_zero_iff.2 fun b _ ↦
        (LieSpace.det_pos_and_abs_log_abs_det_le _ (by norm_num) (by norm_num)
          (hhalf b (A b) (hA.1 b))).1.ne'
    exact ⟨ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hdet,
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet⟩

end WilsonLoop

end CoreLean
