import CoreLean.WilsonLoop.Core.BoundaryChange
import CoreLean.WilsonLoop.Core.ComponentWeightAlgebra
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.PiMap
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Determinant

/-!
# The terms of the change of variables — `lem:change-terms`(i)–(iii) at a real boundary field

The change of variables `Ψ_{n+1}` of a step (`def:boundary-field`(iv), `boundaryChange`) acts as a
map `ψ_b` on the variable of each bond (`boundaryBondMap`), so that its Jacobian is the product of
the Jacobians of the maps `ψ_b`, and the exponential of the sum of the numbers
`𝗃_b = log |det Dψ_b|` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:change-terms`(i)).
With the algebra of the weights of the components (`Core/ComponentWeightAlgebra.lean`) this gives
the identity `eq:change-terms` of `lem:change-terms`(iii), which moves the Gaussian weight and the
Jacobian of a step to the outer variable.

## Main definitions

* `CoreLean.WilsonLoop.boundaryJacobianTerm g ϑ 𝖲 𝖳 H b X`: `𝗃_b(X, H(b)) = log |det Dψ_b(X)|`,
  the logarithm of the Jacobian of the map of the bond `b` at a real boundary field `H`.

## Main statements

* `boundaryJacobianTerm_of_notMem`, `boundaryJacobianTerm_of_eq_zero`,
  `boundaryJacobianTerm_of_mem_of_mul_boundaryRho_lt`: `𝗃_b = 0` off `𝖲`, at `H(b) = 0`, and at the
  bonds `b ∈ 𝖳` with `g ρ(X) < (4/3)ϑ` (`lem:change-terms`(i)).
* `mul_norm_val_boundaryChange_sub_le`, `mul_norm_val_boundaryChange_sub_le_five_mul`: the change of
  the field `δ = Ψ_{n+1}(A') - A'` (`lem:change-terms`(ii)).
* `exists_norm_val_fderiv_boundaryBondMap_sub_le`: the derivative of `ψ_b` is within
  `C ‖H(b)‖/ϑ` of the identity (the proof of `lem:change-terms`(i) and of
  `prop:boundary-change`(ii)).
* `abs_fderiv_boundaryRho_le`: `|Dρ(X) Y| ≤ (11/10) ‖Y‖` off `0`, uniformly in `N`.
* `exists_pos_det_fderiv_boundaryBondMap_and_abs_boundaryJacobianTerm_le`: the positivity of the
  Jacobians and the bound `eq:change-jacobian` (`lem:change-terms`(i)), from the derivative bound.
* `abs_det_fderiv_boundaryChange_eq_exp_sum`, `det_fderiv_boundaryChange_eq_exp_sum`:
  `det DΨ_{n+1}(A') = exp Σ_b 𝗃_b(A'(b))` (`lem:change-terms`(i)).
* `exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq`,
  `exists_exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq`: `eq:change-terms`
  (`lem:change-terms`(iii)) for every family of forms `𝔨_𝒳` on a partition of the bonds.

## Implementation notes

* **`𝗃_b` is `log |det|`, at a real boundary field.**  The Core defines `𝗃_b = tr log Dψ_b` by the
  logarithm series of `Dψ_b = 1 + E`, `‖E‖ ≤ 1/2`, and proves `det Dψ_b = exp 𝗃_b`.  For a real
  boundary field `Dψ_b` is a real linear map of `𝔤`, and the two agree wherever the series
  converges (not proved here); here `𝗃_b` is `Real.log |det Dψ_b|`, as `realJacobianTerm` is for
  `lem:jacobian-factor`, which is defined everywhere, so that `|det DΨ_{n+1}| = exp Σ_b 𝗃_b`
  wherever the maps `ψ_b` have invertible derivatives (`abs_det_fderiv_boundaryChange_eq_exp_sum`),
  the form that `eq:change-terms` uses.
* **Complex boundary fields are not covered** (a debt): the Core takes `h` with values in `𝔤^c`,
  and states the holomorphy of `𝗃_b` in `h(b)`, that it is real for real `h`, the bound
  `eq:change-jacobian` and (ii) at complex `h`.  The map `ψ_b` (`boundaryShift`) takes a boundary
  field with values in `𝔤` only, and the real `log |det|` will need a complex counterpart.
* **The derivative of `ψ_b`.**  `exists_norm_val_fderiv_boundaryBondMap_sub_le` is the bound
  `‖Dψ_b - 1‖ ≤ C ‖H(b)‖/ϑ` of the Core's proof.  It does not use the derivatives of `Ψ` in its two
  arguments: `ψ_b` is differentiable since `Ψ` is analytic, and `eq:product-lipschitz`
  (`CoreLean.psi_lipschitz`) bounds its difference quotients along a line, so that only the
  derivative of `ω_b` is needed (`differentiableAt_boundaryWeight_and_abs_fderiv_le`).  The bound
  is also the analytic content of `exists_isDiffeomorphOn_boundaryChange`
  (`prop:boundary-change`(ii)).  The positivity of the Jacobians and the bound of `log |det|` follow
  from it by `LinearMap.det_one_sub_pos_of_norm_comp_le` and
  `LinearMap.abs_log_abs_det_one_add_le_of_norm_comp_le`.
* **The sums run over all bonds.**  The Core sums over `b ∈ 𝖲`; off `𝖲` the map `ψ_b` is the
  identity and `𝗃_b = 0` (`boundaryJacobianTerm_of_notMem`).
* **The constants.**  The bound (ii) is `g ‖δ(b)‖ ≤ 5 ‖H(b)‖`, weaker than the Core's `2 ‖H(b)‖`:
  it rests on upstream's constant `C_Ψ = 256` of `eq:product-lipschitz` (`CoreLean.psi_lipschitz`),
  where the Core has `64`; the form `(1 + 256 g ‖A'(b)‖) ‖H(b)‖` is the Core's
  `(1 + C_Ψ g ‖A'(b)‖) ‖H(b)‖`.  As in `exists_isDiffeomorphOn_boundaryChange`, the smallness
  `‖H(b)‖ ≤ ϑ/(2C₁₃)` of (i) is `K ‖H(b)‖ ≤ ϑ` with an absolute constant `K`, and the constant
  `C_𝗃 = 4 dim 𝔤 (C_Ψ c_bc + 3 ‖φ₁'‖_∞)` is `C dim 𝔤` with an absolute constant `C`; both come
  from the one absolute constant of the derivative bound.

## References

* Core, `lem:change-terms` and its proof, `def:boundary-field`(iv), `prop:boundary-change`(ii),
  `lem:product`, `lem:component-weight`(ii), `eq:weight-change`, `eq:change-terms`.
-/

noncomputable section

open Filter Topology

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

universe u v

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

/-! ### The map of a bond at a vanishing boundary field -/

/-- **No move at a vanishing boundary field**: `ψ(A') = A'` if `H = 0`, for `g ≠ 0` and
`|g| ‖A'‖ < 1/4` (`Ψ(X, 0) = X`). -/
theorem boundaryShift_zero_field {g : ℝ} (hg : g ≠ 0) (w : ℝ) {X : LieSpace hG}
    (hX : |g| * ‖val X‖ < 1 / 4) : boundaryShift hG g w 0 X = X := by
  rw [boundaryShift, smul_zero, neg_zero, LieSpace.psi_zero_right (by rwa [map_smul, norm_smul,
    Real.norm_eq_abs]), smul_smul, inv_mul_cancel₀ hg, one_smul]

/-- The functions with `|g| ‖A'‖ < 1/4` form an open set. -/
theorem isOpen_setOf_abs_mul_norm_val_lt (g : ℝ) :
    IsOpen {X : LieSpace hG | |g| * ‖val X‖ < 1 / 4} :=
  isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_val)) continuous_const

/-! ### The numbers `𝗃_b` -/

variable (g ϑ : ℝ) (Sb Tb : Set β) (H : β → LieSpace hG) (b : β) (X : LieSpace hG)

/-- **The term `𝗃_b` of the Jacobian** (Core, `lem:change-terms`(i)), at a boundary field `H`
with values in `𝔤`: `𝗃_b(X, H(b)) = log |det Dψ_b(X)|`, the logarithm of the absolute value of
the Jacobian of the map `ψ_b` of the bond `b` (`boundaryBondMap`) at `X`.  The Core's
`tr log Dψ_b` is this number where `‖Dψ_b - 1‖ ≤ 1/2` (see the module docstring); the case of a
complex boundary field is a debt. -/
def boundaryJacobianTerm : ℝ :=
  Real.log |(fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det|

variable {g ϑ Sb Tb H b X}

/-- The Jacobian of `ψ_b` is `1` where `ψ_b` is the identity near `X`. -/
theorem det_fderiv_boundaryBondMap_of_eventuallyEq
    (h : boundaryBondMap g ϑ Sb Tb H b =ᶠ[𝓝 X] id) :
    (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det = 1 := by
  rw [h.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
    LinearMap.det_id]

/-- `𝗃_b = 0` where `ψ_b` is the identity near `X`. -/
theorem boundaryJacobianTerm_of_eventuallyEq
    (h : boundaryBondMap g ϑ Sb Tb H b =ᶠ[𝓝 X] id) : boundaryJacobianTerm g ϑ Sb Tb H b X = 0 := by
  rw [boundaryJacobianTerm, det_fderiv_boundaryBondMap_of_eventuallyEq h, abs_one, Real.log_one]

theorem eventuallyEq_boundaryBondMap_of_notMem (hb : b ∉ Sb) :
    boundaryBondMap g ϑ Sb Tb H b =ᶠ[𝓝 X] id :=
  .of_forall fun _ ↦ boundaryBondMap_of_notMem hb _

/-- **The Jacobian of `ψ_b` is `1` off `𝖲`**: `ψ_b` is the identity. -/
theorem det_fderiv_boundaryBondMap_of_notMem (hb : b ∉ Sb) :
    (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det = 1 :=
  det_fderiv_boundaryBondMap_of_eventuallyEq (eventuallyEq_boundaryBondMap_of_notMem hb)

/-- **`𝗃_b = 0` off `𝖲`** (Core, the proof of `lem:change-terms`(i)): `ψ_b` is the identity. -/
theorem boundaryJacobianTerm_of_notMem (hb : b ∉ Sb) : boundaryJacobianTerm g ϑ Sb Tb H b X = 0 :=
  boundaryJacobianTerm_of_eventuallyEq (eventuallyEq_boundaryBondMap_of_notMem hb)

/-- **`𝗃_b` vanishes at `H(b) = 0`** (Core, `lem:change-terms`(i)), for `g ≠ 0` and
`|g| ‖X‖ < 1/4`: then `ψ_b` is the identity near `X` (`Ψ(X, 0) = X`). -/
theorem boundaryJacobianTerm_of_eq_zero (hg : g ≠ 0) (hH : H b = 0) (hX : |g| * ‖val X‖ < 1 / 4) :
    boundaryJacobianTerm g ϑ Sb Tb H b X = 0 := by
  refine boundaryJacobianTerm_of_eventuallyEq <|
    Filter.eventually_of_mem ((isOpen_setOf_abs_mul_norm_val_lt g).mem_nhds hX) fun Y hY ↦ ?_
  by_cases hb : b ∈ Sb
  · rw [boundaryBondMap_of_mem hb, hH, boundaryShift_zero_field hg _ hY, id]
  · exact boundaryBondMap_of_notMem hb Y

/-- **`𝗃_b` vanishes below the threshold** (Core, `lem:change-terms`(i)): at a bond `b ∈ 𝖳` with
`g ρ(X) < (4/3)ϑ`, for `g > 0`, `ϑ > 0` and `g ‖X‖ < 1/4`, the weight `ω_b` vanishes near `X`, so
that `ψ_b` is the identity there. -/
theorem boundaryJacobianTerm_of_mem_of_mul_boundaryRho_lt (hg : 0 < g) (hϑ : 0 < ϑ) (hb : b ∈ Tb)
    (hX : g * ‖val X‖ < 1 / 4) (hρ : g * boundaryRho hG X < 4 / 3 * ϑ) :
    boundaryJacobianTerm g ϑ Sb Tb H b X = 0 := by
  have hU : IsOpen {Y : LieSpace hG | g * boundaryRho hG Y < 4 / 3 * ϑ} :=
    isOpen_lt (continuous_const.mul continuous_boundaryRho) continuous_const
  refine boundaryJacobianTerm_of_eventuallyEq <| Filter.eventually_of_mem (Filter.inter_mem
    ((isOpen_setOf_abs_mul_norm_val_lt g).mem_nhds (by rwa [abs_of_pos hg]))
    (hU.mem_nhds hρ)) fun Y ⟨hY, hYρ⟩ ↦ ?_
  by_cases hbS : b ∈ Sb
  · rw [boundaryBondMap_of_mem hbS, boundaryWeight_eq_zero hϑ hb hYρ.le,
      boundaryShift_zero_weight hg.ne' _ hY, id]
  · exact boundaryBondMap_of_notMem hbS Y

/-! ### The change of the field: `lem:change-terms`(ii) -/

section ChangeOfField

variable {A : β → LieSpace hG}

/-- **The change of the field** (Core, `lem:change-terms`(ii), with upstream's constant
`C_Ψ = 256` of `eq:product-lipschitz`): `g ‖δ(b)‖ ≤ (1 + 256 g ‖A'(b)‖) ‖H(b)‖` for
`δ = Ψ_{n+1}(A') - A'`, `g > 0`, `g ‖A'(b)‖ ≤ 1/32` and `‖H(b)‖ ≤ 1/32`.  The change vanishes off
`𝖲` (`boundaryChange_apply_of_notMem`) and where `ω_b(A'(b)) = 0`
(`boundaryChange_apply_of_weight_eq_zero`).  The Core states (ii) also at a boundary field with
values in `𝔤^c`, which is not covered (see the module docstring). -/
theorem mul_norm_val_boundaryChange_sub_le (hg : 0 < g) (hA : g * ‖val (A b)‖ ≤ 1 / 32)
    (hH : ‖val (H b)‖ ≤ 1 / 32) :
    g * ‖val (boundaryChange g ϑ Sb Tb H A b) - val (A b)‖ ≤
      (1 + 256 * (g * ‖val (A b)‖)) * ‖val (H b)‖ := by
  by_cases hb : b ∈ Sb
  · rw [boundaryChange_apply_of_mem hb]
    exact norm_val_boundaryShift_sub_le hg (boundaryWeight_nonneg _ _ _ _ _)
      (boundaryWeight_le_one _ _ _ _ _) hA hH
  · rw [boundaryChange_apply_of_notMem hb, sub_self, norm_zero, mul_zero]
    positivity

/-- **The change of the field** (Core, `lem:change-terms`(ii)): `g ‖δ(b)‖ ≤ 5 ‖H(b)‖` for
`g ‖A'(b)‖ ≤ 1/64` and `‖H(b)‖ ≤ 1/32`.  **Weaker than the Core**, which has `2 ‖H(b)‖` from its
`C_Ψ = 64`: upstream's `C_Ψ` is `256` (ledger #508); the bound is restored with `C_Ψ = 64` in
`CoreLean.psi_lipschitz`. -/
theorem mul_norm_val_boundaryChange_sub_le_five_mul (hg : 0 < g) (hA : g * ‖val (A b)‖ ≤ 1 / 64)
    (hH : ‖val (H b)‖ ≤ 1 / 32) :
    g * ‖val (boundaryChange g ϑ Sb Tb H A b) - val (A b)‖ ≤ 5 * ‖val (H b)‖ := by
  refine (mul_norm_val_boundaryChange_sub_le hg (hA.trans (by norm_num)) hH).trans ?_
  gcongr
  linarith

end ChangeOfField

/-! ### The derivative of `ρ` and of the weights -/

/-- The derivative along a line: `d/dt f(x + ty) = Df(x) y` at `t = 0`. -/
theorem hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (y : E) : HasDerivAt (fun t : ℝ ↦ f (x + t • y)) (f' y) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hf' : HasFDerivAt f f' (x + (0 : ℝ) • y) := by simpa using hf
  exact hf'.comp_hasDerivAt (0 : ℝ) hl

/-- The derivative of `t ↦ (a + tb)^q` at `0` in a normed algebra is `Σ_{i<q} a^i b a^{q-1-i}`. -/
theorem hasDerivAt_add_smul_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (a b : 𝔸) (q : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (a + t • b) ^ q)
      (∑ i ∈ Finset.range q, a ^ i * b * a ^ (q - 1 - i)) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ a + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  induction q with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : 𝔸)
  | succ q ih =>
    have h := ih.fun_mul hl
    simp only [zero_smul, add_zero, ← pow_succ] at h
    refine h.congr_deriv ?_
    rw [Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [mul_assoc _ _ a, ← pow_succ]
      congr 2
      omega
    · simp

/-- An entry of a matrix is bounded by its operator norm. -/
theorem norm_entry_le_l2_opNorm (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1 : ℂ))
  have h' := (PiLp.norm_apply_le _ i).trans h
  simpa using h'

/-- **`|Tr(A^m B)| ≤ (Σ_i |λ_i|^m) ‖B‖`** for a Hermitian matrix `A` with the eigenvalues `λ_i`
(operator norm): the trace in an orthonormal basis of eigenvectors of `A`. -/
theorem norm_trace_pow_mul_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (B : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) :
    ‖(A ^ m * B).trace‖ ≤ (∑ i, |hA.eigenvalues i| ^ m) * ‖B‖ := by
  set U := hA.eigenvectorUnitary with hU
  set M : Matrix (Fin N) (Fin N) ℂ := star (U : Matrix (Fin N) (Fin N) ℂ) * B * U with hM
  have hMB : ‖M‖ ≤ ‖B‖ := by
    rw [hM, CStarRing.norm_mul_coe_unitary, CStarRing.norm_mem_unitary_mul _
      (Unitary.star_mem U.2)]
  have e : (A ^ m * B).trace = ∑ i, ((hA.eigenvalues i : ℂ) ^ m) * M i i := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← hM, Matrix.trace]
    simp [Matrix.diagonal_mul]
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_entry_le_l2_opNorm M i i).trans hMB)
    (by positivity)

/-- The power mean inequality `Σ_i a_i^{p-1} ≤ n^{1/p} (Σ_i a_i^p)^{1-1/p}` for `a_i ≥ 0`. -/
theorem sum_pow_pred_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {p : ℕ}
    (hp : 2 ≤ p) :
    ∑ i, a i ^ (p - 1) ≤
      (Fintype.card ι : ℝ) ^ (1 / p : ℝ) * (∑ i, a i ^ p) ^ (1 - 1 / p : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hq : (p : ℝ).HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := fun _ : ι ↦ (1 : ℝ))
    (g := fun i ↦ a i ^ (p - 1)) hq (fun _ _ ↦ zero_le_one) fun i _ ↦ pow_nonneg (ha i) _
  have e : ∀ i, (a i ^ (p - 1)) ^ ((p : ℝ) / (p - 1)) = a i ^ p := fun i ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i), ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [sub_ne_zero.2 hp1.ne']
  have e' : 1 / ((p : ℝ) / (p - 1)) = 1 - 1 / p := by
    field_simp
  simpa [e, e'] using h

/-- The derivative of `t ↦ Tr (A + tB)^p` at `0` is `p Tr(A^{p-1} B)`. -/
theorem hasDerivAt_trace_pow (A B : Matrix (Fin N) (Fin N) ℂ) (p : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ((A + t • B) ^ p).trace) (p * (A ^ (p - 1) * B).trace) 0 := by
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℝ ℂ)
  have hL : ∀ M, L M = M.trace := fun _ ↦ rfl
  have h : HasDerivAt (fun t : ℝ ↦ L ((A + t • B) ^ p))
      (L (∑ i ∈ Finset.range p, A ^ i * B * A ^ (p - 1 - i))) 0 :=
    L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul_pow A B p)
  simp only [hL, Matrix.trace_sum] at h
  refine h.congr_deriv ?_
  rw [Finset.sum_congr rfl fun i hi ↦ show _ = (A ^ (p - 1) * B).trace by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add]
    congr 3
    have := Finset.mem_range.1 hi
    omega]
  simp

/-- **The derivative of `ρ` is bounded by `11/10`** in the operator norm, off `0`:
`Dρ(X) Y = Tr(X^{p-1} Y)/ρ(X)^{p-1}` and `Σ_i |λ_i|^{p-1} ≤ N^{1/p} ρ(X)^{p-1}`. -/
theorem abs_fderiv_boundaryRho_le {X : LieSpace hG} (hX : X ≠ 0) (Y : LieSpace hG) :
    |fderiv ℝ (boundaryRho hG) X Y| ≤ 11 / 10 * ‖val Y‖ := by
  set p := boundaryExponent N with hp
  have hp2 : 2 ≤ p := by
    have h0 := boundaryExponent_ne_zero N
    obtain ⟨k, hk⟩ := even_boundaryExponent N
    omega
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hH := LieSpace.isHermitian_val X
  set S : ℝ := (val X ^ p).trace.re with hS
  have hSsum : S = ∑ i, |hH.eigenvalues i| ^ p := hH.re_trace_pow_of_even (even_boundaryExponent N)
  have hSpos : 0 < S := by
    have h0 : 0 < ‖val X‖ := norm_pos_iff.2 fun h ↦ hX (val_injective (by rw [h, map_zero]))
    exact (pow_pos h0 _).trans_le (hH.l2_opNorm_pow_le_re_trace_pow
      (even_boundaryExponent N) (boundaryExponent_ne_zero N))
  -- the derivative along the line `X + tY`
  have h1 : HasDerivAt (fun t : ℝ ↦ boundaryRho hG (X + t • Y))
      (fderiv ℝ (boundaryRho hG) X Y) 0 := by
    have hd := ((contDiffAt_boundaryRho hX (k := 1)).differentiableAt (by simp)).hasFDerivAt
    exact hasDerivAt_comp_line hd Y
  have h2 : HasDerivAt (fun t : ℝ ↦ boundaryRho hG (X + t • Y))
      ((p * (val X ^ (p - 1) * val Y).trace).re * (1 / p) * S ^ (1 / p - 1 : ℝ)) 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_trace_pow (val X) (val Y) p)
    have h' := h.rpow_const (p := (1 / p : ℝ)) (Or.inl (by simpa [hS] using hSpos.ne'))
    simpa [boundaryRho, hS, Function.comp_def] using h'
  rw [h1.unique h2]
  have e : (p * (val X ^ (p - 1) * val Y).trace).re * (1 / p) * S ^ (1 / p - 1 : ℝ) =
      (val X ^ (p - 1) * val Y).trace.re * S ^ (1 / p - 1 : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    field_simp
  have hT : |(val X ^ (p - 1) * val Y).trace.re| ≤
      11 / 10 * S ^ (1 - 1 / p : ℝ) * ‖val Y‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_trace_pow_mul_le hH _ _).trans ?_)
    gcongr
    refine (sum_pow_pred_le _ (fun i ↦ abs_nonneg _) hp2).trans ?_
    rw [← hSsum, Fintype.card_fin]
    gcongr
    exact rpow_boundaryExponent_le N
  rw [e, abs_mul, abs_of_nonneg (Real.rpow_nonneg hSpos.le _)]
  calc _ ≤ 11 / 10 * S ^ (1 - 1 / p : ℝ) * ‖val Y‖ * S ^ (1 / p - 1 : ℝ) := by gcongr
    _ = 11 / 10 * ‖val Y‖ * (S ^ (1 - 1 / p : ℝ) * S ^ (1 / p - 1 : ℝ)) := by ring
    _ = 11 / 10 * ‖val Y‖ := by
      rw [← Real.rpow_add hSpos]
      simp

/-- The derivative of the cut-off `φ₁` is bounded. -/
theorem exists_abs_deriv_boundaryCutoff_le :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ t, |deriv boundaryCutoff t| ≤ Λ := by
  have hc : Continuous (deriv boundaryCutoff) :=
    (contDiff_boundaryCutoff (k := 1)).continuous_deriv (by simp)
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc (a := (4 / 3 : ℝ)) (b := 5 / 3)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max Λ 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (4 / 3 : ℝ) (5 / 3)
  · exact (hΛ t ht).trans (le_max_left _ _)
  have h0 : deriv boundaryCutoff t = 0 := by
    rcases not_and_or.1 ht with h | h
    · have : boundaryCutoff =ᶠ[𝓝 t] fun _ ↦ 0 :=
        (eventually_lt_nhds (not_le.1 h)).mono fun s hs ↦ boundaryCutoff_eq_zero_of_le hs.le
      rw [this.deriv_eq, deriv_const]
    · have : boundaryCutoff =ᶠ[𝓝 t] fun _ ↦ 1 :=
        (eventually_gt_nhds (not_le.1 h)).mono fun s hs ↦ boundaryCutoff_eq_one_of_le hs.le
      rw [this.deriv_eq, deriv_const]
  rw [h0, abs_zero]
  exact le_max_right _ _

/-- **The derivative of the weight `ω_b`**: `ω_b` is differentiable, and
`|Dω_b(X) Y| ≤ (11/10) Λ g ‖Y‖/ϑ` for a bound `Λ` of `|φ₁'|`. -/
theorem differentiableAt_boundaryWeight_and_abs_fderiv_le {Λ : ℝ} (hΛ₀ : 0 ≤ Λ)
    (hΛ : ∀ t, |deriv boundaryCutoff t| ≤ Λ) {β : Type*} {g ϑ : ℝ} (hg : 0 < g) (hϑ : 0 < ϑ)
    (Tb : Set β) (b : β) (X : LieSpace hG) :
    DifferentiableAt ℝ (boundaryWeight g ϑ Tb b) X ∧
      ∀ Y, |fderiv ℝ (boundaryWeight g ϑ Tb b) X Y| ≤ 11 / 10 * Λ * g * ‖val Y‖ / ϑ := by
  have hconst : ∀ c : ℝ, boundaryWeight g ϑ Tb b =ᶠ[𝓝 X] (fun _ ↦ c) →
      DifferentiableAt ℝ (boundaryWeight g ϑ Tb b) X ∧
        ∀ Y, |fderiv ℝ (boundaryWeight g ϑ Tb b) X Y| ≤ 11 / 10 * Λ * g * ‖val Y‖ / ϑ := by
    intro c hc
    refine ⟨(differentiableAt_const c).congr_of_eventuallyEq hc, fun Y ↦ ?_⟩
    rw [hc.fderiv_eq]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, abs_zero]
    positivity
  by_cases hb : b ∈ Tb
  swap
  · exact hconst 1 (.of_forall fun Z ↦ boundaryWeight_of_notMem hb Z)
  by_cases hX : X = 0
  · refine hconst 0 ?_
    have hρ : g * boundaryRho hG X < 4 / 3 * ϑ := by
      have h0 : boundaryRho hG X ≤ 0 := by simpa [hX] using boundaryRho_le (hG := hG) 0
      nlinarith
    have hev : ∀ᶠ Z in 𝓝 X, g * boundaryRho hG Z < 4 / 3 * ϑ :=
      (continuous_const.mul continuous_boundaryRho).continuousAt.eventually_lt
        continuousAt_const hρ
    exact hev.mono fun Z hZ ↦ boundaryWeight_eq_zero hϑ hb hZ.le
  have hρ := ((contDiffAt_boundaryRho hX (k := 1)).differentiableAt (by simp)).hasFDerivAt
  have hφ : HasDerivAt boundaryCutoff (deriv boundaryCutoff (g * boundaryRho hG X / ϑ))
      (g * boundaryRho hG X / ϑ) :=
    ((contDiff_boundaryCutoff (k := 1)).differentiable (by simp) _).hasDerivAt
  have hin : HasFDerivAt (fun Z ↦ g * boundaryRho hG Z / ϑ)
      ((g / ϑ) • fderiv ℝ (boundaryRho hG) X) X := by
    refine (hρ.const_mul (g / ϑ)).congr_of_eventuallyEq (.of_forall fun Z ↦ ?_)
    ring
  have h := hφ.comp_hasFDerivAt X hin
  have e : boundaryWeight g ϑ Tb b = boundaryCutoff ∘ fun Z : LieSpace hG ↦
      g * boundaryRho hG Z / ϑ := funext fun Z ↦ boundaryWeight_of_mem hb Z
  rw [e]
  refine ⟨h.differentiableAt, fun Y ↦ ?_⟩
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, abs_mul]
  rw [abs_of_pos (div_pos hg hϑ)]
  calc _ ≤ Λ * (g / ϑ * (11 / 10 * ‖val Y‖)) := by
        gcongr
        exacts [hΛ _, abs_fderiv_boundaryRho_le hX Y]
    _ = _ := by ring

/-- `Ψ` is differentiable on `𝔤` along differentiable functions with `‖X‖ + ‖Y‖ < log 2`. -/
theorem differentiableAt_psi_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : E → LieSpace hG} {x : E} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (hx : ‖val (f x)‖ + ‖val (h x)‖ < Real.log 2) :
    DifferentiableAt ℝ (fun y ↦ LieSpace.psi hG (f y) (h y)) x := by
  have h1 : DifferentiableAt ℝ (fun y ↦ val (f y)) x :=
    (valL (hG := hG)).hasFDerivAt.differentiableAt.comp x hf
  have h2 : DifferentiableAt ℝ (fun y ↦ val (h y)) x :=
    (valL (hG := hG)).hasFDerivAt.differentiableAt.comp x hh
  have hA := (analyticOnNhd_psi (val (f x), val (h x)) hx).differentiableAt.restrictScalars ℝ
  have h3 : DifferentiableAt ℝ ((fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ↦
      CoreLean.psi w.1 w.2) ∘ fun y ↦ (val (f y), val (h y))) x :=
    DifferentiableAt.comp x hA (h1.prodMk h2)
  exact (projL hG).hasFDerivAt.differentiableAt.comp x h3

/-! ### The Jacobian of a bond: `lem:change-terms`(i) -/

/-- **The derivative of `ψ_b` is near the identity** (Core, the proof of `lem:change-terms`(i), and
of `prop:boundary-change`(ii), at a boundary field with values in `𝔤`): there is an absolute
constant `C` such that, for `g > 0`, `0 < ϑ ≤ 1/64`, `b ∈ 𝖲`, `‖H(b)‖ ≤ ϑ` and `g ‖X‖ < 1/64`,
`‖Dψ_b(X) Y - Y‖ ≤ C ‖H(b)‖/ϑ · ‖Y‖` (operator norms of the matrices).

The Core's proof: `ψ_b(X) = g⁻¹ Ψ(g X, -ω_b(X) H(b))`; by `eq:product-lipschitz` the derivative of
`Ψ` in its first argument differs from the identity by at most `C_Ψ ‖H(b)‖` and that in its second
argument has a norm of at most `1 + C_Ψ g ‖X‖`, and `|Dω_b(X) Y| ≤ (11/10) ‖φ₁'‖_∞ g ‖Y‖/ϑ`
(`ρ` is a norm with `ρ ≤ (11/10) ‖·‖`, `C^∞` off `0`, and `ω_b` vanishes near `0` at the bonds of
`𝖳`); so `C = C_Ψ/64 + (1 + C_Ψ/64)(11/10) ‖φ₁'‖_∞` serves, with `ϑ ≤ 1/64`.  The Core has the
constant `C_Ψ + (11/5) ‖φ₁'‖_∞/ϑ` in front of `‖H(b)‖`.  The proof here
bounds the difference quotients of `ψ_b` by `CoreLean.psi_lipschitz` instead of differentiating
`Ψ` in its two arguments.  This
is also the analytic content of `exists_isDiffeomorphOn_boundaryChange`. -/
theorem exists_norm_val_fderiv_boundaryBondMap_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u}
      {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} {X : LieSpace hG},
      0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → b ∈ Sb → ‖val (H b)‖ ≤ ϑ → g * ‖val X‖ < 1 / 64 →
      ∀ Y, ‖val (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y - Y)‖ ≤
        C * ‖val (H b)‖ / ϑ * ‖val Y‖ := by
  obtain ⟨Λ, hΛ₀, hΛ⟩ := exists_abs_deriv_boundaryCutoff_le
  refine ⟨4 + 11 / 2 * Λ, by positivity, ?_⟩
  intro N G hG β g ϑ Sb Tb H b X hg hϑ hϑ' hb hH hX Y
  obtain ⟨hWd, hWb⟩ :=
    differentiableAt_boundaryWeight_and_abs_fderiv_le (hG := hG) hΛ₀ hΛ hg hϑ Tb b X
  set W : LieSpace hG → ℝ := boundaryWeight g ϑ Tb b with hW
  have hH32 : ‖val (H b)‖ ≤ 1 / 64 := hH.trans hϑ'
  have hH0 := norm_nonneg (val (H b))
  have hW0 : ∀ Z, 0 ≤ W Z := boundaryWeight_nonneg g ϑ Tb b
  have hW1 : ∀ Z, W Z ≤ 1 := boundaryWeight_le_one g ϑ Tb b
  have ngX : ∀ Z : LieSpace hG, ‖val (g • Z)‖ = g * ‖val Z‖ := fun Z ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
  have nwH : ∀ Z, ‖val (-(W Z • H b))‖ ≤ ‖val (H b)‖ := fun Z ↦ by
    rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW0 Z)]
    exact mul_le_of_le_one_left hH0 (hW1 Z)
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  -- `ψ_b` is differentiable at `X`
  have hf : boundaryBondMap g ϑ Sb Tb H b =
      fun Z ↦ g⁻¹ • LieSpace.psi hG (g • Z) (-(W Z • H b)) :=
    funext fun Z ↦ boundaryBondMap_of_mem hb Z
  have hd : DifferentiableAt ℝ (boundaryBondMap g ϑ Sb Tb H b) X := by
    rw [hf]
    refine (differentiableAt_psi_comp (differentiableAt_id.const_smul g)
      (hWd.smul_const (H b)).neg ?_).const_smul g⁻¹
    have h2 := nwH X
    have h1 : ‖val (g • X)‖ < 1 / 64 := by rwa [ngX]
    exact (add_lt_add_of_lt_of_le h1 (h2.trans hH32)).trans (by linarith)
  -- the difference quotients along the line `X + tY`
  set F : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦
    val (boundaryBondMap g ϑ Sb Tb H b (X + t • Y) - (X + t • Y)) with hF
  have hFd : HasDerivAt F (val (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y - Y)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ boundaryBondMap g ϑ Sb Tb H b (X + t • Y))
        (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y) 0 :=
      hasDerivAt_comp_line hd.hasFDerivAt Y
    have h2 : HasDerivAt (fun t : ℝ ↦ X + t • Y) Y 0 :=
      hasDerivAt_comp_line (hasFDerivAt_id X) Y
    exact (valL (hG := hG)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.sub h2)
  have hWl : HasDerivAt (fun t : ℝ ↦ W (X + t • Y)) (fderiv ℝ W X Y) 0 :=
    hasDerivAt_comp_line hWd.hasFDerivAt Y
  have hlim1 := (hasDerivAt_iff_tendsto_slope.1 hFd).norm.const_mul g
  have hlim2 := ((hasDerivAt_iff_tendsto_slope.1 hWl).abs.const_mul (5 * ‖val (H b)‖)).const_add
    (256 * ‖val (H b)‖ * (g * ‖val Y‖))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, g * ‖val (X + t • Y)‖ < 1 / 64 := by
    refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt ?_ continuousAt_const (by simpa using hX))
    exact (continuous_const.mul (continuous_val.comp (by fun_prop)).norm).continuousAt
  have key := le_of_tendsto_of_tendsto hlim1 hlim2 (by
    filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < |t| := abs_pos.2 ht0
    set Z := X + t • Y with hZ
    -- `eq:product-lipschitz` between the points `X` and `Z = X + tY`
    have hL := psi_lipschitz (X := val (g • X)) (Y := val (-(W X • H b))) (X' := val (g • Z))
      (Y' := val (-(W Z • H b))) (by rw [ngX]; linarith) ((nwH X).trans (by linarith))
      (by rw [ngX]; linarith) ((nwH Z).trans (by linarith))
    have hval : ∀ V : LieSpace hG, g * ‖val V‖ < 1 / 64 →
        g • val (boundaryBondMap g ϑ Sb Tb H b V) =
          CoreLean.psi (val (g • V)) (val (-(W V • H b))) := fun V hV ↦ by
      rw [hf]
      simp only
      rw [map_smul, smul_smul, mul_inv_cancel₀ hg.ne', one_smul, LieSpace.val_psi]
      have := nwH V
      rw [ngX]
      linarith
    have hZX : ‖val (g • Z) - val (g • X)‖ = |t| * (g * ‖val Y‖) := by
      rw [← map_sub, ← smul_sub, ngX, hZ, add_sub_cancel_left, map_smul, norm_smul,
        Real.norm_eq_abs]
      ring
    have hWW : ‖val (-(W Z • H b)) - val (-(W X • H b))‖ = |W Z - W X| * ‖val (H b)‖ := by
      rw [← map_sub, ← neg_sub', ← sub_smul, map_neg, norm_neg, map_smul, norm_smul,
        Real.norm_eq_abs]
    rw [hZX, hWW, ← hval Z ht, ← hval X hX] at hL
    have hmain : g * ‖F t - F 0‖ ≤
        256 * ‖val (H b)‖ * (|t| * (g * ‖val Y‖)) + 5 * ‖val (H b)‖ * |W Z - W X| := by
      have e : g • (F t - F 0) =
          (g • val (boundaryBondMap g ϑ Sb Tb H b Z) - g • val (boundaryBondMap g ϑ Sb Tb H b X) -
            (val (g • Z) - val (g • X)) - (val (-(W Z • H b)) - val (-(W X • H b)))) +
            (val (-(W Z • H b)) - val (-(W X • H b))) := by
        simp only [hF, ← hZ, zero_smul, add_zero, map_sub, map_smul]
        module
      rw [show g * ‖F t - F 0‖ = ‖g • (F t - F 0)‖ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg], e]
      refine (norm_add_le _ _).trans ?_
      rw [hWW]
      have h1 := nwH Z
      have h2 : ‖val (g • X)‖ ≤ 1 / 64 := by rw [ngX]; exact hX.le
      have h3 : 0 ≤ |W Z - W X| * ‖val (H b)‖ := by positivity
      have h4 : 0 ≤ |t| * (g * ‖val Y‖) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 h4, mul_le_mul_of_nonneg_right h2 h3]
    simp only [slope, vsub_eq_sub, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, smul_eq_mul,
      abs_mul, abs_inv, zero_smul, add_zero]
    rw [← hZ]
    have := mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 ht0'.le)
    have ht' := ht0'.ne'
    calc g * (|t|⁻¹ * ‖F t - F 0‖) = |t|⁻¹ * (g * ‖F t - F 0‖) := by ring
      _ ≤ _ := this
      _ = _ := by field_simp)
  have hfin : g * ‖val (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y - Y)‖ ≤
      g * ((4 + 11 / 2 * Λ) * ‖val (H b)‖ / ϑ * ‖val Y‖) := by
    refine key.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hWb Y) (by positivity : 0 ≤ 5 * ‖val (H b)‖)
    have h2 : 256 * ‖val (H b)‖ * (g * ‖val Y‖) ≤ 4 / ϑ * (‖val (H b)‖ * (g * ‖val Y‖)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [le_div_iff₀ hϑ]
      linarith
    calc _ ≤ 4 / ϑ * (‖val (H b)‖ * (g * ‖val Y‖)) +
          5 * ‖val (H b)‖ * (11 / 10 * Λ * g * ‖val Y‖ / ϑ) := add_le_add h2 h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfin hg

/-- **A map of `𝔤` near the identity** has a positive determinant, and the logarithm of its
determinant is small: if `‖D Y - Y‖ ≤ ε ‖Y‖` with `0 ≤ ε < 1` (operator norms of the matrices),
then `det D > 0` and `|log |det D|| ≤ dim 𝔤 · ε/(1 - ε)`. -/
theorem LieSpace.det_pos_and_abs_log_abs_det_le (D : LieSpace hG →L[ℝ] LieSpace hG) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < 1) (hD : ∀ Y, ‖val (D Y - Y)‖ ≤ ε * ‖val Y‖) :
    0 < D.det ∧ |Real.log (|D.det|)| ≤ Module.finrank ℝ (LieSpace hG) * (ε / (1 - ε)) := by
  set E : LieSpace hG →ₗ[ℝ] LieSpace hG := (D : LieSpace hG →ₗ[ℝ] LieSpace hG) - 1
  have hDE : (D : LieSpace hG →ₗ[ℝ] LieSpace hG) = 1 + E := by simp [E]
  have hE : ∀ Y, ‖val (E Y)‖ ≤ ε * ‖val Y‖ := fun Y ↦ by simpa [E] using hD Y
  have hpos : 0 < LinearMap.det (1 + E) := by
    simpa using LinearMap.det_one_sub_pos_of_norm_comp_le (-E) val val_injective hε
      fun Y ↦ by simpa using hE Y
  refine ⟨by rw [ContinuousLinearMap.det, hDE]; exact hpos, ?_⟩
  rw [ContinuousLinearMap.det, hDE]
  exact LinearMap.abs_log_abs_det_one_add_le_of_norm_comp_le E val_injective hε₀ hε hE

/-- **The Jacobians of the bonds and the bound `eq:change-jacobian`** (Core, `lem:change-terms`(i),
at a boundary field with values in `𝔤`): there are absolute constants `K` and `C` such that, for
`g > 0`, `0 < ϑ ≤ 1/64`, `g ‖X‖ < 1/64` and `K ‖H(b)‖ ≤ ϑ` if `b ∈ 𝖲`, the Jacobian of `ψ_b` at
`X` is positive and `|𝗃_b(X, H(b))| ≤ C dim 𝔤 ‖H(b)‖/ϑ`.

From the derivative bound `exists_norm_val_fderiv_boundaryBondMap_sub_le` with `K = 2C₀ + 1` and
`C = 2C₀`: `‖Dψ_b - 1‖ ≤ e ≤ 1/2` and `|log |det(1 + E)|| ≤ dim 𝔤 · e/(1 - e) ≤ 2 dim 𝔤 · e`
(`LieSpace.det_pos_and_abs_log_abs_det_le`); off `𝖲`, `ψ_b` is the identity. -/
theorem exists_pos_det_fderiv_boundaryBondMap_and_abs_boundaryJacobianTerm_le :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u}
      {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} {X : LieSpace hG},
      0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → (b ∈ Sb → K * ‖val (H b)‖ ≤ ϑ) → g * ‖val X‖ < 1 / 64 →
      0 < (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X).det ∧
        |boundaryJacobianTerm g ϑ Sb Tb H b X| ≤
          C * Module.finrank ℝ (LieSpace hG) * ‖val (H b)‖ / ϑ := by
  obtain ⟨C₀, hC₀, hD⟩ := exists_norm_val_fderiv_boundaryBondMap_sub_le.{u}
  refine ⟨2 * C₀ + 1, 2 * C₀, by positivity, by positivity, ?_⟩
  intro N G hG β g ϑ Sb Tb H b X hg hϑ hϑ' hH hX
  by_cases hb : b ∈ Sb
  · have hK := hH hb
    have hH0 := norm_nonneg (val (H b))
    have hHϑ : ‖val (H b)‖ ≤ ϑ := by nlinarith
    set ε := C₀ * ‖val (H b)‖ / ϑ with hε
    have hε₀ : 0 ≤ ε := by positivity
    have hε₁ : ε ≤ 1 / 2 := by
      rw [hε, div_le_iff₀ hϑ]
      nlinarith
    obtain ⟨hpos, hlog⟩ := LieSpace.det_pos_and_abs_log_abs_det_le _ hε₀ (by linarith)
      (hD hg hϑ hϑ' hb hHϑ hX)
    refine ⟨hpos, hlog.trans ?_⟩
    have h2 : ε / (1 - ε) ≤ 2 * ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc (Module.finrank ℝ (LieSpace hG) : ℝ) * (ε / (1 - ε))
        ≤ Module.finrank ℝ (LieSpace hG) * (2 * ε) := by gcongr
      _ = 2 * C₀ * Module.finrank ℝ (LieSpace hG) * ‖val (H b)‖ / ϑ := by
        rw [hε]
        ring
  · rw [boundaryJacobianTerm_of_notMem hb, det_fderiv_boundaryBondMap_of_notMem hb, abs_zero]
    exact ⟨one_pos, by positivity⟩

/-! ### The Jacobian of `Ψ_{n+1}`: `lem:change-terms`(i) -/


variable [Fintype β] {A : β → LieSpace hG}

/-- **`|det DΨ_{n+1}(A')| = exp Σ_b 𝗃_b(A'(b))`** (Core, `lem:change-terms`(i)), wherever the maps
`ψ_b` of the bonds have invertible derivatives: `Ψ_{n+1}` is the product of the maps `ψ_b`
(`det_fderiv_piMap`). -/
theorem abs_det_fderiv_boundaryChange_eq_exp_sum
    (h : ∀ b, (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).det ≠ 0) :
    |(fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det| =
      Real.exp (∑ b, boundaryJacobianTerm g ϑ Sb Tb H b (A b)) :=
  abs_det_fderiv_piMap_eq_exp_sum_log _ A h

/-- **`det DΨ_{n+1}(A') = exp Σ_b 𝗃_b(A'(b))`** (Core, `lem:change-terms`(i)), wherever the
Jacobians of the maps `ψ_b` are positive, as they are under the hypotheses of the lemma
(`exists_pos_det_fderiv_boundaryBondMap_and_abs_boundaryJacobianTerm_le`). -/
theorem det_fderiv_boundaryChange_eq_exp_sum
    (h : ∀ b, 0 < (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).det) :
    (fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det =
      Real.exp (∑ b, boundaryJacobianTerm g ϑ Sb Tb H b (A b)) :=
  det_fderiv_piMap_eq_exp_sum_log _ A h

/-! ### The identity: `lem:change-terms`(iii) -/

variable {κ : Type*} [Fintype κ]

/-- **`eq:change-terms`** (Core, `lem:change-terms`(iii), for every family `𝔨` of real quadratic
forms on the parts of a partition `c` of the bonds and every real form `S`): with
`σ = Ψ_{n+1}(A')` and wherever the maps `ψ_b` have invertible derivatives,
`e^{-½S(σ)} |det DΨ_{n+1}(A')| = Π_𝒳 e^{-½𝔨_𝒳(A'_𝒳)} · exp(𝔕(σ) + 𝔚(A', σ) + Σ_b 𝗃_b(A'(b)))`.

The Core states it for its forms `𝔨_𝒳` (`def:component-weight`, not yet formalised) and the form
`S` of the outer field, under the hypotheses of `lem:component-weight`(iv), which give the
invertibility through (i); `exists_exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq` is this
form. -/
theorem exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq (c : β → κ)
    (S : QuadraticForm ℝ (β → LieSpace hG)) (𝔨 : ∀ X, QuadraticForm ℝ (c ⁻¹' {X} → LieSpace hG))
    (h : ∀ b, (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).det ≠ 0) :
    Real.exp (-2⁻¹ * S (boundaryChange g ϑ Sb Tb H A)) *
        |(fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det| =
      (∏ X, Real.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A))) *
        Real.exp (weightRemainder c S 𝔨 (boundaryChange g ϑ Sb Tb H A) +
          weightChange c 𝔨 A (boundaryChange g ϑ Sb Tb H A) +
          ∑ b, boundaryJacobianTerm g ϑ Sb Tb H b (A b)) := by
  rw [abs_det_fderiv_boundaryChange_eq_exp_sum h, exp_neg_half_mul_mul_exp_eq_prod_mul_exp c S 𝔨]

/-- **`eq:change-terms` under the smallness of the boundary field** (Core,
`lem:change-terms`(iii), for every family `𝔨` of real quadratic forms on the parts of a partition
of the bonds and every real form `S`): there is an absolute constant `K` such that, for `g > 0`,
`0 < ϑ ≤ 1/64`, `K ‖H(b)‖ ≤ ϑ` at the bonds of `𝖲` and `g ‖A'(b)‖ < 1/64` at every bond, the
identity
`exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq` holds, and the Jacobian is positive. -/
theorem exists_exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} [Fintype β]
      {κ : Type v} [Fintype κ] {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG}
      {A : β → LieSpace hG} (c : β → κ) (S : QuadraticForm ℝ (β → LieSpace hG))
      (𝔨 : ∀ X, QuadraticForm ℝ (c ⁻¹' {X} → LieSpace hG)),
      0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → (∀ b ∈ Sb, K * ‖val (H b)‖ ≤ ϑ) →
      (∀ b, g * ‖val (A b)‖ < 1 / 64) →
      0 < (fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det ∧
        Real.exp (-2⁻¹ * S (boundaryChange g ϑ Sb Tb H A)) *
            |(fderiv ℝ (boundaryChange g ϑ Sb Tb H) A).det| =
          (∏ X, Real.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A))) *
            Real.exp (weightRemainder c S 𝔨 (boundaryChange g ϑ Sb Tb H A) +
              weightChange c 𝔨 A (boundaryChange g ϑ Sb Tb H A) +
              ∑ b, boundaryJacobianTerm g ϑ Sb Tb H b (A b)) := by
  obtain ⟨K, C, hK, -, hj⟩ :=
    exists_pos_det_fderiv_boundaryBondMap_and_abs_boundaryJacobianTerm_le.{u}
  refine ⟨K, hK, ?_⟩
  intro N G hG β _ κ _ g ϑ Sb Tb H A c S 𝔨 hg hϑ hϑ' hH hA
  have hpos : ∀ b, 0 < (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).det := fun b ↦
    (hj hg hϑ hϑ' (hH b) (hA b)).1
  refine ⟨?_, exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq c S 𝔨 fun b ↦ (hpos b).ne'⟩
  rw [det_fderiv_boundaryChange_eq_exp_sum hpos]
  exact Real.exp_pos _

end WilsonLoop

end CoreLean
