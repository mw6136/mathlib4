/-
Copyright (c) 2026 Michael D. Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael D. Walker
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Trace

/-!
# The divergence of a vector field

We define the divergence of a vector field `f : E → E` as the trace of its derivative,
`divergence 𝕜 f x = LinearMap.trace 𝕜 E (fderiv 𝕜 f x)`, where `E` is a topological vector space
over a nontrivially normed field `𝕜`, as for `fderiv`.
The definition uses neither a basis nor an inner product; coordinate formulas are theorems.

## Main definitions

* `divergence 𝕜 f x`: the divergence of the vector field `f : E → E` at `x`.

## Main results

* `divergence_eq_sum_fderiv`: in a finite basis `b` of `E`,
  `divergence 𝕜 f x = ∑ i, b.repr (fderiv 𝕜 f x (b i)) i`.
* `divergence_pi`: on `ι → 𝕜`, the divergence is the sum of the diagonal partial derivatives,
  `divergence 𝕜 f x = ∑ i, fderiv 𝕜 f x (Pi.single i 1) i`.
* `divergence_add`, `divergence_sub`, `divergence_neg`, `divergence_const_smul`, `divergence_sum`:
  the divergence is linear.
* `divergence_smul`: the product rule
  `divergence 𝕜 (c • f) x = c x * divergence 𝕜 f x + fderiv 𝕜 c x (f x)`,
  on a finite-dimensional normed space.

## TODO

* Define the divergence within a set, `divergenceWithin`.
* Show that the Laplacian is the divergence of the gradient.

## Tags

divergence, vector field, trace
-/

@[expose] public noncomputable section

open Module
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section TVS

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {f g : E → E} {x : E}

variable (𝕜) in
/-- The divergence of a vector field `f : E → E` at `x`, defined as the trace of the derivative
`fderiv 𝕜 f x : E →L[𝕜] E`. In a finite basis, it is the sum of the diagonal entries of the
Jacobian matrix, see `divergence_eq_sum_fderiv`.

It is zero if `f` is not differentiable at `x`, or if `E` is infinite-dimensional (then
`LinearMap.trace` is zero by definition). -/
def divergence (f : E → E) (x : E) : 𝕜 :=
  LinearMap.trace 𝕜 E (fderiv 𝕜 f x)

theorem divergence_eq_zero_of_not_differentiableAt (h : ¬DifferentiableAt 𝕜 f x) :
    divergence 𝕜 f x = 0 := by
  simp [divergence, fderiv_zero_of_not_differentiableAt h]

theorem Filter.EventuallyEq.divergence_eq (h : f =ᶠ[𝓝 x] g) :
    divergence 𝕜 f x = divergence 𝕜 g x := by
  rw [divergence, divergence, h.fderiv_eq]

/-! ### Coordinate formulas -/

/-- The divergence in a finite basis `b`: the trace of the matrix of `fderiv 𝕜 f x` in `b`. -/
theorem divergence_eq_sum_fderiv {ι : Type*} [Fintype ι] (b : Basis ι 𝕜 E) (f : E → E) (x : E) :
    divergence 𝕜 f x = ∑ i, b.repr (fderiv 𝕜 f x (b i)) i := by
  classical
  simp [divergence, LinearMap.trace_eq_matrix_trace 𝕜 b, Matrix.trace, LinearMap.toMatrix_apply]

/-- On `ι → 𝕜`, the divergence is the sum of the diagonal partial derivatives. For `𝕜 = ℝ` and
`ι = Fin (n + 1)`, the right-hand side is the integrand `∑ i, f' x (Pi.single i 1) i` of the
divergence theorem on boxes, `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`,
with `f' = fderiv ℝ f`. -/
theorem divergence_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → 𝕜) → ι → 𝕜)
    (x : ι → 𝕜) : divergence 𝕜 f x = ∑ i, fderiv 𝕜 f x (Pi.single i 1) i := by
  simp [divergence_eq_sum_fderiv (Pi.basisFun 𝕜 ι)]

/-! ### Constant and identity vector fields -/

@[to_fun (attr := simp) divergence_fun_const]
theorem divergence_const (c : E) : divergence 𝕜 (Function.const E c) = 0 := by
  ext
  simp [divergence]

@[simp]
theorem divergence_zero : divergence 𝕜 (0 : E → E) = 0 :=
  divergence_const 0

section

variable [ContinuousAdd E] [ContinuousSMul 𝕜 E] [T2Space E]

/-- The divergence of the identity vector field is the dimension of the space. -/
@[to_fun (attr := simp) divergence_fun_id]
theorem divergence_id [FiniteDimensional 𝕜 E] : divergence 𝕜 id x = finrank 𝕜 E := by
  simp [divergence]

/-! ### Algebraic operations -/

@[to_fun divergence_fun_add]
theorem divergence_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    divergence 𝕜 (f + g) x = divergence 𝕜 f x + divergence 𝕜 g x := by
  simp [divergence, fderiv_add hf hg]

@[to_fun divergence_fun_const_smul]
theorem divergence_const_smul (c : 𝕜) : divergence 𝕜 (c • f) x = c * divergence 𝕜 f x := by
  simp [divergence, fderiv_const_smul_field]

@[to_fun divergence_fun_sum]
theorem divergence_sum {ι : Type*} {u : Finset ι} {f : ι → E → E}
    (h : ∀ i ∈ u, DifferentiableAt 𝕜 (f i) x) :
    divergence 𝕜 (∑ i ∈ u, f i) x = ∑ i ∈ u, divergence 𝕜 (f i) x := by
  simp [divergence, fderiv_sum h]

end

variable [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]

@[to_fun (attr := simp) divergence_fun_neg]
theorem divergence_neg : divergence 𝕜 (-f) x = -divergence 𝕜 f x := by
  simp [divergence]

@[to_fun divergence_fun_sub]
theorem divergence_sub (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    divergence 𝕜 (f - g) x = divergence 𝕜 f x - divergence 𝕜 g x := by
  simp [divergence, fderiv_sub hf hg]

end TVS

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → E} {x : E}

/-- The product rule for the divergence of a vector field multiplied by a scalar function. -/
@[to_fun divergence_fun_smul]
theorem divergence_smul [FiniteDimensional 𝕜 E] {c : E → 𝕜} (hc : DifferentiableAt 𝕜 c x)
    (hf : DifferentiableAt 𝕜 f x) :
    divergence 𝕜 (c • f) x = c x * divergence 𝕜 f x + fderiv 𝕜 c x (f x) := by
  simp [divergence, fderiv_smul hc hf]

end Normed
