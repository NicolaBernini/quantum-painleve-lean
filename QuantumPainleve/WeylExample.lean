module

public import QuantumPainleve.Hamiltonian
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Field.Rat

@[expose] public section

/-!
A concrete canonical (Weyl) representation on rational polynomials.
This checks nonzero canonical commutation in an infinite-dimensional
algebra and the algebraic discrepancy in (1.26) at a local jet.
It does not construct a global time-dependent Painlevé trajectory.
-/
namespace QuantumPainleve.WeylExample

open Polynomial

abbrev Operator := Module.End ℚ (Polynomial ℚ)

noncomputable def position : Operator where
  toFun f := X * f
  map_add' f g := by rw [mul_add]
  map_smul' r f := by rw [mul_smul_comm, RingHom.id_apply]

noncomputable def momentum : Operator := Polynomial.derivative

theorem canonical : comm momentum position = (1 : Operator) := by
  apply LinearMap.ext
  intro f
  change Polynomial.derivative (X*f) - X * Polynomial.derivative f = f
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_sub_cancel_right]

/-- At κ=ε=1 and t=0, take a=X, b=d/dX, c=-6X². The canonical
commutator and the precursor both hold as identities of operators. -/
theorem local_precursor :
    precursor position (-((6 : ℚ) • (position*position))) (0 : Operator) (1 : ℚ) = 0 := by
  unfold precursor
  qpoly

/-- Applying the discrepancy between the printed and corrected cubic
expressions to the constant polynomial 1 gives 12X, not zero. -/
theorem printed_difference_on_one :
    (((4 : ℚ) • (momentum*position*position + (4 : ℚ) • (position*momentum*position) +
        (4 : ℚ) • (position*position*momentum)) -
      (4 : ℚ) • (momentum*position*position + position*momentum*position +
        position*position*momentum)) : Operator) (1 : Polynomial ℚ) =
      (12 : ℚ) • (X : Polynomial ℚ) := by
  rw [printed_cubic_difference (K := ℚ) position momentum]
  change (12 : ℚ) • (X * Polynomial.derivative (X*1) +
    X * (X * Polynomial.derivative 1)) = (12 : ℚ) • (X : Polynomial ℚ)
  simp [Polynomial.derivative_X]

theorem printed_difference_nonzero :
    (12 : ℚ) • (X : Polynomial ℚ) ≠ 0 :=
  smul_ne_zero (by norm_num) X_ne_zero

end QuantumPainleve.WeylExample
