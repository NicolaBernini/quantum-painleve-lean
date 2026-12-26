module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum

/-!
# Quantum Painlevé I: noncommutative Hamiltonian identities

The coefficient field is central in the associative algebra. Time is an
algebra element, central but not a constant of the derivation.
-/
@[expose] public section

namespace QuantumPainleve

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

def comm (x y : A) : A := x * y - y * x
def anti (x y : A) : A := x * y + y * x
def Central (x : A) : Prop := ∀ y : A, x * y = y * x

-- Normalize scalar coefficients, preserving the order of every noncommutative word.
macro "qpoly" : tactic =>
  `(tactic| (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_assoc, mul_one, one_mul,
    zero_mul, mul_zero, neg_mul, mul_neg, smul_neg, zero_smul, smul_zero,
    one_smul, pow_succ, pow_zero] <;> module))

@[simp] theorem comm_self (x : A) : comm x x = 0 := by simp [comm]
@[simp] theorem comm_one_left (x : A) : comm 1 x = 0 := by simp [comm]
@[simp] theorem comm_one_right (x : A) : comm x 1 = 0 := by simp [comm]

theorem comm_swap (x y : A) : comm x y = -comm y x := by
  unfold comm
  noncomm_ring

theorem comm_central (x y : A) (hx : Central x) : comm x y = 0 := by
  simp [comm, hx y]

theorem comm_central_right (x y : A) (hy : Central y) : comm x y = 0 := by
  simp [comm, hy x]

theorem comm_sub_left (x y z : A) :
    comm (x-y) z = comm x z - comm y z := by
  unfold comm
  noncomm_ring

theorem comm_add_left (x y z : A) :
    comm (x+y) z = comm x z + comm y z := by
  unfold comm
  noncomm_ring

theorem comm_add_right (x y z : A) :
    comm x (y+z) = comm x y + comm x z := by
  unfold comm
  noncomm_ring

theorem comm_neg_left (x y : A) : comm (-x) y = -comm x y := by
  unfold comm
  noncomm_ring

theorem comm_neg_right (x y : A) : comm x (-y) = -comm x y := by
  unfold comm
  noncomm_ring

theorem comm_mul_left (x y z : A) :
    comm (x*y) z = x*comm y z + comm x z*y := by
  unfold comm
  noncomm_ring

theorem comm_mul_right (x y z : A) :
    comm x (y*z) = comm x y*z + y*comm x z := by
  unfold comm
  noncomm_ring

omit [CharZero K] in
theorem comm_smul_left (r : K) (x y : A) :
    comm (r • x) y = r • comm x y := by
  unfold comm
  qpoly

omit [CharZero K] in
theorem comm_smul_right (r : K) (x y : A) :
    comm x (r • y) = r • comm x y := by
  unfold comm
  qpoly

omit [CharZero K] in
theorem cancel_scalar {r : K} (hr : r ≠ 0) {x y : A} (h : r • x = r • y) :
    x = y := by
  have hh := congrArg (fun z : A => r⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using hh

-- A linear total derivation on a not-necessarily-commutative algebra.
def Leibniz (D : A →ₗ[K] A) : Prop :=
  ∀ x y, D (x*y) = D x*y+x*D y

omit [CharZero K] in
theorem derivative_comm (D : A →ₗ[K] A) (hD : Leibniz D) (x y : A) :
    D (comm x y) = comm (D x) y + comm x (D y) := by
  unfold Leibniz at hD
  simp only [comm, map_sub, hD]
  noncomm_ring

def hamiltonian (q p t : A) : A :=
  (1/2 : K) • (p*p) - (2 : K) • (q*q*q) - t*q

-- (1.1), (1.2) => the two Hamiltonian commutators.
theorem hamiltonian_comm_q (q p t : A) (ε : K)
    (ht : Central t) (hcan : comm p q = ε • (1 : A)) :
    comm (hamiltonian (K := K) q p t) q = ε • p := by
  simp only [hamiltonian, comm_sub_left, comm_smul_left, comm_mul_left,
    comm_self, hcan, comm_central t q ht]
  qpoly

omit [CharZero K] in
theorem hamiltonian_comm_p (q p t : A) (ε : K)
    (ht : Central t) (hcan : comm p q = ε • (1 : A)) :
    comm (hamiltonian (K := K) q p t) p = ε • ((6 : K) • (q*q) + t) := by
  have hqp : comm q p = -(ε • (1 : A)) := by rw [comm_swap q p, hcan]
  simp only [hamiltonian, comm_sub_left, comm_smul_left, comm_mul_left,
    comm_self, hqp, comm_central t p ht]
  qpoly

/-- Cleared Heisenberg equations on the two generators (1.7).
The nonzero ε assumption permits cancellation, not a division in A. -/
theorem hamilton_equations (D : A →ₗ[K] A) (q p t : A) (ε κ : K)
    (he : ε ≠ 0) (ht : Central t) (hcan : comm p q = ε • (1 : A))
    (hq : ε • (κ • D q) = comm (hamiltonian (K := K) q p t) q)
    (hp : ε • (κ • D p) = comm (hamiltonian (K := K) q p t) p) :
    κ • D q = p ∧ κ • D p = (6 : K) • (q*q) + t := by
  constructor
  · apply cancel_scalar he
    rw [hq, hamiltonian_comm_q q p t ε ht hcan]
  · apply cancel_scalar he
    rw [hp, hamiltonian_comm_p q p t ε ht hcan]

omit [CharZero K] in
/-- First derivative of H via (1.7) applied to H itself, whose explicit partial
time derivative is -q; the self-commutator vanishes. The subsequent derivatives
follow from linearity and Hamilton's equations. The first step here uses the
Heisenberg equation evaluated on H, not a derivation of the separate
chain-rule hypothesis; `hamiltonian_chain_rule_canonical` below proves the
first derivative independently from the generator equations and Leibniz. -/
theorem hamiltonian_derivatives (D : A →ₗ[K] A) (H q p t : A) (ε κ : K)
    (hk : κ ≠ 0)
    (hH : κ • D H = κ • (-q) + ε⁻¹ • comm H H)
    (hq : κ • D q = p) (hp : κ • D p = (6 : K) • (q*q) + t) :
    D H = -q ∧ κ • D (D H) = -p ∧
      κ^2 • D (D (D H)) = -((6 : K) • (q*q) + t) := by
  have ha : D H = -q := by
    apply cancel_scalar hk
    simpa using hH
  have hb : κ • D (D H) = -p := by
    rw [ha, map_neg, smul_neg, hq]
  have hc : κ • D (D (D H)) = -D p := by
    simpa only [map_smul, map_neg] using congrArg (fun x : A => D x) hb
  refine ⟨ha, hb, ?_⟩
  calc
    κ^2 • D (D (D H)) = κ • (κ • D (D (D H))) := by rw [smul_smul, pow_two]
    _ = -((6 : K) • (q*q) + t) := by rw [hc, smul_neg, hp]

def energy (H a b t : A) (κ : K) : A :=
  (κ^2 / 2) • (b*b) + (2 : K) • (a*a*a) + t*a - H

def precursor (a c t : A) (κ : K) : A :=
  κ^2 • c + (6 : K) • (a*a) + t

/-- (1.11) expressed as vanishing residual. -/
theorem energy_from_generators (H q p a b t : A) (κ : K)
    (hH : H = hamiltonian (K := K) q p t)
    (ha : a = -q) (hb : κ • b = -p) : energy H a b t κ = 0 := by
  have hp : p = -(κ • b) := by rw [hb, neg_neg]
  rw [hH, ha, hp]
  unfold energy hamiltonian
  qpoly

omit [CharZero K] in
/-- (1.12) from (1.10). -/
theorem precursor_from_generators (q a c t : A) (κ : K)
    (ha : a = -q) (hc : κ^2 • c = -((6 : K) • (q*q) + t)) :
    precursor a c t κ = 0 := by
  rw [precursor, ha, hc]
  qpoly

/-- (1.20), (1.24) from the Hamiltonian form plus (1.23). -/
theorem reconstruct_commutators (H a b t : A) (ε κ : K)
    (ht : Central t)
    (hH : H = hamiltonian (K := K) (-a) (-(κ • b)) t)
    (hcan : κ • comm b a = ε • (1 : A)) :
    comm H a = (ε*κ) • b ∧ κ • comm H b = -ε • ((6 : K) • (a*a) + t) := by
  have hcan' : comm (-(κ • b)) (-a) = ε • (1 : A) := by
    rw [comm_neg_left, comm_neg_right, neg_neg, comm_smul_left, hcan]
  have hq := hamiltonian_comm_q (-a) (-(κ • b)) t ε ht hcan'
  have hp := hamiltonian_comm_p (-a) (-(κ • b)) t ε ht hcan'
  rw [← hH, comm_neg_right, smul_neg] at hq
  rw [← hH, comm_neg_right, comm_smul_right] at hp
  constructor
  · have hh := congrArg (fun x : A => -x) hq
    simpa only [neg_neg, smul_smul] using hh
  · calc
      κ • comm H b = -(ε • ((6 : K) • ((-a)*(-a)) + t)) := by
        rw [← hp, neg_neg]
      _ = -ε • ((6 : K) • (a*a) + t) := by qpoly

omit [CharZero K] in
/-- Recover (1.23) from (1.20), (1.12), using their differentiated
identities. No division by ε is needed. -/
theorem recover_canonical (D : A →ₗ[K] A) (hD : Leibniz D)
    (H t : A) (ε κ : K) (hk : κ ≠ 0) (ht : Central t) (hDt : D t = 1)
    (h20 : comm H (D H) = (ε*κ) • D (D H))
    (h12 : κ^2 • D (D (D H)) = -((6 : K) • (D H*D H) + t)) :
    κ • comm (D (D H)) (D H) = ε • (1 : A) := by
  let a := D H
  let b := D a
  let c := D b
  change comm H a = (ε*κ) • b at h20
  change κ^2 • c = -((6 : K) • (a*a) + t) at h12
  change κ • comm b a = ε • (1 : A)
  have hHb : comm H b = (ε*κ) • c := by
    have hh := congrArg (fun x : A => D x) h20
    change D (comm H a) = D ((ε*κ) • b) at hh
    rw [derivative_comm D hD, map_smul] at hh
    change comm a a + comm H b = (ε*κ) • c at hh
    simpa only [comm_self, zero_add] using hh
  have h24 : κ • comm H b = -ε • ((6 : K) • (a*a) + t) := by
    calc
      κ • comm H b = ε • (κ^2 • c) := by rw [hHb]; qpoly
      _ = -ε • ((6 : K) • (a*a) + t) := by rw [h12]; qpoly
  have h25 : κ • (comm a b + comm H c) =
      -ε • ((6 : K) • (b*a+a*b) + 1) := by
    have hh := congrArg (fun x : A => D x) h24
    rw [map_smul, derivative_comm D hD, map_smul, map_add, map_smul, hD, hDt] at hh
    exact hh
  have hHc : κ • comm H c = -(6*ε : K) • (b*a+a*b) := by
    apply cancel_scalar hk
    calc
      κ • (κ • comm H c) = comm H (κ^2 • c) := by
        rw [comm_smul_right]; qpoly
      _ = -(6*(ε*κ) : K) • (b*a+a*b) := by
        rw [h12, comm_neg_right, comm_add_right, comm_smul_right, comm_mul_right,
          h20, comm_central_right H t ht]
        qpoly
      _ = κ • (-(6*ε : K) • (b*a+a*b)) := by qpoly
  calc
    κ • comm b a = -(κ • (comm a b + comm H c)) + κ • comm H c := by
      rw [comm_swap b a]; qpoly
    _ = ε • (1 : A) := by rw [h25, hHc]; qpoly

/-- Universal obstruction to the total derivative in (1.26), before imposing
the precursor or the canonical commutator. -/
theorem residual_identity (D : A →ₗ[K] A) (hD : Leibniz D)
    (H t : A) (κ : K) (ht : Central t) (hDt : D t = 1) :
    (2 : K) • D (energy H (D H) (D (D H)) t κ) =
      anti (precursor (D H) (D (D (D H))) t κ) (D (D H)) +
        (2 : K) • comm (D H) (comm (D (D H)) (D H)) := by
  unfold Leibniz at hD
  simp only [energy, precursor, anti, comm, map_sub, map_add, map_smul,
    hD, hDt, one_mul]
  simp only [add_mul, mul_add, ← ht (D (D H))]
  qpoly

/-- (1.26): the residual is a constant of the total derivation. -/
theorem conserved_energy (D : A →ₗ[K] A) (hD : Leibniz D)
    (H t : A) (ε κ : K) (hk : κ ≠ 0) (ht : Central t) (hDt : D t = 1)
    (h12 : precursor (D H) (D (D (D H))) t κ = 0)
    (h23 : κ • comm (D (D H)) (D H) = ε • (1 : A)) :
    D (energy H (D H) (D (D H)) t κ) = 0 := by
  have hdouble : comm (D H) (comm (D (D H)) (D H)) = 0 := by
    apply cancel_scalar hk
    rw [← comm_smul_right, h23, comm_smul_right, comm_one_right, smul_zero]; simp
  apply cancel_scalar (show (2 : K) ≠ 0 by norm_num)
  rw [residual_identity D hD H t κ ht hDt, h12, hdouble]
  simp [anti]

/-- If C is the residual F-H and D C=0, H+C restores the Hamiltonian form. -/
theorem normalize_plus (D : A →ₗ[K] A) (H t : A) (κ : K)
    (hC : D (energy H (D H) (D (D H)) t κ) = 0) :
    let C := energy H (D H) (D (D H)) t κ
    energy (H+C) (D (H+C)) (D (D (H+C))) t κ = 0 := by
  dsimp only
  simp only [map_add, hC, add_zero]
  unfold energy
  qpoly

/-- Subtracting the residual instead doubles it. -/
theorem normalize_minus (D : A →ₗ[K] A) (H t : A) (κ : K)
    (hC : D (energy H (D H) (D (D H)) t κ) = 0) :
    let C := energy H (D H) (D (D H)) t κ
    energy (H-C) (D (H-C)) (D (D (H-C))) t κ = (2 : K) • C := by
  dsimp only
  simp only [map_sub, hC, sub_zero]
  unfold energy
  qpoly


/-- C commutes with H' (and hence with all its derivatives that are obtained
by repeated differentiation), under (1.20) and (1.23). -/
theorem residual_comm_a (H a b t : A) (ε κ : K) (hk : κ ≠ 0)
    (ht : Central t) (h20 : comm H a = (ε*κ) • b)
    (h23 : κ • comm b a = ε • (1 : A)) :
    comm (energy H a b t κ) a = 0 := by
  apply cancel_scalar hk
  calc
    κ • comm (energy H a b t κ) a =
        (κ^2/2) • (b*(κ • comm b a) + (κ • comm b a)*b) -
          κ • comm H a := by
      simp only [energy, comm_sub_left, comm_add_left, comm_smul_left,
        comm_mul_left, comm_self, comm_central t a ht]
      qpoly
    _ = κ • (0 : A) := by rw [h23, h20]; qpoly

omit [CharZero K] in
/-- The printed intermediate expression differs by this nonzero-in-general
polynomial. This is separate from the valid final conservation identity. -/
theorem printed_cubic_difference (a b : A) :
    (4 : K) • (b*a*a + (4 : K) • (a*b*a) + (4 : K) • (a*a*b)) -
      (4 : K) • (b*a*a + a*b*a + a*a*b) =
        (12 : K) • (a*b*a + a*a*b) := by qpoly


/-- The derivative of the Hamiltonian also follows by the noncommutative
Leibniz rule on the generators, rather than assuming the Heisenberg
equation separately for H. S represents κ D. -/
theorem hamiltonian_chain_rule (S : A →ₗ[K] A) (hS : Leibniz S)
    (q p t : A) (κ : K) (ht : Central t)
    (hq : S q = p) (hp : S p = (6 : K) • (q*q) + t)
    (hSt : S t = κ • (1 : A)) :
    S (hamiltonian (K := K) q p t) =
      κ • (-q) + comm q (comm q p) := by
  unfold Leibniz at hS
  simp only [hamiltonian, map_sub, map_smul, hS, hq, hp, hSt, comm]
  simp only [add_mul, mul_add, ht p]
  qpoly

theorem hamiltonian_chain_rule_canonical (S : A →ₗ[K] A) (hS : Leibniz S)
    (q p t : A) (ε κ : K) (ht : Central t)
    (hq : S q = p) (hp : S p = (6 : K) • (q*q) + t)
    (hSt : S t = κ • (1 : A)) (hcan : comm p q = ε • (1 : A)) :
    S (hamiltonian (K := K) q p t) = κ • (-q) := by
  rw [hamiltonian_chain_rule S hS q p t κ ht hq hp hSt, comm_swap q p, hcan,
    comm_neg_right, comm_smul_right, comm_one_right]
  simp

/-- Conversion of the zero residual back to the defining Hamiltonian. -/
theorem energy_zero_to_hamiltonian (H a b t : A) (κ : K)
    (h : energy H a b t κ = 0) :
    H = hamiltonian (K := K) (-a) (-(κ • b)) t := by
  have hh := sub_eq_zero.mp h
  calc
    H = (κ^2/2) • (b*b) + (2 : K) • (a*a*a) + t*a := hh.symm
    _ = hamiltonian (K := K) (-a) (-(κ • b)) t := by
      unfold hamiltonian
      qpoly

omit [CharZero K] in
/-- Conservation plus a vanishing commutator propagates to the next derivative. -/
theorem constant_comm_derivative (D : A →ₗ[K] A) (hD : Leibniz D)
    (C x : A) (hC : D C = 0) (hCx : comm C x = 0) :
    comm C (D x) = 0 := by
  have hh := congrArg (fun y : A => D y) hCx
  rw [derivative_comm D hD, hC, map_zero] at hh
  simpa [comm] using hh

end QuantumPainleve
