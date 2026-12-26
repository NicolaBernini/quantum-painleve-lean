module

public import QuantumPainleve.Hamiltonian
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace QuantumPainleve

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- Iterated weighted total derivative. For S = α • D, jet S x n = αⁿ Dⁿx. -/
def jet (S : A →ₗ[K] A) (x : A) : Nat → A
  | 0 => x
  | n+1 => S (jet S x n)

omit [CharZero K] in
theorem scaled_leibniz (D : A →ₗ[K] A) (hD : Leibniz D) (s : K) :
    Leibniz (s • D) := by
  intro x y
  change s • D (x*y) = (s • D x)*y+x*(s • D y)
  rw [hD]
  qpoly

section Jets

variable (S : A →ₗ[K] A) (hS : Leibniz S) (L R H : A) (u : K)

omit [CharZero K] in
theorem left_jet1 (hL : S L = -u • (L*H)) :
    jet S L 1 = -u • (L*H) := hL

omit [CharZero K] in
include hS in
theorem left_jet2 (hL : S L = -u • (L*H)) :
    jet S L 2 = u^2 • (L*H*H) - u • (L*S H) := by
  unfold Leibniz at hS
  simp only [jet, hL, map_smul, hS]
  qpoly

omit [CharZero K] in
include hS in
theorem left_jet3 (hL : S L = -u • (L*H)) :
    jet S L 3 = (-u^3) • (L*H*H*H) +
      u^2 • (L*S H*H + (2 : K) • (L*H*S H)) -
      u • (L*S (S H)) := by
  change S (jet S L 2) = _
  rw [left_jet2 S hS L H u hL]
  unfold Leibniz at hS
  simp only [map_sub, map_smul, hS, hL]
  qpoly

omit [CharZero K] in
include hS in
theorem left_jet4 (hL : S L = -u • (L*H)) :
    jet S L 4 = u^4 • (L*H*H*H*H) -
      u^3 • (L*S H*H*H + (2 : K) • (L*H*S H*H) +
        (3 : K) • (L*H*H*S H)) +
      u^2 • (L*S (S H)*H + (3 : K) • (L*S H*S H) +
        (3 : K) • (L*H*S (S H))) - u • (L*S (S (S H))) := by
  change S (jet S L 3) = _
  rw [left_jet3 S hS L H u hL]
  unfold Leibniz at hS
  simp only [map_add, map_sub, map_smul, hS, hL]
  qpoly

omit [CharZero K] in
theorem right_jet1 (hR : S R = u • (H*R)) :
    jet S R 1 = u • (H*R) := hR

omit [CharZero K] in
include hS in
theorem right_jet2 (hR : S R = u • (H*R)) :
    jet S R 2 = u^2 • (H*H*R) + u • (S H*R) := by
  unfold Leibniz at hS
  simp only [jet, hR, map_smul, hS]
  qpoly

omit [CharZero K] in
include hS in
theorem right_jet3 (hR : S R = u • (H*R)) :
    jet S R 3 = u^3 • (H*H*H*R) +
      u^2 • ((2 : K) • (S H*H*R) + H*S H*R) +
      u • (S (S H)*R) := by
  change S (jet S R 2) = _
  rw [right_jet2 S hS R H u hR]
  unfold Leibniz at hS
  simp only [map_add, map_smul, hS, hR]
  qpoly

omit [CharZero K] in
include hS in
theorem right_jet4 (hR : S R = u • (H*R)) :
    jet S R 4 = u^4 • (H*H*H*H*R) +
      u^3 • ((3 : K) • (S H*H*H*R) + (2 : K) • (H*S H*H*R) +
        H*H*S H*R) +
      u^2 • ((3 : K) • (S (S H)*H*R) + (3 : K) • (S H*S H*R) +
        H*S (S H)*R) + u • (S (S (S H))*R) := by
  change S (jet S R 3) = _
  rw [right_jet3 S hS R H u hR]
  unfold Leibniz at hS
  simp only [map_add, map_smul, hS, hR]
  qpoly

end Jets

/-- Order one, three and four of the ordered binomial Hirota expansion (1.14).
The products never exchange the left and right factors. -/
def hirota1 (D : A →ₗ[K] A) (α β : K) (L R : A) : A :=
  jet (α • D) L 1 * R + L * jet (β • D) R 1

def hirota3 (D : A →ₗ[K] A) (α β : K) (L R : A) : A :=
  jet (α • D) L 3 * R +
    (3 : K) • (jet (α • D) L 2 * jet (β • D) R 1) +
    (3 : K) • (jet (α • D) L 1 * jet (β • D) R 2) +
    L * jet (β • D) R 3

def hirota4 (D : A →ₗ[K] A) (α β : K) (L R : A) : A :=
  jet (α • D) L 4 * R +
    (4 : K) • (jet (α • D) L 3 * jet (β • D) R 1) +
    (6 : K) • (jet (α • D) L 2 * jet (β • D) R 2) +
    (4 : K) • (jet (α • D) L 1 * jet (β • D) R 3) +
    L * jet (β • D) R 4

/-- The left and right equations in (1.22) after clearing denominators,
with u = 1/(2κ). -/
def TauRelation (D : A →ₗ[K] A) (α β u : K) (L R H : A) : Prop :=
  α • D L = -u • (L*H) ∧ β • D R = u • (H*R)

omit [CharZero K] in
theorem hirota_one (D : A →ₗ[K] A) (α β u : K) (L R H : A)
    (h : TauRelation D α β u L R H) : hirota1 D α β L R = 0 := by
  unfold hirota1
  rw [left_jet1 (α • D) L H u h.1, right_jet1 (β • D) R H u h.2]
  qpoly

omit [CharZero K] in
/-- The exact cubic identity without imposing any Hamiltonian dynamics. -/
theorem hirota_three (D : A →ₗ[K] A) (hD : Leibniz D)
    (α β u : K) (L R H : A) (h : TauRelation D α β u L R H) :
    hirota3 D α β L R =
      L * (((β^2-α^2)*u) • D (D H) -
        (2*(β-α)*u^2) • comm H (D H)) * R := by
  unfold hirota3
  rw [left_jet3 (α • D) (scaled_leibniz D hD α) L H u h.1,
    left_jet2 (α • D) (scaled_leibniz D hD α) L H u h.1,
    left_jet1 (α • D) L H u h.1,
    right_jet1 (β • D) R H u h.2,
    right_jet2 (β • D) (scaled_leibniz D hD β) R H u h.2,
    right_jet3 (β • D) (scaled_leibniz D hD β) R H u h.2]
  simp only [LinearMap.smul_apply, map_smul, comm]
  qpoly

omit [CharZero K] in
/-- The exact fourth order identity (the first equality of (1.21),
with the normalization made explicit). -/
theorem hirota_four (D : A →ₗ[K] A) (hD : Leibniz D)
    (α β u : K) (L R H : A) (h : TauRelation D α β u L R H) :
    hirota4 D α β L R =
      L * (((β^3-α^3)*u) • D (D (D H)) +
        (3*(β-α)*u^3) • comm H (comm H (D H)) -
        (3*(β^2-α^2)*u^2) • comm H (D (D H)) +
        (3*(β-α)^2*u^2) • (D H*D H)) * R := by
  unfold hirota4
  rw [left_jet4 (α • D) (scaled_leibniz D hD α) L H u h.1,
    left_jet3 (α • D) (scaled_leibniz D hD α) L H u h.1,
    left_jet2 (α • D) (scaled_leibniz D hD α) L H u h.1,
    left_jet1 (α • D) L H u h.1,
    right_jet1 (β • D) R H u h.2,
    right_jet2 (β • D) (scaled_leibniz D hD β) R H u h.2,
    right_jet3 (β • D) (scaled_leibniz D hD β) R H u h.2,
    right_jet4 (β • D) (scaled_leibniz D hD β) R H u h.2]
  simp only [LinearMap.smul_apply, map_smul, comm]
  qpoly

/-- Cancellation uses actual inverses, not a no-zero-divisors assumption for A. -/
theorem sandwich_zero (L R Li Ri x : A) (hLi : Li*L=1) (hRi : R*Ri=1)
    (h : L*x*R=0) : x=0 := by
  calc
    x = (Li*L)*x*(R*Ri) := by simp [hLi,hRi]
    _ = Li*(L*x*R)*Ri := by noncomm_ring
    _ = 0 := by simp [h]


/-- Multiplying the third-order relation by 2κ avoids division in A. -/
theorem hirota_three_scaled (D : A →ₗ[K] A) (hD : Leibniz D)
    (α β : K) (hk : β-α ≠ 0) (L R H : A)
    (h : TauRelation D α β ((2*(β-α))⁻¹) L R H) :
    (2*(β-α)) • hirota3 D α β L R =
      L * (((α+β)*(β-α)) • D (D H) - comm H (D H)) * R := by
  rw [hirota_three D hD α β ((2*(β-α))⁻¹) L R H h]
  simp only [add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_smul, mul_assoc]
  match_scalars <;> field_simp [hk]; ring

/-- After imposing (1.20), its derivative reduces the fourth-order
identity to the precursor (1.12), multiplied by the two tau factors. -/
theorem hirota_four_reduced (D : A →ₗ[K] A) (hD : Leibniz D)
    (α β : K) (hk : β-α ≠ 0) (L R H : A)
    (h : TauRelation D α β ((2*(β-α))⁻¹) L R H)
    (h20 : comm H (D H) = ((α+β)*(β-α)) • D (D H)) :
    (8 : K) • hirota4 D α β L R =
      L * ((β-α)^2 • D (D (D H)) + (6 : K) • (D H*D H)) * R := by
  have hh := congrArg (fun x : A => D x) h20
  rw [derivative_comm D hD, map_smul, comm_self, zero_add] at hh
  rw [hirota_four D hD α β ((2*(β-α))⁻¹) L R H h, h20,
    comm_smul_right, hh]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, smul_smul, mul_assoc]
  match_scalars <;> field_simp [hk] <;> ring

/-- Forward implication: the Hamiltonian commutator and precursor give all
three bilinear equations in (1.13), for tau factors satisfying (1.22). -/
theorem hamiltonian_to_tau (D : A →ₗ[K] A) (hD : Leibniz D)
    (α β : K) (hk : β-α ≠ 0) (L R H t : A) (ht : Central t)
    (h : TauRelation D α β ((2*(β-α))⁻¹) L R H)
    (h20 : comm H (D H) = ((α+β)*(β-α)) • D (D H))
    (h12 : precursor (D H) (D (D (D H))) t (β-α) = 0) :
    hirota1 D α β L R = 0 ∧ hirota3 D α β L R = 0 ∧
      hirota4 D α β L R + (1/8 : K) • (t*L*R) = 0 := by
  refine ⟨hirota_one D α β _ L R H h, ?_, ?_⟩
  · apply cancel_scalar (mul_ne_zero (show (2 : K) ≠ 0 by norm_num) hk)
    rw [hirota_three_scaled D hD α β hk L R H h, h20, sub_self]
    simp
  · apply cancel_scalar (show (8 : K) ≠ 0 by norm_num)
    calc
      (8 : K) • (hirota4 D α β L R + (1/8 : K) • (t*L*R)) =
          L * precursor (D H) (D (D (D H))) t (β-α) * R := by
        rw [smul_add, hirota_four_reduced D hD α β hk L R H h h20, ht L, precursor]
        qpoly
      _ = (8 : K) • (0 : A) := by simp [h12]

/-- Reverse implication given the same log-derivative relations: invertibility
allows cancellation of the tau factors, restoring (1.20) and (1.12).
The subsequent canonical-commutator recovery and normalization are in A2. -/
theorem tau_to_precursor (D : A →ₗ[K] A) (hD : Leibniz D)
    (α β : K) (hk : β-α ≠ 0) (L R Li Ri H t : A) (ht : Central t)
    (hLi : Li*L=1) (hRi : R*Ri=1)
    (h : TauRelation D α β ((2*(β-α))⁻¹) L R H)
    (h3 : hirota3 D α β L R = 0)
    (h4 : hirota4 D α β L R + (1/8 : K) • (t*L*R) = 0) :
    comm H (D H) = ((α+β)*(β-α)) • D (D H) ∧
      precursor (D H) (D (D (D H))) t (β-α) = 0 := by
  have hs : L * (((α+β)*(β-α)) • D (D H) - comm H (D H)) * R = 0 := by
    rw [← hirota_three_scaled D hD α β hk L R H h, h3, smul_zero]
  have h20 := (sub_eq_zero.mp (sandwich_zero L R Li Ri _ hLi hRi hs)).symm
  refine ⟨h20, ?_⟩
  apply sandwich_zero L R Li Ri _ hLi hRi
  calc
    L * precursor (D H) (D (D (D H))) t (β-α) * R =
        (8 : K) • (hirota4 D α β L R + (1/8 : K) • (t*L*R)) := by
      rw [smul_add, hirota_four_reduced D hD α β hk L R H h h20, ht L, precursor]
      qpoly
    _ = 0 := by rw [h4, smul_zero]

omit [CharZero K] in
/-- The order-one equation determines compatible log derivatives for an
invertible left tau factor. Nonzero u is the cleared normalization. -/
theorem reconstruct_tau_relation (D : A →ₗ[K] A) (α β u : K) (hu : u ≠ 0)
    (L R Li : A) (hLi : Li*L=1) (hLr : L*Li=1)
    (h1 : hirota1 D α β L R = 0) :
    TauRelation D α β u L R (-(u⁻¹) • (Li*(α • D L))) := by
  let H := -(u⁻¹) • (Li*(α • D L))
  change TauRelation D α β u L R H
  have hL : α • D L = -u • (L*H) := by
    dsimp only [H]
    rw [mul_smul_comm, smul_smul, ← mul_assoc, hLr, one_mul]
    have hn : -u * -(u⁻¹) = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ hu]
    rw [hn, one_smul]
  refine ⟨hL, ?_⟩
  change (α • D L)*R + L*(β • D R)=0 at h1
  have hh : L * (β • D R - u • (H*R)) = 0 := by
    calc
      L * (β • D R - u • (H*R)) = (α • D L)*R + L*(β • D R) := by
        rw [hL]; qpoly
      _ = 0 := h1
  have hz := congrArg (fun x : A => Li*x) hh
  rw [← mul_assoc, hLi, one_mul, mul_zero] at hz
  exact sub_eq_zero.mp hz


/-- End-to-end reverse implication of §1.3. The original tau pair determines
H₀. A conserved residual C normalizes H = H₀ + C to the Hamiltonian form.
The canonical commutator and the two Hamiltonian commutators hold for H.
This does not assert that the original tau pair describes the shifted H. -/
theorem tau_to_normalized_hamiltonian (D : A →ₗ[K] A) (hD : Leibniz D)
    (α β : K) (hk : β-α ≠ 0) (L R Li Ri t : A) (ht : Central t)
    (hDt : D t = 1) (hLi : Li*L=1) (hLr : L*Li=1) (hRi : R*Ri=1)
    (h1 : hirota1 D α β L R = 0)
    (h3 : hirota3 D α β L R = 0)
    (h4 : hirota4 D α β L R + (1/8 : K) • (t*L*R) = 0) :
    let u := (2*(β-α))⁻¹
    let H₀ := -(u⁻¹) • (Li*(α • D L))
    let C := energy H₀ (D H₀) (D (D H₀)) t (β-α)
    let H := H₀ + C
    TauRelation D α β u L R H₀ ∧ D C = 0 ∧ comm C (D H₀) = 0 ∧
      (β-α) • comm (D (D H)) (D H) = (α+β) • (1 : A) ∧
      energy H (D H) (D (D H)) t (β-α) = 0 ∧
      H = hamiltonian (K := K) (-(D H)) (-((β-α) • D (D H))) t ∧
      comm H (D H) = ((α+β)*(β-α)) • D (D H) ∧
      (β-α) • comm H (D (D H)) = -(α+β) • ((6 : K) • (D H*D H) + t) := by
  let u := (2*(β-α))⁻¹
  let H₀ := -(u⁻¹) • (Li*(α • D L))
  let C := energy H₀ (D H₀) (D (D H₀)) t (β-α)
  let H := H₀ + C
  change TauRelation D α β u L R H₀ ∧ D C = 0 ∧ comm C (D H₀) = 0 ∧
      (β-α) • comm (D (D H)) (D H) = (α+β) • (1 : A) ∧
      energy H (D H) (D (D H)) t (β-α) = 0 ∧
      H = hamiltonian (K := K) (-(D H)) (-((β-α) • D (D H))) t ∧
      comm H (D H) = ((α+β)*(β-α)) • D (D H) ∧
      (β-α) • comm H (D (D H)) = -(α+β) • ((6 : K) • (D H*D H) + t)
  have hu : u ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) hk)
  have htau : TauRelation D α β u L R H₀ :=
    reconstruct_tau_relation D α β u hu L R Li hLi hLr h1
  obtain ⟨h20, hP⟩ := tau_to_precursor D hD α β hk L R Li Ri H₀ t ht hLi hRi htau h3 h4
  have hc : (β-α)^2 • D (D (D H₀)) = -((6 : K) • (D H₀*D H₀) + t) := by
    calc
      (β-α)^2 • D (D (D H₀)) =
          precursor (D H₀) (D (D (D H₀))) t (β-α) - ((6 : K) • (D H₀*D H₀) + t) := by
        unfold precursor
        qpoly
      _ = _ := by rw [hP, zero_sub]
  have hcan := recover_canonical D hD H₀ t (α+β) (β-α) hk ht hDt h20 hc
  have hDC : D C = 0 := conserved_energy D hD H₀ t (α+β) (β-α) hk ht hDt hP hcan
  have hCa : comm C (D H₀) = 0 :=
    residual_comm_a H₀ (D H₀) (D (D H₀)) t (α+β) (β-α) hk ht h20 hcan
  have ha : D H = D H₀ := by
    change D (H₀+C) = D H₀
    rw [map_add, hDC, add_zero]
  have hb : D (D H) = D (D H₀) := congrArg (fun x : A => D x) ha
  have hcan' : (β-α) • comm (D (D H)) (D H) = (α+β) • (1 : A) := by
    rwa [hb, ha]
  have hE : energy H (D H) (D (D H)) t (β-α) = 0 :=
    normalize_plus D H₀ t (β-α) hDC
  have hH := energy_zero_to_hamiltonian H (D H) (D (D H)) t (β-α) hE
  have hComm := reconstruct_commutators H (D H) (D (D H)) t (α+β) (β-α) ht hH hcan'
  exact ⟨htau, hDC, hCa, hcan', hE, hH, hComm.1, hComm.2⟩

omit [CharZero K] in
/-- An unchanged invertible left tau factor cannot describe two Hamiltonians
that differ by a nonzero shift. This guards the interpretation of normalization. -/
theorem same_left_tau_shift_forces_zero (D : A →ₗ[K] A) (α u : K) (hu : u ≠ 0)
    (L Li H C : A) (hLi : Li*L=1)
    (hL : α • D L = -u • (L*H))
    (hL' : α • D L = -u • (L*(H+C))) : C = 0 := by
  have heq : L*H = L*(H+C) := cancel_scalar (neg_ne_zero.mpr hu) (hL.symm.trans hL')
  have hz : L*C = 0 := by
    calc
      L*C = L*(H+C)-L*H := by noncomm_ring
      _ = 0 := by rw [← heq, sub_self]
  calc
    C = (Li*L)*C := by rw [hLi, one_mul]
    _ = Li*(L*C) := by rw [mul_assoc]
    _ = 0 := by rw [hz, mul_zero]

end QuantumPainleve
