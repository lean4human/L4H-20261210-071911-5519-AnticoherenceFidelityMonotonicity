import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

-- The spin action, reduction, and channel definitions follow the trace-distance target
-- aligned with the TrureTuring module AnticoherenceTraceDistanceRefutation.

noncomputable def FidelityAnticoherence.dickeIsometry (n : ℕ) :
    Matrix (Fin n → Fin 2) (Fin (n + 1)) ℂ :=
  fun x r => if (∑ k, (x k).val) = r.val then
    (Real.sqrt (n.choose r.val : ℝ) : ℂ)⁻¹ else 0

def FidelityAnticoherence.tensorOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

noncomputable def FidelityAnticoherence.spinAction (n : ℕ)
    (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (FidelityAnticoherence.dickeIsometry n)ᴴ *
    FidelityAnticoherence.tensorOp (fun _ : Fin n => u.val) *
    FidelityAnticoherence.dickeIsometry n

noncomputable def FidelityAnticoherence.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

noncomputable def FidelityAnticoherence.reducedState {n : ℕ} (t : ℕ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ :=
  if ht : t ≤ n then
    let e : (Fin t → Fin 2) × (Fin (n - t) → Fin 2) ≃ (Fin n → Fin 2) :=
      (Fin.appendEquiv t (n - t)).trans
        (Equiv.cast (congrArg (fun m => Fin m → Fin 2) (Nat.add_sub_of_le ht)))
    (FidelityAnticoherence.dickeIsometry t)ᴴ *
      FidelityAnticoherence.partialTraceRight
        ((FidelityAnticoherence.dickeIsometry n * ρ * (FidelityAnticoherence.dickeIsometry n)ᴴ).submatrix e e) *
      FidelityAnticoherence.dickeIsometry t
  else 0

-- Equation (26) uses the positive matrix square root of the reduced state.
noncomputable def FidelityAnticoherence.anticoherence {n : ℕ} (t : ℕ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  open Classical MatrixOrder in
  let traceSqrt := Complex.re (CFC.sqrt (FidelityAnticoherence.reducedState t ρ)).trace
  (traceSqrt ^ 2 - 1) / (t : ℝ)

/-- Tensor product of linear matrix maps in the matrix-unit bases.
    This construction follows Alex Meiburg's Physlib implementation via TrureTuring. -/
noncomputable def FidelityAnticoherence.kron {A B C D R : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq C]
    [CommSemiring R]
    (f : Matrix A A R →ₗ[R] Matrix B B R) (g : Matrix C C R →ₗ[R] Matrix D D R) :
    Matrix (A × C) (A × C) R →ₗ[R] Matrix (B × D) (B × D) R :=
  let tensorMatrix := LinearMap.toMatrix
    (Module.Basis.tensorProduct (Matrix.stdBasis R A A) (Matrix.stdBasis R C C))
    (Module.Basis.tensorProduct (Matrix.stdBasis R B B) (Matrix.stdBasis R D D))
    (TensorProduct.map f g)
  let reindexed := Matrix.reindex (Equiv.prodProdProdComm B B D D)
    (Equiv.prodProdProdComm A A C C) tensorMatrix
  Matrix.toLin (Matrix.stdBasis R (A × C) (A × C)) (Matrix.stdBasis R (B × D) (B × D)) reindexed

def FidelityAnticoherence.IsCovariantChannel {n : ℕ}
    (φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  (∀ k : ℕ, ∀ ⦃x : Matrix (Fin (n + 1) × Fin k) (Fin (n + 1) × Fin k) ℂ⦄, x.PosSemidef →
    (FidelityAnticoherence.kron φ (LinearMap.id : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ]
      Matrix (Fin k) (Fin k) ℂ) x).PosSemidef) ∧
  (∀ x, (φ x).trace = x.trace) ∧
  ∀ (u : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
    φ (FidelityAnticoherence.spinAction n u * x * (FidelityAnticoherence.spinAction n u)ᴴ) =
      FidelityAnticoherence.spinAction n u * φ x * (FidelityAnticoherence.spinAction n u)ᴴ

/-- Axiom (T4) for the fidelity-based total anticoherence candidate in Eq. (26). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t → t ≤ n →
    ∀ φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      FidelityAnticoherence.IsCovariantChannel φ →
    ∀ ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      ρ.PosSemidef → ρ.trace = 1 →
        FidelityAnticoherence.anticoherence t ρ ≤ FidelityAnticoherence.anticoherence t (φ ρ)
