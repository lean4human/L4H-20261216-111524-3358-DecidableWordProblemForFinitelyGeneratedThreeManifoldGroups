import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Computability.RE

def eval37237 {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (w : List (Fin k × Bool)) : G :=
  (w.map fun i => if i.2 then s i.1 else (s i.1)⁻¹).prod

def bad37237 (G : Type) [Group G] : Prop :=
  ∃ (k : ℕ) (s : Fin k → G),
    (∀ g : G, ∃ w, eval37237 s w = g) ∧
    ¬ ComputablePred (fun w => eval37237 s w = 1)

abbrev Half37237 := {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0}

def charts37237 (M : Type) [TopologicalSpace M] : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ V : Set Half37237, IsOpen V ∧ Nonempty (U ≃ₜ V)

def wishpool_target_prop : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M], charts37237 M →
    ∀ x : M, ¬ bad37237 (FundamentalGroup M x)