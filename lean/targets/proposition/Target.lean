import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (G : Type) (groupG : Group G) (finiteG : Finite G),
    letI : Group G := groupG
    letI : Finite G := finiteG
    letI : Fintype G := Fintype.ofFinite G
    Odd (Nat.card G) ∧
      Subgroup.center G = ⊥ ∧
      (Finset.univ.lcm fun x : G => (conjugatesOf x).ncard) ≠ Nat.card G
