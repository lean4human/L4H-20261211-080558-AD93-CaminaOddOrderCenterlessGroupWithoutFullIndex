import Target

private def CaminaOdd.multiplier (j : ZMod 21) : ZMod 301 :=
  9 ^ j.val

private theorem CaminaOdd.mul_add (j k : ZMod 21) :
    CaminaOdd.multiplier (j + k) = CaminaOdd.multiplier j * CaminaOdd.multiplier k := by
  have horder : (9 : ZMod 301) ^ (21 : ℕ) = 1 := by decide
  unfold CaminaOdd.multiplier
  rw [ZMod.val_add, ← pow_add]
  conv_rhs =>
    rw [← Nat.mod_add_div (j.val + k.val) 21, pow_add, pow_mul, horder, one_pow, mul_one]

private structure CaminaOdd.Element where
  translation : ZMod 301
  exponent : ZMod 21
  deriving DecidableEq

private instance : One CaminaOdd.Element :=
  ⟨⟨0, 0⟩⟩

private instance : Mul CaminaOdd.Element :=
  ⟨fun x y => ⟨x.translation + CaminaOdd.multiplier x.exponent * y.translation,
    x.exponent + y.exponent⟩⟩

private instance : Inv CaminaOdd.Element :=
  ⟨fun x => ⟨-(CaminaOdd.multiplier (-x.exponent) * x.translation), -x.exponent⟩⟩

private theorem CaminaOdd.ext {x y : CaminaOdd.Element}
    (ha : x.translation = y.translation) (hb : x.exponent = y.exponent) : x = y := by
  cases x
  cases y
  simp_all

private instance : Group CaminaOdd.Element :=
  Group.ofLeftAxioms
    (fun x y z => by
      apply CaminaOdd.ext
      · change (x.translation + CaminaOdd.multiplier x.exponent * y.translation) +
          CaminaOdd.multiplier (x.exponent + y.exponent) * z.translation =
          x.translation + CaminaOdd.multiplier x.exponent *
            (y.translation + CaminaOdd.multiplier y.exponent * z.translation)
        rw [CaminaOdd.mul_add]
        ring
      · exact add_assoc _ _ _)
    (fun x => by
      apply CaminaOdd.ext
      · change 0 + CaminaOdd.multiplier 0 * x.translation = x.translation
        have : CaminaOdd.multiplier 0 = 1 := by decide
        rw [this, one_mul, zero_add]
      · exact zero_add _)
    (fun x => by
      apply CaminaOdd.ext
      · exact neg_add_cancel _
      · exact neg_add_cancel _)

private def CaminaOdd.coord : CaminaOdd.Element ≃ ZMod 301 × ZMod 21 where
  toFun x := (x.translation, x.exponent)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Finite CaminaOdd.Element :=
  Finite.of_injective CaminaOdd.coord CaminaOdd.coord.injective

private theorem CaminaOdd.card : Nat.card CaminaOdd.Element = 6321 := by
  rw [Nat.card_congr CaminaOdd.coord, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private def CaminaOdd.shift (a : ZMod 301) : CaminaOdd.Element := ⟨a, 0⟩
private def CaminaOdd.rotate (b : ZMod 21) : CaminaOdd.Element := ⟨0, b⟩

private theorem CaminaOdd.center : Subgroup.center CaminaOdd.Element = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Subgroup.mem_bot]
  have hcomm := Subgroup.mem_center_iff.mp hx
  have hshift := congrArg CaminaOdd.Element.translation (hcomm (CaminaOdd.shift 1))
  change 1 + CaminaOdd.multiplier 0 * x.translation =
    x.translation + CaminaOdd.multiplier x.exponent * 1 at hshift
  have hzero : CaminaOdd.multiplier 0 = 1 := by decide
  have hexp : x.exponent = 0 := by
    apply (show ∀ j : ZMod 21, CaminaOdd.multiplier j = 1 → j = 0 by decide)
    rw [hzero, one_mul, mul_one, add_comm 1] at hshift
    exact (add_left_cancel hshift).symm
  have hrot := congrArg CaminaOdd.Element.translation (hcomm (CaminaOdd.rotate 1))
  change 0 + CaminaOdd.multiplier 1 * x.translation =
    x.translation + CaminaOdd.multiplier x.exponent * 0 at hrot
  have hone : CaminaOdd.multiplier 1 = 9 := by decide
  simp only [hone, zero_add, mul_zero, add_zero] at hrot
  have h8 : (8 : ZMod 301) * x.translation = 0 := by
    linear_combination hrot
  have hInv : (113 : ZMod 301) * 8 = 1 := by decide
  apply CaminaOdd.ext _ hexp
  change x.translation = 0
  calc
    x.translation = ((113 : ZMod 301) * 8) * x.translation := by rw [hInv, one_mul]
    _ = 0 := by rw [mul_assoc, h8, mul_zero]

private theorem CaminaOdd.rotate_commute (b c : ZMod 21) :
    Commute (CaminaOdd.rotate b) (CaminaOdd.rotate c) := by
  apply CaminaOdd.ext
  · change 0 + CaminaOdd.multiplier b * 0 = 0 + CaminaOdd.multiplier c * 0
    simp
  · exact add_comm _ _

private theorem CaminaOdd.shift_conj (a : ZMod 301) (b : ZMod 21) :
    MulAut.conj (CaminaOdd.shift a) (CaminaOdd.rotate b) =
      ⟨(1 - CaminaOdd.multiplier b) * a, b⟩ := by
  have hzero : CaminaOdd.multiplier 0 = 1 := by decide
  rw [MulAut.conj_apply]
  apply CaminaOdd.ext
  · change (a + CaminaOdd.multiplier 0 * 0) +
      CaminaOdd.multiplier (0 + b) * (-(CaminaOdd.multiplier (-0) * a)) =
      (1 - CaminaOdd.multiplier b) * a
    simp [hzero]
    ring
  · change 0 + b + -0 = b
    simp

private theorem CaminaOdd.has_order_seven (x : CaminaOdd.Element) :
    ∃ y ∈ Subgroup.centralizer {x}, orderOf y = 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases hx : x.exponent.val % 3 = 0
  · refine ⟨CaminaOdd.shift 43, Subgroup.mem_centralizer_singleton_iff.mpr ?_,
      orderOf_eq_prime (by decide) (by decide)⟩
    have hfix : CaminaOdd.multiplier x.exponent * 43 = 43 :=
      (show ∀ j : ZMod 21, j.val % 3 = 0 → CaminaOdd.multiplier j * 43 = 43 by decide)
        x.exponent hx
    have hzero : CaminaOdd.multiplier 0 = 1 := by decide
    apply CaminaOdd.ext
    · change 43 + CaminaOdd.multiplier 0 * x.translation =
        x.translation + CaminaOdd.multiplier x.exponent * 43
      rw [hfix, hzero, one_mul, add_comm]
    · change 0 + x.exponent = x.exponent + 0
      simp
  · let t := 1 - CaminaOdd.multiplier x.exponent
    have ht : Nat.Coprime t.val 301 :=
      (show ∀ j : ZMod 21, j.val % 3 ≠ 0 →
        Nat.Coprime (1 - CaminaOdd.multiplier j).val 301 by decide) x.exponent hx
    let u := ZMod.unitOfCoprime t.val ht
    have hu : (u : ZMod 301) = t := by
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    let a := ((u⁻¹ : (ZMod 301)ˣ) : ZMod 301) * x.translation
    let e := MulAut.conj (CaminaOdd.shift a)
    have he : e (CaminaOdd.rotate x.exponent) = x := by
      change MulAut.conj (CaminaOdd.shift a) (CaminaOdd.rotate x.exponent) = x
      rw [CaminaOdd.shift_conj]
      refine CaminaOdd.ext ?_ ?_
      swap
      · rfl
      change t * a = x.translation
      dsimp [a]
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    refine ⟨e (CaminaOdd.rotate 3), Subgroup.mem_centralizer_singleton_iff.mpr ?_, ?_⟩
    · rw [← he]
      exact (CaminaOdd.rotate_commute 3 x.exponent).map e
    · apply orderOf_eq_prime
      · rw [← map_pow, show CaminaOdd.rotate 3 ^ 7 = 1 by decide, map_one]
      · intro h
        apply (show CaminaOdd.rotate 3 ≠ 1 by decide)
        exact e.injective (h.trans e.map_one.symm)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨CaminaOdd.Element, inferInstance, inferInstance, ?_⟩
  refine ⟨by rw [CaminaOdd.card]; decide, CaminaOdd.center, ?_⟩
  have hclass (x : CaminaOdd.Element) : (conjugatesOf x).ncard ∣ 903 := by
    obtain ⟨y, hy, hord⟩ := CaminaOdd.has_order_seven x
    have hcentralizer := (Subgroup.centralizer {x}).orderOf_dvd_natCard hy
    rw [hord] at hcentralizer
    obtain ⟨q, hq⟩ := hcentralizer
    have hindex := (Subgroup.centralizer {x}).index_mul_card
    rw [Subgroup.index_centralizer_eq_ncard, CaminaOdd.card, hq, ← mul_left_comm] at hindex
    exact ⟨q, by omega⟩
  let _ : Fintype CaminaOdd.Element := Fintype.ofFinite _

  have hlcm : (Finset.univ.lcm fun x : CaminaOdd.Element => (conjugatesOf x).ncard) ∣ 903 :=
    Finset.lcm_dvd (fun x _ => hclass x)
  intro heq
  rw [heq, CaminaOdd.card] at hlcm
  exact (by decide : ¬ (6321 : ℕ) ∣ 903) hlcm
