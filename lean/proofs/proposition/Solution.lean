import Target
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

open Finset

theorem paley_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
  exact fun h' => h' h

theorem paley_neg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F % 4 = 3) (a : F) : quadraticChar F (-a) = -quadraticChar F a := by
  rw [← neg_one_mul, map_mul, paley_neg_one h, neg_one_mul]

/-- The shifted Jacobi sum of the quadratic character. -/
theorem paley_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F % 4 = 3) (hF : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    ∑ z, quadraticChar F (z - x) * quadraticChar F (y - z) = 1 := by
  have hd : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have hJ : jacobiSum (quadraticChar F) (quadraticChar F) = 1 := by
    have h1 := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic F).inv, paley_neg_one h, neg_neg] at h1
    exact h1
  rw [← hJ, jacobiSum]
  refine (Fintype.sum_equiv ((Equiv.mulLeft₀ (y - x) hd).trans (Equiv.addLeft x)) _ _
    fun t => ?_).symm
  have e1 : x + (y - x) * t - x = (y - x) * t := by ring
  have e2 : y - (x + (y - x) * t) = (y - x) * (1 - t) := by ring
  change _ = quadraticChar F (x + (y - x) * t - x) * quadraticChar F (y - (x + (y - x) * t))
  rw [e1, e2, map_mul, map_mul]
  have h2 := quadraticChar_sq_one hd
  linear_combination (-(quadraticChar F t * quadraticChar F (1 - t))) * h2

/-- Every ordered pair has at most `(card F + 1) / 4` two-step connections. -/
theorem paley_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F % 4 = 3) (hF : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    4 * (Finset.univ.filter fun z : F =>
      quadraticChar F (z - x) = 1 ∧ quadraticChar F (y - z) = 1).card ≤ Fintype.card F + 1 := by
  have hb : ∀ a : F, 0 ≤ 1 + quadraticChar F a := fun a => by
    by_cases ha : a = 0
    · rw [ha, quadraticChar_zero]
      norm_num
    · rcases quadraticChar_dichotomy ha with h | h <;> rw [h] <;> norm_num
  have s1 : ∑ z, quadraticChar F (z - x) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl
  have s2 : ∑ z, quadraticChar F (y - z) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Fintype.sum_equiv (Equiv.subLeft y) _ _ fun _ => rfl
  have key : ∑ z, (1 + quadraticChar F (z - x)) * (1 + quadraticChar F (y - z)) =
      (Fintype.card F : ℤ) + 1 := by
    have e : ∀ z, (1 + quadraticChar F (z - x)) * (1 + quadraticChar F (y - z)) =
        1 + quadraticChar F (z - x) + quadraticChar F (y - z) +
          quadraticChar F (z - x) * quadraticChar F (y - z) := fun z => by ring
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, s1, s2, paley_sum h hF hxy]
    simp
  have hle : ∑ z, (if quadraticChar F (z - x) = 1 ∧ quadraticChar F (y - z) = 1
      then (4 : ℤ) else 0) ≤ (Fintype.card F : ℤ) + 1 := by
    rw [← key]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with hz
    · rw [hz.1, hz.2]
      norm_num
    · exact mul_nonneg (hb _) (hb _)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hle
  have : ((4 * (Finset.univ.filter fun z : F =>
      quadraticChar F (z - x) = 1 ∧ quadraticChar F (y - z) = 1).card : ℕ) : ℤ) ≤
      ((Fintype.card F + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast this

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro j hj k
  have h9 : ∀ i : ℕ, 3 ^ (2 * i + 1) % 4 = 3 := fun i => by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hq3 := h9 j
  have hk : 4 * k + 3 = 3 ^ (2 * j + 1) := by
    have hq : ∀ q : ℕ, q % 4 = 3 → 4 * ((q - 3) / 4) + 3 = q := fun q h => by omega
    exact hq _ hq3
  clear_value k
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype (GaloisField 3 (2 * j + 1)) := Fintype.ofFinite _
  obtain ⟨F, iF, iT, hcard, hchar⟩ : ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 4 * k + 3 ∧ ringChar F ≠ 2 := by
    refine ⟨GaloisField 3 (2 * j + 1), inferInstance, inferInstance, ?_, ?_⟩
    · rw [hk, ← Nat.card_eq_fintype_card]
      exact GaloisField.card 3 (2 * j + 1) (Nat.succ_ne_zero _)
    · rw [ringChar.eq (GaloisField 3 (2 * j + 1)) 3]
      norm_num
  have h4 : Fintype.card F % 4 = 3 := by omega
  have e : Fin (4 * k + 3) ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun a b => quadraticChar F (e b - e a) = 1, ⟨fun a => ?_, fun a b hab => ?_⟩, ?_⟩
  · change ¬ quadraticChar F (e a - e a) = 1
    rw [sub_self, quadraticChar_zero]
    norm_num
  · change quadraticChar F (e b - e a) = 1 ↔ ¬ quadraticChar F (e a - e b) = 1
    have hne : e b - e a ≠ 0 := sub_ne_zero.2 fun h => hab (e.injective h).symm
    rw [← neg_sub (e b) (e a), paley_neg h4]
    rcases quadraticChar_dichotomy hne with h | h <;> rw [h] <;> norm_num
  · rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ : ∃ x, x = g (Sum.inl 0) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = g (Sum.inl 1) := ⟨_, rfl⟩
    have hxy : e x ≠ e y := fun h => by
      have := g.injective (hx.symm.trans ((e.injective h).trans hy))
      simp at this
    have hw : ∀ a : Fin (k + 2), quadraticChar F (e (g (Sum.inr ⟨a, 0⟩)) - e x) = 1 ∧
        quadraticChar F (e y - e (g (Sum.inr ⟨a, 0⟩))) = 1 := by
      intro a
      have h0 := hg a 0 (by norm_num)
      have h1 := hg a 1 (by norm_num)
      rw [hx, hy]
      exact ⟨h0, h1⟩
    have hc := paley_count h4 hchar hxy
    have hle : k + 2 ≤ (Finset.univ.filter fun z : F =>
        quadraticChar F (z - e x) = 1 ∧ quadraticChar F (e y - z) = 1).card := by
      have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (k + 2))))
        (t := Finset.univ.filter fun z : F =>
          quadraticChar F (z - e x) = 1 ∧ quadraticChar F (e y - z) = 1)
        (fun a => e (g (Sum.inr ⟨a, 0⟩)))
        (fun a _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw a⟩))
        (fun a _ b _ hab => by
          have := g.injective (e.injective hab)
          simpa using this)
      rwa [Finset.card_univ, Fintype.card_fin] at h
    omega
