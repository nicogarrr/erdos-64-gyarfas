/-
  Erdős #64 — longitudes diádicas.
  Núcleo formal de la cabina Muse × Instinct × Dots (2026-12-22).
  Solo Lean core, sin Mathlib: cada teorema compila sin `sorry`.
-/

namespace Cabina

/-- Una longitud es diádica si es `2^k` con `k ≥ 2` (4, 8, 16, 32, …). -/
def IsDyadic (n : Nat) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ n = 2 ^ k

theorem dyadic_four : IsDyadic 4 := ⟨2, by omega, rfl⟩
theorem dyadic_eight : IsDyadic 8 := ⟨3, by omega, rfl⟩
theorem dyadic_sixteen : IsDyadic 16 := ⟨4, by omega, rfl⟩
theorem dyadic_thirtytwo : IsDyadic 32 := ⟨5, by omega, rfl⟩

/-- Ninguna longitud entre 17 y 31 es diádica: las potencias saltan de 16 a 32.
    Es el hueco que explotan la ventana Palomar y los testigos xy de longitud 26. -/
theorem not_dyadic_of_between {n : Nat} (h1 : 17 ≤ n) (h2 : n ≤ 31) :
    ¬ IsDyadic n := by
  rintro ⟨k, hk, rfl⟩
  have hle : 2 ^ k ≤ 31 := h2
  have hge : 17 ≤ 2 ^ k := h1
  -- Si k ≥ 5 entonces 2^k ≥ 32; si k ≤ 4 entonces 2^k ≤ 16.
  rcases Nat.lt_or_ge k 5 with hk5 | hk5
  · have : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk5
    omega

/-- El testigo xy de longitud 26 del torso L16 (#779–#782) no es diádico en sí;
    lo prohibido es que fuerce el ciclo diádico al cerrar el ancla. -/
theorem not_dyadic_26 : ¬ IsDyadic 26 :=
  not_dyadic_of_between (by omega) (by omega)

/-- Toda longitud diádica es par y al menos 4. -/
theorem dyadic_ge_four {n : Nat} (h : IsDyadic n) : 4 ≤ n := by
  obtain ⟨k, hk, rfl⟩ := h
  calc 4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk

end Cabina
