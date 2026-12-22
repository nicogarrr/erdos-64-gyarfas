/-
  Erdős #64 — puente entre la lista finita {4, 8, 16, 32} usada por
  `AvoidsDyadic` (Contraction.lean) y la definición general
  `IsDyadic n := ∃ k ≥ 2, n = 2^k` (Dyadic.lean).

  Hueco que cierra: las tablas C14/C15 probaban evitación de la lista
  finita, pero ningún teorema decía que esa lista agota las longitudes
  diádicas que pueden caer en un intervalo de levantamiento acotado
  por 32. Sin ese puente, «evita {4,8,16,32}» no implicaba formalmente
  «ningún levantamiento es diádico».

  Alcance honesto: solo el puente aritmético. La contracción de
  triángulos, que un ciclo del núcleo levante de verdad todo el
  intervalo [l+s, l+2s], y los censos de estratos siguen fuera de Lean
  (hipótesis / trabajo de cabina), igual que en Contraction.lean.
  Nada de esto prueba #64, t ≤ 4 ni t ≤ 5 por sí solo.
-/
import Cabina.Contraction

namespace Cabina

/-- Clasificación completa hasta 32: toda longitud diádica `≤ 32` es
    una de 4, 8, 16, 32. Es decir, la lista de `AvoidsDyadic` no omite
    ninguna longitud diádica en ese rango (la siguiente es 64). -/
theorem dyadic_le_32_mem {n : Nat} (h : IsDyadic n) (hn : n ≤ 32) :
    n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 := by
  obtain ⟨k, hk, rfl⟩ := h
  have hk5 : k ≤ 5 := by
    rcases Nat.lt_or_ge k 6 with hlt | hge
    · omega
    · have h64 : 2 ^ 6 ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by omega) hge
      omega
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Recíproco: cada elemento de la lista finita es diádico en el
    sentido general. Junto con `dyadic_le_32_mem`, la lista es
    exactamente el conjunto de diádicas `≤ 32`. -/
theorem mem_dyadic_list_isDyadic {n : Nat}
    (h : n ∈ [4, 8, 16, 32]) : IsDyadic n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact dyadic_four
  · exact dyadic_eight
  · exact dyadic_sixteen
  · exact dyadic_thirtytwo

/-- Puente principal: si el intervalo de levantamiento `[l+s, l+2s]`
    queda acotado por 32, evitar la lista finita `{4,8,16,32}` equivale
    a que ninguna longitud del intervalo sea diádica en el sentido
    general `IsDyadic`. Sin la cota 32 la equivalencia es falsa
    (p. ej. el intervalo podría contener 64). -/
theorem avoidsDyadic_iff_no_dyadic_in_interval_of_le_32
    {l s : Nat} (hupper : l + 2 * s ≤ 32) :
    AvoidsDyadic l s ↔
      ∀ d : Nat, IsDyadic d → ¬ (l + s ≤ d ∧ d ≤ l + 2 * s) := by
  constructor
  · intro havoid d hd hmem
    have hd32 : d ≤ 32 := by omega
    rcases dyadic_le_32_mem hd hd32 with rfl | rfl | rfl | rfl
    · exact havoid 4 (by simp) hmem
    · exact havoid 8 (by simp) hmem
    · exact havoid 16 (by simp) hmem
    · exact havoid 32 (by simp) hmem
  · intro hnone d hd hmem
    exact hnone d (mem_dyadic_list_isDyadic hd) hmem

/-- Corolario C14 en sentido general: con `s ≤ 6`, un ciclo del núcleo
    de longitud 14 no levanta ninguna longitud diádica (no solo evita
    la lista) si y solo si `s ∈ {0,3,4,5,6}`. La cota se cumple porque
    `14 + 2·6 = 26 ≤ 32`. -/
theorem c14_no_dyadic_lift_iff {s : Nat} (hs : s ≤ 6) :
    (∀ d : Nat, IsDyadic d → ¬ (14 + s ≤ d ∧ d ≤ 14 + 2 * s)) ↔
      s = 0 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
  rw [← avoidsDyadic_iff_no_dyadic_in_interval_of_le_32 (by omega : 14 + 2 * s ≤ 32)]
  exact c14_table hs

/-- Corolario C15 en sentido general: con `s ≤ 6`, longitud 15 no
    levanta ninguna longitud diádica si y solo si `s ∈ {0,2,3,4,5,6}`.
    La cota se cumple porque `15 + 2·6 = 27 ≤ 32`. -/
theorem c15_no_dyadic_lift_iff {s : Nat} (hs : s ≤ 6) :
    (∀ d : Nat, IsDyadic d → ¬ (15 + s ≤ d ∧ d ≤ 15 + 2 * s)) ↔
      s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
  rw [← avoidsDyadic_iff_no_dyadic_in_interval_of_le_32 (by omega : 15 + 2 * s ≤ 32)]
  exact c15_table hs

end Cabina

-- Control de axiomas: debe dar solo los estándar o ninguno.
#print axioms Cabina.dyadic_le_32_mem
#print axioms Cabina.avoidsDyadic_iff_no_dyadic_in_interval_of_le_32
#print axioms Cabina.c14_no_dyadic_lift_iff
#print axioms Cabina.c15_no_dyadic_lift_iff
