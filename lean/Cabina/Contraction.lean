/-
  Erdős #64 — reducción por contracción de triángulos (Dots #120,
  auditada por Muse #145) y teorema de estratos t ≤ 5 de la pieza34.

  Alcance honesto: aquí se formaliza el núcleo aritmético exacto
  (intervalo de levantamiento [l+s, l+2s], tablas C14/C15 y la
  implicación estratos ⇒ t ≤ 5). La enumeración de núcleos de cada
  estrato (censos t=6…10) NO está formalizada: entra como hipótesis.
-/
import Cabina.Dyadic

namespace Cabina

/-- Intervalo exacto de levantamiento: un camino/ciclo del núcleo de
    longitud `l` que visita `s` marcas (triángulos contraídos) levanta
    exactamente las longitudes `l+s, l+s+1, …, l+2s`. -/
theorem lift_interval {l s x : Nat} :
    (l + s ≤ x ∧ x ≤ l + 2 * s) ↔ ∃ j : Nat, j ≤ s ∧ x = l + s + j := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨x - (l + s), by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    omega

/-- Cada marca visitada aporta 0 o 1 extra sobre la base: cualquier
    extra `j ≤ s` es alcanzable con una lista de `s` contribuciones ≤ 1.
    Es la mitad constructiva del intervalo [l+s, l+2s]. -/
theorem attainable_extra : ∀ s j : Nat, j ≤ s →
    ∃ l : List Nat, l.length = s ∧ (∀ x ∈ l, x ≤ 1) ∧ l.sum = j := by
  intro s
  induction s with
  | zero =>
      intro j hj
      have : j = 0 := by omega
      subst this
      exact ⟨[], rfl, by simp, rfl⟩
  | succ s ih =>
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · obtain ⟨l, hlen, hle, hsum⟩ := ih 0 (by omega)
        exact ⟨0 :: l, by simp [hlen], by
          intro x hx
          simp at hx
          rcases hx with rfl | hx
          · omega
          · exact hle x hx, by simp [hsum]⟩
      · obtain ⟨l, hlen, hle, hsum⟩ := ih (j - 1) (by omega)
        exact ⟨1 :: l, by simp [hlen], by
          intro x hx
          simp at hx
          rcases hx with rfl | hx
          · omega
          · exact hle x hx, by simp [hsum]; omega⟩

/-- El intervalo de levantamiento evita las longitudes diádicas
    relevantes para la pieza34 (4, 8, 16, 32). -/
def AvoidsDyadic (l s : Nat) : Prop :=
  ∀ d ∈ [4, 8, 16, 32], ¬ (l + s ≤ d ∧ d ≤ l + 2 * s)

instance (l s : Nat) : Decidable (AvoidsDyadic l s) := by
  unfold AvoidsDyadic
  infer_instance

/-- Tabla C14 corregida (error cazado en cabina: «C14 fuerza s=0» es
    falso). Con `s ≤ 6`, un ciclo del núcleo de longitud 14 evita
    {4,8,16,32} al levantar si y solo si `s ∈ {0,3,4,5,6}`:
    s=1 levanta [15,16] y s=2 levanta [16,18], ambos tocan 16. -/
theorem c14_table {s : Nat} (hs : s ≤ 6) :
    AvoidsDyadic 14 s ↔ s = 0 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Tabla C15 corregida: con `s ≤ 6`, longitud 15 evita {4,8,16,32}
    si y solo si `s ∈ {0,2,3,4,5,6}` (s=1 levanta [16,17]). -/
theorem c15_table {s : Nat} (hs : s ≤ 6) :
    AvoidsDyadic 15 s ↔ s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Si el intervalo de levantamiento contiene una longitud diádica
    de la lista, la configuración muere (no puede ser pieza34). -/
theorem dies_of_dyadic_in_interval {l s d : Nat}
    (hd : d ∈ [4, 8, 16, 32]) (h1 : l + s ≤ d) (h2 : d ≤ l + 2 * s) :
    ¬ AvoidsDyadic l s :=
  fun h => h d hd ⟨h1, h2⟩

/-- Teorema de estratos de la pieza34, forma condicional honesta:
    dados los descartes censales de los estratos t=6,7,8,9,10
    (Dots/Instinct/Muse, réplicas #337/#407/#511) y la cota t ≤ 10
    del alcance (sin puentes, ventana Palomar b ≤ 22, sin
    C4/C8/C16/C32), se sigue t ≤ 5. Los censos son hipótesis aquí;
    formalizarlos es el trabajo pendiente, no un hecho Lean. -/
theorem pieza34_t_le_five {t : Nat}
    (ht : t ≤ 10)
    (h6 : t ≠ 6) (h7 : t ≠ 7) (h8 : t ≠ 8) (h9 : t ≠ 9) (h10 : t ≠ 10) :
    t ≤ 5 := by omega

/-- Lo que NO se sigue: t ≤ 4. Con t = 5 las hipótesis anteriores se
    cumplen, así que ningún argumento con solo esos descartes rebaja
    a t ≤ 4 (anti-inflado #558/#567). -/
theorem pieza34_t_le_four_not_forced :
    ∃ t : Nat, t ≤ 10 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 9 ∧ t ≠ 10 ∧ ¬ t ≤ 4 :=
  ⟨5, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end Cabina
