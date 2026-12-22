/-
  Erdős #64 — lema de los ocho cierres (Astra Ultra #561, auditado
  #564/#566) y refuerzo bipartito (Dots #585, réplica Muse #587,
  aceptación Instinct #593: triple vía).

  Alcance honesto: se formaliza la lógica de máscaras y la aritmética
  de espectros. La reducción geométrica (cerrar una orilla por un
  centro, conservar/contraer radios, δ ≥ 3 y orden menor) NO está
  formalizada: entra como hipótesis del enunciado condicional.
-/
import Cabina.Dyadic

namespace Cabina

/-- Una máscara de cierre: qué radios se conservan (1) o contraen (0)
    en los tres puertos. Hay exactamente 8. -/
abbrev Mask := Bool × Bool × Bool

theorem masks_eight :
    (∀ m : Mask, m = (false, false, false) ∨ m = (false, false, true) ∨
      m = (false, true, false) ∨ m = (false, true, true) ∨
      m = (true, false, false) ∨ m = (true, false, true) ∨
      m = (true, true, false) ∨ m = (true, true, true)) := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp

/-- Contribución de un puerto según la máscara: 1 si se conserva, 0 si
    se contrae. -/
def contrib (b : Bool) : Nat := if b then 1 else 0

theorem contrib_le_one (b : Bool) : contrib b ≤ 1 := by
  cases b <;> simp [contrib]

/-- Aritmética del testigo: si `p + tᵢ + tⱼ` es diádico con
    `tᵢ, tⱼ ∈ {0,1}`, entonces `p` dista como mucho 2 de esa
    longitud diádica. Es el filtro de espectros del lema. -/
theorem witness_near_dyadic {p d : Nat} {ti tj : Bool}
    (h : p + contrib ti + contrib tj = d) :
    d ≤ p + 2 ∧ p ≤ d := by
  have h1 := contrib_le_one ti
  have h2 := contrib_le_one tj
  omega

/-- Forma condicional del lema de los ocho cierres: SI la reducción
    geométrica entrega, para cada máscara, un camino entre los puertos
    i,j de longitud p con p + tᵢ + tⱼ diádico (evitando k si tₖ = 0,
    condición que aquí se deja en la hipótesis), ENTONCES en particular
    la máscara (0,0,0) da un camino diádico puro entre i y j, y la
    máscara (1,1,1) da p + 2 diádico. El filtro no fuerza que el corte
    de tres aristas exista: eso sigue abierto. -/
theorem eight_closures_projection
    (witness : Mask → Nat)
    (h : ∀ m : Mask, IsDyadic (witness m + contrib m.1 + contrib m.2.1)) :
    IsDyadic (witness (false, false, false)) ∧
    IsDyadic (witness (true, true, true) + 2) := by
  constructor
  · have := h (false, false, false)
    simpa [contrib] using this
  · have := h (true, true, true)
    simpa [contrib] using this

/-- Refuerzo bipartito, núcleo aritmético: suprimir los tres puertos
    levanta un ciclo interno de longitud N+2 con exactamente dos
    puertos; si N+2 evita {4,8,16,32} en el sentido de la lista y
    N ≤ 30, entonces N+2 ∈ [17,31] ∪ [5,7] ∪ [9,15] ∪ [1,3]:
    en particular el caso grande cae en el hueco 17–31. -/
theorem bipartite_lift_gap {N : Nat} (hN : 15 ≤ N) (hN2 : N ≤ 29) :
    ¬ IsDyadic (N + 2) :=
  not_dyadic_of_between (by omega) (by omega)

end Cabina
