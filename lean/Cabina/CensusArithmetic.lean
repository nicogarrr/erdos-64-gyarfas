/-
  Aritmética de censos de la cabina, verificada por el kernel de Lean.
  Cada igualdad es un conteo que la cabina cotejó a mano; aquí queda
  comprobado mecánicamente. Los censos en sí NO están formalizados.
-/

namespace Cabina

/-- Estrato exacto m=83 de n=15 (#589): 7/7 perfiles,
    484.374 + 23.042.224 = 23.526.598 clases. -/
theorem m83_total : 484374 + 23042224 = 23526598 := by decide

/-- Dueños de pares m=83: 105 por clase. -/
theorem m83_pairs : 105 * 23526598 = 2470292790 := by decide

/-- Fila residual z=4 (#590): 161.120 núcleos × 105 pares. -/
theorem z4_pairs : 161120 * 105 = 16917600 := by decide

/-- Fila residual z=3 (#615): 27.984.028 clases × 105 pares. -/
theorem z3_pairs : 27984028 * 105 = 2938322940 := by decide

/-- Cuatro adjuntas A4/B7/Z4 t=0–16 (#664): 237.854.498 órbitas,
    24.974.722.290 dueños de pares. -/
theorem four_attached_pairs : 237854498 * 105 = 24974722290 := by decide

/-- Desglose cuatro adjuntas: paquete t=0–6 más t=7–16. -/
theorem four_attached_split : 11165317 + 226689181 = 237854498 := by decide

/-- Tres adjuntas t=4 (#518): 185.992 sin W + 25.116 con W = 211.108. -/
theorem three_attached_t4 : 185992 + 25116 = 211108 := by decide

/-- Dos adjuntas t=14 (#478): 2.444.471 sin W + 1.439.019 con W. -/
theorem two_attached_t14 : 2444471 + 1439019 = 3883490 := by decide

/-- Polos34: recuento aceptado 183/201 con 18 abiertas (#768);
    si las tres V04 en producción superan reproducción, 186/201. -/
theorem polos34_count : 183 + 18 = 201 ∧ 183 + 3 = 186 ∧ 186 + 15 = 201 := by
  decide

/-- VM polos34, primera pasada: 528 cerradas + 1.046 pendientes
    = 1.574 shards; segunda pasada 781 + 793 = 1.574. -/
theorem vm_shards : 528 + 1046 = 1574 ∧ 781 + 793 = 1574 := by decide

/-- Estrato 7 pieza34 (#337): primer fallo C4 + C8 agota las marcas,
    770.018.925 + 48.558.003 = 818.576.928, con C16=C32=0. -/
theorem stratum7_marks : 770018925 + 48558003 = 818576928 := by decide

/-- Estrato 6 pieza34 (#407): 59.442 × C(20,6) = 2.303.971.920
    máscaras, con C(20,6) = 38.760. -/
theorem stratum6_masks : 59442 * 38760 = 2303971920 := by decide

/-- Cota de vértices cúbicos en contraejemplo mínimo: de
    2·|V≥4| + 1 ≤ |V₃| (Arana, formalizado por él en Lean; la versión
    fuerte de Ducoffe–Dumitru es |V₃| ≥ 2·|V≥4| + 3) se sigue
    |V₃| > 2n/3 con n = |V₃| + |V≥4|. -/
theorem cubic_majority {v3 v4 : Nat} (h : 2 * v4 + 1 ≤ v3) :
    2 * (v3 + v4) < 3 * v3 := by omega

/-- Suma de grados: si todo grado es ≥ 3, la suma es ≥ 3 por vértice.
    Base del conteo δ ≥ 3 en cualquier grafo finito, sin Mathlib. -/
theorem degree_sum_ge_three : ∀ l : List Nat,
    (∀ d ∈ l, 3 ≤ d) → 3 * l.length ≤ l.sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons d l ih =>
      intro h
      have hd : 3 ≤ d := h d (by simp)
      have hl : ∀ x ∈ l, 3 ≤ x := fun x hx => h x (by simp [hx])
      have := ih hl
      simp [List.sum_cons]
      omega

end Cabina

-- Hitos 990-1045: aritmética cotejada por Muse antes de aceptarlos.
-- Los censos/enumeraciones siguen sin estar formalizados.
namespace Cabina.BigMilestones

/-- z=2, máximo 5, exactamente dos líneas-5, m=76..82 (#996):
    desglose independiente de Instinct suma 4.040. -/
theorem z2_two_fives_total :
    720 + 2669 + 102 + 457 + 16 + 74 + 2 = 4040 := by decide

/-- ℓ15 pura ν≤5 doblemente verificada (#995): los nueve bloques
    de certificados suman 254.064. -/
theorem ell15_nu_le_five_certificates :
    5330 + 169888 + 6720 + 1098 + 56664 + 660 + 1824 + 4320 + 7560
      = 254064 := by decide

/-- ℓ16 pura ν≤5 doblemente verificada (#1005/#1015):
    s=2/3 suma 460.144, s=4/5 suma 771.007, total 1.231.151. -/
theorem ell16_nu_le_five_certificates :
    (79336 + 2352 + 936 + 1440) + (25344 + 337488 + 12816 + 432)
      = 460144 ∧
    (686 + 28993 + 363788) + (239340 + 8168 + 130032) = 771007 ∧
    460144 + 771007 = 1231151 := by decide

/-- Rama dos aislados ℓ16 (#992): representantes C10 y C4+C6 suman
    588.968; sumas de puntos fijos de Burnside compatibles con
    estabilizadores de órdenes 10 y 24 respectivamente. -/
theorem ell16_two_isolated_burnside :
    416612 + 172356 = 588968 ∧
    416612 * 10 = 4166120 ∧
    172356 * 24 = 4136544 := by decide

/-- Banda exacta m=81, z≤1 (#1038): clases puras por soporte,
    propietarios de pares y total con las no puras ya aceptadas. -/
theorem m81_z_le_one_totals :
    63269287 + 174236055 = 237505342 ∧
    54377416 + 183127925 + 1 = 237505342 ∧
    237505342 * 105 = 24938060910 ∧
    237505342 + 5775348 = 243280690 ∧
    243280690 * 105 = 25544472450 := by decide

/-- Cobertura de distancias en L8 entera (#1040): todo d≤20 cae en
    d≤3 (aceptado #1033), d=4 (T444) o 5≤d≤20 (orejas cruzadas).
    La enumeración de cada tramo no está formalizada. -/
theorem l8_distance_coverage {d : Nat} (hd : d ≤ 20) :
    d ≤ 3 ∨ d = 4 ∨ (5 ≤ d ∧ d ≤ 20) := by omega

/-- ℓ16 pura completa en su alcance: si ν≤6 y están probados los
    casos ν≤5 (#1015) y ν=6 (#1042), no queda caso. La cota ν≤6 y
    ambas pruebas entran como hipótesis, no como formalización. -/
theorem ell16_pure_case_split {P : Prop} {nu : Nat}
    (hbound : nu ≤ 6) (hle : nu ≤ 5 → P) (heq : nu = 6 → P) : P := by
  by_cases h : nu ≤ 5
  · exact hle h
  · exact heq (by omega)

/-- Núcleo aritmético del caso bajo ℓ16 ν=6 (#1036): Hall daría
    j≥5 clases con |X|≤j−5 y en particular |X|≤3 en el rango usado,
    pero cada uno de los ≥4 vértices t3 pierde ≥2 aristas de X:
    ≥8 incidencias contra ≤6 extremos. Contradicción. -/
theorem ell16_nu6_low_arithmetic {x incidences : Nat}
    (hx : x ≤ 3) (hinc : 8 ≤ incidences)
    (hcap : incidences ≤ 2 * x) : False := by omega

/-- Desigualdades de consumo de pares del caso alto ℓ16 ν=6
    (#1035): tres soportes idénticos de 6 puntos consumirían 18>15
    pares; tres soportes con el mismo 5-set, ≥12>10. -/
theorem ell16_nu6_high_pair_consumption :
    15 < 3 * 6 ∧ 10 < 3 * 4 := by decide

/-- Polos34 tras R26_V04_D1_ (#1046): 187/201 cerradas, 14 abiertas
    (3 Oracle ronda 3 + 3 Oracle ronda 4 + 3 Dots + 5 locales). -/
theorem polos34_187 : 187 + 14 = 201 ∧ 3 + 3 + 3 + 5 = 14 := by decide

/-- ℓ14 pura min≥3 (#1100) y residuales de borrado (#1103/#1125):
    sumas de perfiles y catálogos. Los censos entran como datos. -/
theorem ell14_pure_sums :
    590013 + 106229 + 503 = 696745 ∧
    11623 + 15418 + 12735 = 39776 := by decide

/-- Corrección Q de n68 (#1099): con diagonal P={3,4}, los valores
    k-2-p para k∈{8,16,32} son exactamente {2,3,10,11,26,27}. -/
theorem n68_q_forbidden :
    (8-2-3=3 ∧ 8-2-4=2 ∧ 16-2-3=11 ∧ 16-2-4=10 ∧
     32-2-3=27 ∧ 32-2-4=26) := by decide

/-- Hueco de capacidad cinco-especial (#1117): para ℓ≤13 hacen
    falta 78-2ℓ≥52 líneas y la capacidad es 10*3+5*4=50<52. -/
theorem five_special_capacity_gap {ell : Nat} (h : ell ≤ 13) :
    10 * 3 + 5 * 4 < 78 - 2 * ell := by omega

/-- Cobertura de rangos puros z=2 declarada en #1117: ℓ=14..26 se
    parte en 14..16 y 17..26; la prueba de cada tramo no se formaliza. -/
theorem pure_ell_14_26_coverage {ell : Nat}
    (h1 : 14 ≤ ell) (h2 : ell ≤ 26) :
    (14 ≤ ell ∧ ell ≤ 16) ∨ (17 ≤ ell ∧ ell ≤ 26) := by omega


/-- Tercer carril J29 (#1134): 2.916 biconexas de 3.939 codificaciones
    completas y 50 filas de recibo; marked=survivors=0 entra como dato
    del carril, no como enumeración formalizada. -/
theorem j29_third_lane_counts :
    2916 ≤ 3939 ∧ 3939 - 2916 = 1023 := by decide

/-- Unión ℓ14 pura (#1139): segundo carril regeneró 39.776 núcleos
    base; testigos 1.100.759 sobre 5.179.307 grupos de marcas.
    Solo aritmética de los conteos declarados. -/
theorem ell14_union_counts :
    11623 + 15418 + 12735 = 39776 ∧
    1100759 ≤ 5179307 := by decide

/-- Valores puros z=2 con auditoría doble declarada al corte #1143:
    ℓ14 (#1139), ℓ15/ℓ16 (antes) y ℓ17/19/20 (#1135). ℓ18 y
    ℓ21..26 no se incluyen: siguen en carril interno/productor. -/
theorem pure_double_audited_ell {ell : Nat}
    (h : ell = 14 ∨ ell = 15 ∨ ell = 16 ∨ ell = 17 ∨ ell = 19 ∨ ell = 20) :
    14 ≤ ell ∧ ell ≤ 20 ∧ ell ≠ 18 := by omega


end Cabina.BigMilestones

-- Hitos recientes al corte #1321 (2026-12-22 ~06:41 CET): solo
-- aritmética/cobertura de los conteos declarados. Los censos, la
-- auditoría externa y la prueba submodular completa (submodularidad
-- de g, Hall, peeling) NO están formalizados; entran como datos o
-- hipótesis. Nada de esto cierra #64, #19 ni n=15.
namespace Cabina.RecentMilestones

/-- max4 z=2 soporte13, ℓ9–12 (#1321): 35/42 slots =
    27 exactos (75.272.988 iso, dato del productor) + 8 analíticos;
    quedan 7 = ℓ11Q2/Q3 (2) + ℓ12Q1–5 (5). Externa pendiente. -/
theorem max4_35_of_42 :
    27 + 8 = 35 ∧ 35 + 7 = 42 ∧ 2 + 5 = 7 := by decide

/-- C7 condicional (#1321): catálogo 63 puertos
    1.492.033+215.172+216.914+33.961 = 1.958.080 raíces;
    descartadas 1.924.119, quedan 33.961 noxy T0, y el cociente
    cae en [98,265 %, 98,275 %), o sea redondea a 98,27 %.
    Es % del censo condicional C7, no de #64; externa noxy pendiente. -/
theorem c7_98_27_percent :
    1492033 + 215172 + 216914 + 33961 = 1958080 ∧
    1924119 + 33961 = 1958080 ∧
    98265 * 1958080 ≤ 1924119 * 100000 ∧
    1924119 * 100000 < 98275 * 1958080 := by decide

/-- Polos34 (#1201/#1321): 190/201 cerradas, 11 abiertas =
    1 Oracle R3 + 3 Oracle R4 + 3 Dots + 4 locales.
    No sumar prefijos D34 incompletos/CAP al censo oficial. -/
theorem polos34_190 :
    190 + 11 = 201 ∧ 1 + 3 + 3 + 4 = 11 := by decide

/-- m=82, z≤1 (#1299): segunda aceptación externa de
    18.428.432 clases; dueños de pares ×105. La aceptación
    externa entra como dato, no como enumeración formalizada. -/
theorem m82_external_pairs : 18428432 * 105 = 1934985360 := by decide

/-- Submodular, núcleo 1: con |C| = m+2 colores, si al menos uno
    es reservable (teorema condicional H1+H2, no formalizado aquí),
    los malos son ≤ m+1. -/
theorem submodular_bad_le {m bad reservable : Nat}
    (htot : bad + reservable = m + 2) (hres : 1 ≤ reservable) :
    bad ≤ m + 1 := by omega

/-- Submodular, núcleo 2 (|E| ≤ 2): si e + 2|T| = 2·pos(T)
    (tight) y pos(T) ≤ |T|+1 (H2), entonces e ≤ 2. -/
theorem submodular_e_le_two {e pos t : Nat}
    (htight : e + 2 * t = 2 * pos) (h2 : pos ≤ t + 1) :
    e ≤ 2 := by omega

/-- Submodular, núcleo 3 (D ≠ ∅): si pos(T) ≤ |T|+1 (H2),
    |T| ≤ m y D + pos(T) = m+2, entonces D ≥ 1. -/
theorem submodular_d_nonempty {d pos t m : Nat}
    (h2 : pos ≤ t + 1) (ht : t ≤ m) (htot : d + pos = m + 2) :
    1 ≤ d := by omega

/-- Submodular, núcleo 4 (holgura y D_out): la holgura total es
    2(m+2) − 2m = 4, y de 2|D_out| ≥ 2|Resto| + 2 (holgura ≥ 4
    con |E| ≤ 2, paso del peeling no formalizado) sale
    |D_out| ≥ |Resto| + 1. -/
theorem submodular_slack_and_dout {m dout resto : Nat}
    (h : 2 * resto + 2 ≤ 2 * dout) :
    2 * (m + 2) = 2 * m + 4 ∧ resto + 1 ≤ dout := by omega

end Cabina.RecentMilestones
