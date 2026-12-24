/- Prüfung: Auf welchen Axiomen ruht jeder Satz? Erlaubt sind nur die drei Standardaxiome
   von Lean (propext, Quot.sound, Classical.choice); `sorryAx` darf nie auftauchen. -/
import Kern

open Kern

-- Block 1, Abschnitt 0: Rechengesetze (aus dem Lean-Kern)
#print axioms vertauschung
#print axioms verbindung
#print axioms verteilung
#print axioms null_und_eins
#print axioms minus_nat

#print axioms wert_ziffern
#print axioms ziffern_ziffern
#print axioms ziffern_normiert
#print axioms ziffern_wert
#print axioms wert_null_anhaengen
#print axioms wert_fuehrende_null
#print axioms wert_addiere
#print axioms addiere_ziffern
#print axioms schriftlich_plus
#print axioms einmal_leihen_reicht
#print axioms wert_subtrahiere
#print axioms subtrahiere_ziffern
#print axioms schriftlich_minus
#print axioms wert_malZiffer
#print axioms malZiffer_ziffern
#print axioms wert_multipliziere
#print axioms multipliziere_ziffern
#print axioms schriftlich_mal
#print axioms division_mit_rest
#print axioms division_eindeutig
#print axioms teile_richtig
#print axioms ziffer_des_quotienten
#print axioms tabelle_ablesen
#print axioms teile_ziffern
#print axioms schriftlich_geteilt

-- Beispiele (Einer zuerst, außer bei der Division)
#eval addiere 0 [8, 7, 4] [6, 5, 3]        -- [4, 3, 8]: 478 + 356 = 834
#eval subtrahiere 0 [4, 3, 8] [7, 5, 3]    -- [7, 7, 4]: 834 − 357 = 477
#eval subtrahiere 0 [0, 0, 0, 1] [1]       -- [9, 9, 9, 0]: 1000 − 1 = 0999 = 999
#eval multipliziere [8, 7, 4] [6, 3]       -- [8, 0, 2, 7, 1]: 478 · 36 = 17208
#eval teile 7 0 [8, 5, 7, 4]               -- ([1, 2, 2, 4], 6): 8574 = 7 · 1224 + 6

-- Block 2: Ganze Zahlen
#print axioms vertauschung_ganz
#print axioms verbindung_ganz
#print axioms verteilung_ganz
#print axioms gegenzahl_plus
#print axioms null_und_eins_ganz
#print axioms ganz_oder_gegenzahl
#print axioms einbettung
#print axioms vorgaenger
#print axioms gegenzahl
#print axioms minus_ist_plus_gegenzahl
#print axioms kleiner_minus_groesser
#print axioms schriftlich_minus_ganz
#print axioms plus_mit_vorzeichen
#print axioms minus_mal_plus
#print axioms plus_mal_minus
#print axioms minus_mal_minus
#print axioms schriftlich_mal_ganz
#print axioms links_der_null
#print axioms spiegeln

#eval (357 : Int) - 834                                        -- -477
#eval -(wert (subtrahiere 0 (ziffern 834) (ziffern 357)) : Int)  -- -477, nach Satz 8.3
#eval (-478 : Int) * -36                                       -- 17208

-- Block 3: Dezimalzahlen
open Kern.Dez in
section
#print axioms nullen_anhaengen
#print axioms gleich_verlaesslich
#print axioms angleichen
#print axioms ganz_ist_dezimal
#print axioms vergleich_gleiche_stellen
#print axioms vergleich_angleichen
#print axioms mehr_stellen_nicht_groesser
#print axioms komma_unter_komma
#print axioms plus_schreibweise
#print axioms plus_gesetze
#print axioms mal_schreibweise
#print axioms mal_gesetze
#print axioms mal_zehn
#print axioms mal_nicht_immer_groesser
#print axioms teilen_komma_verschieben
#print axioms drittel_keine_dezimalzahl

#eval Dez.plus ⟨35, 1⟩ ⟨125, 2⟩     -- { z := 475, k := 2 }: 3,5 + 1,25 = 4,75
#eval Dez.minus ⟨35, 1⟩ ⟨125, 2⟩    -- { z := 225, k := 2 }: 3,5 − 1,25 = 2,25
#eval Dez.mal ⟨5, 1⟩ ⟨12, 1⟩        -- { z := 60, k := 2 }: 0,5 · 1,2 = 0,60
end
