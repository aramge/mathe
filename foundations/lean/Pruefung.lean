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
