# Exposé

## Arbeitstitel: Formale Beschreibung, Ausführung und Verifikation von Brettspielen in Lean 4
## Motivation / Kontext
-	Beim Entwurf komplexerer Brettspiele ist nicht immer offensichtlich, ob die Spielregeln widerspruchsfrei sind und gewünschte Eigenschaften wie Spielbarkeit, Fairness oder Deadlock-Freiheit gewährleisten.
-	Tests untersuchen ausgewählte Ausführungen und stellen daher keinen Korrektheitsbeweis dar. Formale Methoden können Eigenschaften zusichern.
-	Die Analyse mit Alloy erfolgt innerhalb festgelegter endlicher Modellgrenzen. Lean ermöglicht parametrische Aussagen und deren formalen Beweis, sofern das Modell entsprechend abstrahiert ist und bietet zugleich die Möglichkeit, eine ausführbare Implementierung zu liefern

## Problem
-	Es fehlt ein einheitlicher Ansatz, mit dem Spielregeln sowohl ausführbar beschrieben als auch formal verifiziert werden können.
-	Es ist zu untersuchen, welche strukturellen Gemeinsamkeiten unterschiedliche Brettspiele besitzen und welche Aspekte spielspezifisch modelliert werden müssen.
-	Insbesondere stellt sich die Frage, wie sich eine wiederverwendbare Architektur entwickeln lässt, die sowohl die Ausführung als auch die formale Verifikation verschiedener Spiele unterstützt.

## Ziel
-	Zwei Brettspiele unterschiedlicher Komplexität in Lean modellieren, ausführbar machen und Eigenschaften beweisen
-	Ein wiederverwendbares Framework zur Beschreibung und Verifikation unterschiedlicher Brettspiele entwickeln

## Lösungsansatz
1.	[MUSS] Spiel 1: Regeln als Lean-Strukturen, Ausführung per I/O
2.	[MUSS] Eigenschaften formulieren und beweisen
3.	[SOLL] Spiel 2: Höhere Komplexität, möglichst andere Anforderungen an das Framework
4.	[SOLL] Gemeinsamkeiten und Variabilität analysieren, Framework ableiten
5.	[KANN] Beschreibungssprache erweitern und in Lean Einbetten: Entwicklung einer domänenspezifischen Beschreibungsschnittstelle (z. B. einer Embedded DSL in Lean 4) und Erweiterung der Toolchain.

Die Aufteilung / Details werden iterativ re-evaluiert und eventuell angepasst.

# Anpassungslog
- 3 Spiele, TicTacToe als einfacheres Einstiegsspiel, Mühle und Mensch Ärgere Dich Nicht zusätzlich