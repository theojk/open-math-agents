# Sierpińskis 5/n-formodning – status 29. november 2026

Målet er å bevise den opprinnelige formodningen i Lean eller å finne et Lean-verifisert moteksempel. H2 og hovedformodningen er fortsatt åpne. Prosjektmappen er `C:\math\sierpinski-h2` og Git-grenen er `math/sierpinski-h2` i `theojk/open-math-agents`.

## Etter gjenopptakelsen 29. november

Lean har bevist at for et primtall $p=1+278460t$ er $5/p$ summen av tre positive enhetsbrøker når $t$ har høyst tre primfaktorer regnet med gjentakelser. Det omfatter alle produkter $t=abc$ av tre primtall. Sammen med resultatet for høyst to forskjellige primfaktorer betyr dette at en gjenværende indeks må ha **minst fire primfaktorer totalt, hvorav minst tre er forskjellige**. Lean har kontrollert denne reduksjonen både for H2 og for hovedformodningen med `--trust=0`. De to setningene bruker bare `propext`, `Classical.choice` og `Quot.sound`. [Delbeviset og de to ekvivalensene](SierpinskiFourFactorReduction.lean).

For et primtall $p=1+278460t$ finnes en oppsplitting av $5/p$ i tre positive enhetsbrøker når $t$ har høyst to **forskjellige** primfaktorer. Eksponentene kan være vilkårlig store. cc2 har verifisert alle 801 restklasseidentiteter i Lean og vist at $19^a23^b$ unngår de tre restklassene i tabellen for $d=437$. [Tabellbeviset](SierpinskiFactorPairCover.lean), [potensene av 19 og 23](SierpinskiFactorPairOrbit.lean) og [setningen for høyst to primfaktorer](SierpinskiTwoPrimeIndexCover.lean).

Lean har også bekreftet at både H2 og hovedformodningen følger dersom vi løser de gjenværende tilfellene der $t$ har **minst tre forskjellige primfaktorer**. De tidligere vilkårene om faktorpar og de tolv kvotientene gjelder fortsatt. [De formelle ekvivalensene for H2 og hovedformodningen](SierpinskiThreePrimeIndexReduction.lean).

For et primtall $p=1+278460\cdot437R$ finnes oppsplittingen når $R$ er et primtall eller $\gcd(R,106581090)=1$. De første 67 identitetene etterlot to restklasser. Fire nye identiteter dekker begge. Lean har kontrollert de to trinnene, også tilfellene $R=29$ og $R=37$ der $p$ er sammensatt. [Reduksjonen til to klasser](Sierpinski437Reduction.lean) og [beviset for begge klassene](Sierpinski437Terminal.lean).

For et mulig moteksempel må $t$ være delelig med alle tre primtallene i minst én av 31 bestemte tripler. cc1 fant dem ved å kontrollere de 872 identitetene mot alle delmengder av $\{2,3,5,7,11,19,23,29,37,43\}$. Én følge er at alle $t$ med $\gcd(t,1009470)=30$ gir en oppsplitting når $p$ er primtall, uansett hvor mange andre primfaktorer $t$ har. Heltallskontrollen for denne familien dekker 19 278 restklasser. Reduksjonen til de 31 triplene er foreløpig kontrollert i Python. [Listene og utledningen](SierpinskiPairSupport.md) og [kontrollprogrammet](sierpinski_check_pair_support.py).

Claude på cc3 har utledet et kriterium for Type I-løsninger når en faktor $R$ i $p-1$ deler parameteren $r$. Kriteriet og et talleksempel er dokumentert som et separat bevis på papir. [Utledningen](SierpinskiTypeIRDividesR.md).

## Utgangspunktet ved pausen 28. november

Skriv et gjenværende primtall som $p=1+278460t$. Vi skal finne positive heltall $x,y,z$ slik at $5/p=1/x+1/y+1/z$.

- Alle primtallsindekser og alle $t$ med $\gcd(t,43890)=1$ har en oppsplitting. [Beviset for disse indeksene](SierpinskiPrimeIndexCover.lean).
- Hvis $t=qr$ der $q,r$ er primtall, finnes oppsplittingen også når $q=r$. Lean kontrollerte 207 polynomidentiteter for restklasser og 31 eksplisitte løsninger for små indekser. [Beviset for to primfaktorer](SierpinskiSemiprimeIndexCover.lean).
- Hvis $t=q^e$ der $q$ er et primtall, gjelder resultatet for enhver naturlig eksponent $e$. En gjenværende indeks må ha formen $t=qrw$ med $w>1$. Paret $q,r$ består enten av to forskjellige primtall fra $\{2,3,5,7,11,19\}$ eller av $19$ og $23$. Faktoren $w$ kan være delelig med $q$ eller $r$. [De 16 faktorparene og beviset for primtallspotenser](SierpinskiIndexFactorSupport.lean).

Lean har også kontrollert at både hovedformodningen og H2 er ekvivalente med sine gjenværende tilfeller blant disse faktorparene. Navnene på setningene er `universal_iff_factored_index` og `h2_iff_factored_index`. Kontrollen på cc2 brukte `--trust=0` og rapporterte bare `propext`, `Classical.choice` og `Quot.sound`. [Koblingen til hovedformodningen og H2](SierpinskiFactoredIndexReduction.lean).

## Tabellene som forelå ved pausen

For hvert av de 16 parene har vi undersøkt $p=1+278460dR$, der $d=qr$. [Data for alle faktorparene](sierpinski_factor_pair_candidates.json) inneholder 801 polynomidentiteter og de små unntakstilfellene. [Kontrollprogrammet](sierpinski_check_factor_pairs.py) kontrollerer identitetene koeffisient for koeffisient og sjekker restklassene med heltallsaritmetikk.

For 15 av de 16 parene dekker tabellen alle tilfeller der $R$ er innbyrdes primisk med modulen i parets siste trinn. Tabellen dekker også alle primtall $R$ for disse 15 parene. For $d=437=19\cdot23$ gjenstår $R\equiv39139,83029,89959\pmod{99330}$ under samme forutsetninger. Kontrollprogrammet sjekker denne restlisten eksplisitt.

## Neste økt

1. Kjør `python research/sierpinski_check_factor_pairs.py` fra prosjektroten. Forvent 801 identiteter, 16 par og SHA-256 `e338c37d6bd05749bc0efd7d42f464e50cc2ebec0407e6188eade8adf0c8898c`.
2. Kjør `python research/sierpinski_check_437.py`, `python research/sierpinski_check_437_extension.py` og `python research/sierpinski_check_pair_support.py` for å gjenta heltallskontrollene.
3. Undersøk divisorer som avhenger av det aktuelle tallet når $t=42n$. Claude prøvde de faste valgene $k=4$ og $k=5$ og kom tilbake til kriterier som prosjektet allerede bruker. En endelig tabell med nevnere som er faste rasjonale funksjoner av $n$, vil alltid etterlate en hel restklasse med uendelig mange primtall $p$. Dette gjelder for alle de 31 trippelproduktene. Argumentet er skrevet ut på papir. [Beviset for begrensningen ved endelige tabeller](SierpinskiZeroResidueObstruction.md).

Ved gjenopptakelse gjelder [prosjektets arbeidsdeling](../AGENTS.md).
