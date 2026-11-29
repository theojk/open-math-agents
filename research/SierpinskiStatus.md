# Sierpińskis 5/n-formodning – status 29. november 2026

Målet er å bevise den opprinnelige formodningen i Lean eller å finne et Lean-verifisert moteksempel. H2 og hovedformodningen er fortsatt åpne. Prosjektmappen er `C:\math\sierpinski-h2` og Git-grenen er `math/sierpinski-h2` i `theojk/open-math-agents`.

## Etter gjenopptakelsen 29. november

For et primtall $p=1+278460t$ finnes en oppsplitting av $5/p$ i tre positive enhetsbrøker når $t$ har høyst to **forskjellige** primfaktorer. Eksponentene kan være vilkårlig store. cc2 har verifisert alle 801 restklasseidentiteter i Lean og vist at $19^a23^b$ unngår de tre restklassene i tabellen for $d=437$. [Tabellbeviset](SierpinskiFactorPairCover.lean), [potensene av 19 og 23](SierpinskiFactorPairOrbit.lean) og [setningen for høyst to primfaktorer](SierpinskiTwoPrimeIndexCover.lean).

Lean har også bekreftet at både H2 og hovedformodningen følger dersom vi løser de gjenværende tilfellene der $t$ har **minst tre forskjellige primfaktorer**. De tidligere vilkårene om faktorpar og de tolv kvotientene gjelder fortsatt. [De formelle ekvivalensene for H2 og hovedformodningen](SierpinskiThreePrimeIndexReduction.lean).

For $p=1+278460\cdot437R$ med $R$ prim eller $\gcd(R,106581090)=1$ har cc1 utvidet tabellen med 67 identiteter. Det gir oppsplitting i alle tilfeller unntatt muligens $R\equiv24120889$ eller $77368699\pmod{106581090}$. Heltallskontrollen kan gjentas med `python research/sierpinski_check_437.py`. Disse 67 radene gjenstår å formalisere i Lean. [Bevisdata og eksakte vilkår](Sierpinski437Reduction.md).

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
2. Formaliser cc1s to nye tabelltrinn for $d=437$, og inkluder tilfellene $R=29$ og $R=37$.
3. Undersøk de to gjenværende klassene for primtall $R$, og søk en metode som også omfatter indekser med vilkårlig mange forskjellige primfaktorer.

Ved gjenopptakelse gjelder [prosjektets arbeidsdeling](../AGENTS.md).
