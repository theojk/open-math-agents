# Sierpińskis 5/n-formodning – status 9. desember 2026

Målet er å bevise den opprinnelige formodningen i Lean eller å finne et Lean-verifisert moteksempel. H2 og hovedformodningen er fortsatt åpne. Prosjektmappen er `C:\math\sierpinski-h2` og Git-grenen er `math/sierpinski-h2` i `theojk/open-math-agents`.

## Resultater 9. desember

For $p=1+278460\cdot1863037453200\,j$ har vi kontrollert at **hvert primtall ved $1\le j\le10^9$** gir en oppsplitting. Følgen unngår alle de 927 tidligere tabellradene. Silen dekker 999 999 503 indekser med delere opptil tre millioner. For hver slik indeks er $p$ sammensatt eller et av to Lean-beviste delerkriterier gir en oppsplitting. For de siste 497 indeksene fant vi tre positive nevnere og kontrollerte brøksummen direkte. Acer gjentok hele intervallet med eksakt aritmetikk i Python og kontrollerte at hver silrad var gyldig. cc1 kjørte en separat kontroll av hvilke restvilkår som falt bort. Ved $j=707245094$ er $p=366905606527887798138768001$ et sertifisert H2-primtall som består elleve av tolv kvotienttester og alle tre vilkår ved forskyvning 29. Her gir $H=5$ en oppsplitting. [Milliardkontrollen](sierpinski_check_zero_index_decompositions.py), [primtallssertifikat og utledning](SierpinskiZeroIndexScreen.md), [kvotientkriteriet](SierpinskiTwelveQuotients.lean) og [kriteriet ved forskyvning 29](SierpinskiOffset29Residual.lean).

Vi prøver oppsplittinger med nevnere $(prs,Hr,Hs)$. Lean har bekreftet at $4\mid H$ utelukker slike oppsplittinger for H2-primtall. For hver annen fast positiv $H$ går andelen opprinnelige H2-primtall som får en oppsplitting på denne måten, mot én. Dette gjelder også innenfor hver fast restklasse som inneholder et H2-primtall innbyrdes primisk med modulen. Flere forhåndsvalgte tillatte $H$ virker samtidig for en andel som går mot én. For eksempel virker $H=3$ ved $p=7239961$, mens den svikter ved $p=5847661$. Tetthetsresultatene bygger på skriftlige silbevis gjennomgått av cc1 og Acer. [Paritet i Lean](SierpinskiTypeINormParity.lean), [klassifikasjon og eksempler](SierpinskiAdmissibleScales.md) og [tetthet ved fast skala](SierpinskiFixedScaleDensity.md).

For primtall $p\equiv1\pmod{20}$ gir et skriftlig bevis en sterkere grense når vi kan velge mellom flere oddetall $H$. Antallet $p\le X$ som mangler en slik oppsplitting med $H\le(\log p)^{1/3}$, er $O\!\left(X\exp(- (\log\log X)^2/300)\right)$. Terskelen for estimatet er ikke tallfestet. Å behandle hvert enkelt gjenværende primtall er fortsatt nødvendig for å bevise H2. [Bevis for unntaksestimatet](SierpinskiManyScaleExceptions.md).

Begge delene av primtallsnormalformen kan begrenses til vitner med kvadratfri minstevekt $w$. Lean har kontrollert at sammenfallende faktorer kan flyttes inn i produktet og at minstevekten er kvadratfri. Det skriftlige beviset viser i tillegg at alle positive delere av $w$ har ulike rester modulo $k$, så antallet delere er høyst $\varphi(k)$. Det bestemmer også minstevekten ved $k=4,9,14$. [Lean-delbeviset](SierpinskiMinimalWeight.lean) og [beviset for delerne](SierpinskiMinimalWeights.md).

For $p=1701715964037743253601$ gir $H=110$ tre positive nevnere. Indeksen $t=6111168440845160$ ligger i restklasse 1610 modulo 24150. Primtallet består de tre vilkårene i `FurtherResidual` og ligger utenfor de 872 tabellradene, de 55 tilleggsradene og den tidligere metoden med $H=2$. Fem av de tolv kvotientene består nøytralitetstesten. Blant de øvrige gir divisoren $221957$ av $(9p+1)/10$ en løsning ved forskyvning ni. Med fast $U=243890349$ har vi en formel for hvert tall i en aritmetisk følge gjennom dette primtallet. Hele følgen ligger i restklasse 1610 og unngår begge radtabellene. Lean 4.33.1 verifiserte brøkoppsplittingen for hele følgen mot den offisielle definisjonen med `--trust=0` og standardaksiomene. Et separat skriftlig silbevis viser at følgen inneholder uendelig mange opprinnelige H2-primtall. [Følgen i Lean](SierpinskiPell1610Progression.lean), [eksakte sertifikater](sierpinski_check_square_pell_1610.py) og [primtallsbeviset](SierpinskiSquarePell1610.md).

H2 og hovedformodningen er fortsatt åpne. LeftToSolve publiserte en ny todeling av H2 den 8. desember. I begge delene er $p\equiv1\pmod7$. Den første behandler $p\equiv1\pmod{13}$ og den andre $p\not\equiv1\pmod{13}$. Vår tidligere tabell med elleve brøkidentiteter dekker den andre delen. cc1 kontrollerte likheten av polynomkoeffisientene og at alle nevnerne er positive. Løsningen besto prosjektets filkontroll på Acer. På cc2 bygde vi først den nøyaktige foreldrereduksjonen fra 8. desember og deretter vår selvstendige bevisfil med `--trust=0`. Lean godkjente `OMA.solution`. En separat aksiomkontroll fant `propext`, `Classical.choice` og `Quot.sound`. En annen bidragsyter har allerede sendt inn et bevis for samme deloppgave. [Vår bevisfil](../proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H2.lean) og [den åpne innsendelsen](https://github.com/lefttosolve2/open-math-agents/pull/226846).

For hele progresjonen $p=1+278460t$ har vi kontrollert ni nye brøkidentiteter med eksakt heltallsaritmetikk på cc1 og Acer. To av dem gjelder $t\equiv23,30\pmod{35}$. De reduserer de 82 mulige klassene modulo 4830 til **64**. Ved også å bruke fire klasser modulo 25 står **260 av 24150** klasser igjen. Lean har verifisert at den opprinnelige H2-påstanden er ekvivalent med å bevise oppsplittingen for de 260 restklassene under de tidligere sidevilkårene. Kjernekontrollen på cc2 med Lean 4.33.1 og `--trust=0` bekreftet både ekvivalensen og at hvert mulig moteksempel må ha indeks i mengden. Aksiomrapporten inneholder bare `propext`, `Classical.choice` og `Quot.sound`. [H2-ekvivalensen](SierpinskiIndex24150Reduction.lean) og [mengden med 260 rester](SierpinskiIndex24150.lean). [Utledning](SierpinskiGlobal4830.md) og [kontrollprogram](sierpinski_check_global4830.py).

Når $p\equiv6\pmod{23}$, har Lean bevist at 11 deler indeksen $t$ for ethvert primtall $p=1+278460t$ som mangler en oppsplitting. Setningen gjelder både odde og jevne indekser. Vi kontrollerte den mot prosjektets opprinnelige definisjon av oppsplitting med `--trust=0`. [Formell setning](SierpinskiIndexElevenDecomposition.lean). For partallsindeks har Lean også verifisert at $t\bmod899149350$ må være 128507412, 149417862, 407553762 eller 428464212. Det gir $1254\mid t$ og bare to muligheter modulo 6201030, nemlig 593142 og 4486812. Ytterligere brøkidentiteter reduserer antallet mulige partallsrester fra 4 922 280 til 1 425 600 i den samme perioden på 6 404 191 245 375 000. Denne siste tellingen er gjentatt med eksakt heltallsaritmetikk på Acer. [Fire klasser i Lean](SierpinskiEvenFour.lean) og [heltallskontrollen](sierpinski_check_even_branch.py). [Lean-beviset](SierpinskiIndexEleven.lean) og [utledningen modulo 43](SierpinskiGlobal4830.md#refinement-modulo-43-and-for-even-indices).

Når $A=(p+4)/5=a^2b$ og $9a+8$ deler $ab+1$, gir tre eksplisitte nevnere en oppsplitting. Lean har verifisert den generelle brøkidentiteten og normalformen for et 30-sifret eksempel. En separat rekursiv primtallskontroll bekrefter at eksemplet ligger i H2. Alle de 872 tidligere radene overser dette tallet. [Faktoridentiteten i Lean](SierpinskiZeroSquareFactors.lean). Tallet oppfyller et tidligere oppsplittingskriterium ved forskyvning ni. For hver positiv indeksmodul $L$ har vi nå et skriftlig bevis for at det finnes uendelig mange H2-primtall med $L\mid t$ som denne formelen dekker. cc1 utledet resultatet ved en halvdimensjonal sil. Vi kontrollerte den nedre silgrensen, den øvre grensen for de to store primfaktorene og kongruensene. Sammen med hindringen i nullklassen viser det at enhver endelig liste med faste rasjonale formler overser uendelig mange faktiske H2-primtall. Dette argumentet er gjennomgått i prosjektet og ligger som et matematisk notat. [Bevis og eksempel](SierpinskiZeroSquareFactors.md) og [primtallssertifikater](sierpinski_check_zero_square_factors.py).

Arbeidet 9. desember ligger på `math/dec09-coordination` i `C:\math\sierpinski-dec09`. Claude arbeider separat. Eierens siste beskjed setter stoppgrensen til 97 prosent brukt ukekvote, med 3 prosent igjen. agy og ag1 er satt på pause.

For begge pariteter i grenen $p\equiv6\pmod{23}$ kan vi skrive indeksen til et mulig moteksempel som $t=12+75m$. Lean har verifisert at $m\bmod37$ da må være én av åtte rester, nemlig 9, 15, 16, 21, 22, 25, 29 eller 36. De 28 brøkidentitetene i Lean-filen stemmer med den separate koeffisientkontrollen på Acer. [Beviset modulo 37](SierpinskiCofactor37.lean).

## Oddetallsgrenen 2. desember

Vi undersøkte primtall $p=1+278460t$ med oddetall $t$ og $p\equiv6\pmod{23}$. Tidligere sto tre restklasser for $t$ åpne modulo 899149350. Nå gir en eksplisitt formel en oppsplitting av $5/p$ som summen av tre positive stambrøker for **hele klassen 606203037**. To andre formler reduserer de to øvrige klassene til seks rester modulo 7193194800. [Brøkidentitetene](SierpinskiOddThreePositive.lean).

Fem ytterligere identiteter innebærer at et moteksempel i denne grenen også må ha $t\bmod7\in\{0,6\}$. På den felles modulen 50352363600 gir det **12 mulige underklasser av de opprinnelige 168**. Lean kontrollerte setningen for den offisielle definisjonen av oppsplitting med `--trust=0` på cc2. Setningen bruker aksiomene `propext`, `Classical.choice` og `Quot.sound`. Den separate heltallskontrollen teller klassene på den felles modulen. [Lean-setningen](SierpinskiOddBranchReduction.lean), [identitetene modulo 7, 14 og 805](SierpinskiOddSeven.lean) og [heltallskontrollen](sierpinski_check_cofactor_support.py).

Et konkret sted å fortsette er $t=2655427137+50352363600u$ for $u\geq0$. Her trenger vi en oppsplitting som gjelder for alle primtall $p=1+278460t$ i klassen, eller et argument som reduserer klassen videre. [Utledning og gjenværende klasser](SierpinskiPairSupport.md#five-further-identities-on-the-odd-branch).

## Gjenopptakelse 2. desember

For et primtall $p=1+278460t$ som mangler en oppsplitting, må $t$ ha en av de følgende tolv restene modulo 345.

```text
0, 20, 23, 87, 115, 135, 138, 207, 230, 250, 253, 342
```

Lean har bevist både at et mulig moteksempel må ligge i disse klassene, og at det er nok å bevise H2 der, med de tidligere vilkårene om kofaktoren, kvotientene og primfaktorene. Begge setningene ble kontrollert med `--trust=0` og bruker bare `propext`, `Classical.choice` og `Quot.sound`. Definisjonen av H2 i prosjektet har samme Git-innhold som på LeftToSolves hovedgren 2. desember. [Det formelle beviset](SierpinskiIndex345Reduction.lean) og [oppgaven hos LeftToSolve](https://lefttosolve.com/p/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2).

Restklassene gjelder hele progresjonen. Modulo 23 og 115 gir 26 polynomidentiteter først 24 mulige rester modulo 345 når $p$ er primtall. Lean har tidligere vist at minst ett av 38 bestemte produkter av tre primtall må dele $t$. Det gir 295 kombinasjoner av rest og kjent divisor. Seksten brøkidentiteter utelukker samtlige kombinasjoner i ytterligere tolv restklasser. Hver av de tolv gjenværende restene er delelig med 3, 5 eller 23. Beregningen og koeffisientene er kontrollert med Python både på cc1 og på AcerWin. Lean har nå også kontrollert [de 26 identitetene modulo 23 og 115](SierpinskiIndex115.lean) og [overgangen fra de 38 triplene til de tolv restene](SierpinskiIndex345.lean) med `--trust=0`. Begge delbevisene bruker bare `propext` og `Quot.sound`. [Utledning](SierpinskiPairSupport.md#global-restriction-modulo-345) og [kontrollprogram](sierpinski_check_global345.py).

Når også betingelsene modulo 19 og 29 tas med, går listen over minimale primtallstripler fra 31 til 29. Den separate kontrollen gir 689 mulige eksakte delmengder av de ti undersøkte primtallene, med én kontrollert restrepresentant for hver. [Beregning](sierpinski_check_joint_support.py) og [restrepresentanter](sierpinski_joint_support_witnesses.tsv).

De eldre Lean-resultatene for $25\mid p+4$ gjelder i tre av de tolv klassene. Når disse betingelsene tas med, faller antallet mulige primfaktormønstre fra 689 til 645. De 26 minimale mønstrene består av 25 tripler og gruppen $\{3,11,19,29\}$. I klassen $t\equiv342\pmod{345}$ faller antallet fra 86 til 34. Alle tolv restklassene inneholder fortsatt tall som passerer de undersøkte testene. [Utledning og tabell](SierpinskiPairSupport.md#cofactor-five-intersection) og [kontrollprogram](sierpinski_check_cofactor_support.py).

Lean har i tillegg bevist at ethvert primtall $p=1+278460t$ med $\gcd(t,1009470)=30$ gir en oppsplitting av $5/p$. Dette gjelder uansett hvor mange andre primfaktorer $t$ har. De 55 sertifikatradene samsvarer med den opprinnelige tabellen. En ny kjøring av den offisielle setningen på cc2 fullførte med `--trust=0` og aksiomene `propext`, `Classical.choice` og `Quot.sound`. [Den offisielle setningen](SierpinskiRefinedSupport30.lean) og [de 55 radene](SierpinskiRefinedSupport30Light.lean).

## Gjenopptakelse 1. desember

For et mulig moteksempel i den reduserte progresjonen $p=1+278460t$ har Lean bevist $p\bmod19\in\{1,2,7,10,11\}$. To kvotienttester utelukker 4 og 5, og to eksplisitte brøkidentiteter utelukker 8 og 12 fra den tidligere listen på ni. Lean bekreftet også et positivt brøksertifikat for alle $t\equiv12\pmod{23}$. Det formelle beviset på cc2 fullførte med `--trust=0` på commit `b55eb11`. Begge setningene bruker bare `propext`, `Classical.choice` og `Quot.sound`. [Beviset for de fem restklassene](SierpinskiFiveResidues.lean).

For et primtall $p=1+278460t$ holder det nå å undersøke $p\equiv1,4,6\pmod{23}$. For hver av de andre 19 restene blant $1,\ldots,22$ oppgir tabellen en brøkidentitet. Divisibilitetskravene er bevart når $p$ økes med $23\cdot278460$. Primtallet 23 ligger utenfor den opprinnelige progresjonen. cc1 har kontrollert nevnerne og brøklikningene med heltallsaritmetikk. For kvadratfamilien $p=1+5u^2$ følger det at $u\equiv0,1,-1\pmod{23}$ i et mulig moteksempel. Av de 23 verdiene av $u$ gir ingen $5u^2+1\equiv4$, og bare $u=\pm1$ gir rest 6. [Restklassetabellen og kontrollprogrammet](sierpinski_check_prime_factor_cover.py).

For primtall av formen $p=5v^4+1$ i den samme progresjonen må $v$ være delelig med **4 056 234** dersom $5/p$ mangler en oppsplitting. Grunnvilkåret gir $9282\mid v$. Fem formler med første nevner $v^4+4$ og de tidligere testene gir $19\mid v$. Restklassene modulo 23 og to ekstra identiteter modulo 115 gir $23\mid v$. Claude utledet formlene, og cc1 kontrollerte identitetene og restklassene. [Beviset](SierpinskiQuadraticNormBranch.md) og [den uavhengige heltallskontrollen](sierpinski_check_quartic_norm.py).

For hver av de to gjenværende klassene i $t=42n$ gir $23^2\mid(p+19)/20$ og $37\mid(p+19)/20$ to familier med eksplisitte nevnere. De dekker til sammen 59 av 851 underklasser i hver. [Tabell med underklasser og formler](SierpinskiCRT42.md#two-further-lifts-at-gap-19).

Ved neste gjenopptakelse ligger det første Lean-lemmaet for reduksjonen fra 38 til 31 tripler på den lokale grenen `pause/cc2-refined-support`, commit `bdc569c`. cc2 kontrollerte `ProjectedRow.hit` med `--trust=0` etter en rettelse av likhetstypen. Neste trinn er å koble de projiserte restklassene til de faktiske bevisradene for $\gcd(t,1009470)=30$.

For denne økten er stoppgrensen 39 % brukt av samlet Codex-ukekvote. Claude på cc3 kan brukes fritt innen prosjektet, og agy på ag1 kan bruke inntil to femtimerskvoter. Første agy-forsøk ble startet 1. desember.

## Etter gjenopptakelsen 29. november

Lean har redusert både H2 og hovedformodningen til primtall av formen $p=1+278460t$ der $t$ er delelig med produktet av minst én av **38 oppførte tripler av primtall**. For eksempel står $(2,3,7)$ på listen, slik at denne grenen gjelder multipler av 42. Kravet om minst fire primfaktorer med gjentakelser og vilkårene på de tolv kvotientene gjelder samtidig. Lean kontrollerte alle 1 024 delmengder av de ti aktuelle primtallene. Begge ekvivalensene ble kontrollert med `--trust=0` og bruker bare `propext`, `Classical.choice` og `Quot.sound`. [De 38 triplene](SierpinskiPairSupportArithmetic.lean) og [ekvivalensene for H2 og hovedformodningen](SierpinskiPairSupportReduction.lean).

Lean har bevist at for et primtall $p=1+278460t$ er $5/p$ summen av tre positive enhetsbrøker når $t$ har høyst tre primfaktorer regnet med gjentakelser. Det omfatter alle produkter $t=abc$ av tre primtall. Sammen med resultatet for høyst to forskjellige primfaktorer betyr dette at en gjenværende indeks må ha **minst fire primfaktorer totalt, hvorav minst tre er forskjellige**. Lean har kontrollert denne reduksjonen både for H2 og for hovedformodningen med `--trust=0`. De to setningene bruker bare `propext`, `Classical.choice` og `Quot.sound`. [Delbeviset og de to ekvivalensene](SierpinskiFourFactorReduction.lean).

For et primtall $p=1+278460t$ finnes en oppsplitting av $5/p$ i tre positive enhetsbrøker når $t$ har høyst to **forskjellige** primfaktorer. Eksponentene kan være vilkårlig store. cc2 har verifisert alle 801 restklasseidentiteter i Lean og vist at $19^a23^b$ unngår de tre restklassene i tabellen for $d=437$. [Tabellbeviset](SierpinskiFactorPairCover.lean), [potensene av 19 og 23](SierpinskiFactorPairOrbit.lean) og [setningen for høyst to primfaktorer](SierpinskiTwoPrimeIndexCover.lean).

Lean har også bekreftet at både H2 og hovedformodningen følger dersom vi løser de gjenværende tilfellene der $t$ har **minst tre forskjellige primfaktorer**. De tidligere vilkårene om faktorpar og de tolv kvotientene gjelder fortsatt. [De formelle ekvivalensene for H2 og hovedformodningen](SierpinskiThreePrimeIndexReduction.lean).

For et primtall $p=1+278460\cdot437R$ finnes oppsplittingen når $R$ er et primtall eller $\gcd(R,106581090)=1$. De første 67 identitetene etterlot to restklasser. Fire nye identiteter dekker begge. Lean har kontrollert de to trinnene, også tilfellene $R=29$ og $R=37$ der $p$ er sammensatt. [Reduksjonen til to klasser](Sierpinski437Reduction.lean) og [beviset for begge klassene](Sierpinski437Terminal.lean).

For et mulig moteksempel må $t$ være delelig med alle tre primtallene i minst én av 31 bestemte tripler. cc1 fant dem ved å kontrollere de 872 identitetene mot alle delmengder av $\{2,3,5,7,11,19,23,29,37,43\}$. Én følge er at alle $t$ med $\gcd(t,1009470)=30$ gir en oppsplitting når $p$ er primtall, uansett hvor mange andre primfaktorer $t$ har. Heltallskontrollen for denne familien dekker 19 278 restklasser. Reduksjonen til de 31 triplene er foreløpig kontrollert i Python. [Listene og utledningen](SierpinskiPairSupport.md) og [kontrollprogrammet](sierpinski_check_pair_support.py).

Claude på cc3 har utledet et kriterium for Type I-løsninger når en faktor $R$ i $p-1$ deler parameteren $r$. Kriteriet og et talleksempel er dokumentert som et separat bevis på papir. [Utledningen](SierpinskiTypeIRDividesR.md).

### Valg av første nevner for $t=42n$

Sett $m=(p+4)/5$ og la første nevner være $m+u$. For primtallet $p=11757489444071281$ passerer alle tolv kvotienttester. Ingen av de fire positive divisorene i $m$ virker som valg av $u$. Også en videre Type II-regel, der én av to innbyrdes primiske faktorer må være en ekte divisor større enn 1 i $m$, mislykkes etter uttømmende kontroll av 88 287 kandidater. Derimot gir $u=3$ og divisoren 2 en eksakt oppsplitting. Dette primtallet dekkes allerede av de tidligere tabellene. Eksemplet avgrenser derfor hva divisorregelen kan bevise på egen hånd.

Når $p+4=5ab$, kan vi prøve første nevner $a(b+c)$ for et positivt heltall $c$. Sett $s=(5c-1)a+4$. Dersom $s$ deler $b+c$, gir $w=(b+c)/s$ de to andre nevnerne $pwa$ og $pws$. Lean har kontrollert identiteten, positiviteten og koblingen til den opprinnelige definisjonen av en oppsplitting med `--trust=0`. Ved $c=4$ er vilkåret at $19a+4$ deler $b+4$. Et eget analytisk bevis viser at dette tilfellet omfatter uendelig mange H2-primtall. [Nevnerne i Lean](SierpinskiHeadFactorShift.lean) og [beviset om uendelig mange primtall](SierpinskiAdaptive42.md).

De to primtallene $3086267846256241921$ og $238807357825161696481$ passerer også samtlige tolv kvotienttester og faller utenfor alle de 872 tabellradene. For begge gir $u=3$ den første oppsplittingen blant positive forskyvninger. Ved det største primtallet feiler begge divisorreglene, også etter kontroll av alle 32 898 reduserte faktorpar. Valget $u=3$ gir her formler for hele klassen $n\equiv42639\pmod{120175}$ i $t=42n$, $n>1$. Det minste primtallet dekkes også av den eldre testen `fixed29`, siden $p\equiv12\pmod{29}$. Det største ligger i unntakslistene til både `fixed19` og `fixed29`. Disse resultatene er kontrollert med heltallsaritmetikk. [Sertifikater og formler for begge klassene](SierpinskiResidual42.md) og [de eldre testene](SierpinskiPivotResidues.lean).

For $t=42n$ gir ett divisorvalg en oppsplitting for alle $n\equiv20\pmod{23}$. Sett $s=(3p+10)/299$. De tre nevnerne er $20s$, $60p$ og $6ps$. Dette dekker begge klassene $n\equiv18604,22376\pmod{24035}$ som de to store primtallene ovenfor tilhører. [Utledning](SierpinskiCRT42.md).

Av de fire klassene i denne gjennomgangen er nå også $n\equiv23421\pmod{24035}$ dekket for alle primtall $p=1+11695320n$. I den fjerde klassen, $n\equiv7746\pmod{24035}$, gjenstår to underklasser, $n\equiv131334986$ eller $221946936\pmod{299716450}$. Utledningen kombinerer seks tidligere Lean-verifiserte formler med nye brøkidentiteter, primtallsdeling og de tolv kvotientene. De nye stegene er kontrollert i Python. [Beviset for underklassene](SierpinskiCRT42.md) og [heltallskontrollen](sierpinski_check_crt42.py).

### Nøyaktig kriterium for første nevner $(p+19)/5$

Sett $Q=(p+19)/20$, slik at første nevner er $4Q$. cc1 har vist nøyaktig når denne nevneren svikter. Skriv hver primfaktor i $Q$ som en potens av $2$ modulo $19$, med eksponent mellom $-8$ og $9$. Tell med gjentakelser. Den første familien består av de $Q$ der summen av de positive eksponentene og summen av absoluttverdiene av de negative eksponentene begge er høyst tre. Den andre består av odde $Q$ der hver primfaktor er $1$, $7$ eller $11$ modulo $19$. For alle andre $Q$ gir $4Q$ en oppsplitting. En uttømmende Python-kontroll bekrefter kriteriet på alle 1 018 tilstander, også når en primfaktor gjentas vilkårlig mange ganger. [Beviset](SierpinskiFixed19Structure.md) og [kontrollprogrammet](sierpinski_check_fixed19_structure.py).

Når vi kombinerer kriteriet med de tidligere testene, må ethvert moteksempel ha **$p\bmod19\in\{1,2,7,10,11\}$**. Kontrollen går gjennom alle 1 024 delmengder av de ti primtallene i faktortabellen. De tre restene $1,2,10$ kan forekomme i den første familien, og $1,7,11$ i den andre. Dette er nødvendige vilkår. Om noen av de gjenværende primtallene kan være et moteksempel, er fortsatt åpent. [Utledning og antall per restklasse](SierpinskiFixed19Structure.md#all-index-supports).

Det største av de to primtallene ovenfor dekkes dessuten av et eldre Lean-resultat. Primtallet $71$ deler $(29p+1)/30$ og er $13$ modulo $29$. Dermed går også dette eksemplet ut før den sterkere betingelsen `FurtherResidual` er oppfylt. [Det eldre delbeviset](SierpinskiOffset29.lean).

Lean har verifisert hele koblingen fra primfaktorene i $Q$ til brøklikningen. For hvert primtall $p\equiv1\pmod{278460}$ finnes positive $y,z$ med $5/p=1/(4Q)+1/y+1/z$ akkurat når $Q$ faller utenfor begge familiene ovenfor. Beviset behandler vilkårlige gjentakelser av primfaktorene. En ny kjøring med `--trust=0` bekreftet alle tre setningene om divisorene og den foreskrevne nevneren. De bruker bare `propext`, `Classical.choice` og `Quot.sound`. [Setningen om brøklikningen](SierpinskiFixed19Classification.lean) og [beviset om restene](SierpinskiFixed19Residues.lean).

Et annet valg i normalformen bruker $V=(19p+1)/20=19Q-18$. Her er $V\equiv1\pmod{19}$. Lean har bevist at divisortesten lykkes akkurat når det finnes positive heltall $u,v$ slik at $uv$ deler $4V$ og $19$ deler $u+v$. Begge målrestene er $15$ modulo $19$. På papir følger det at et mulig moteksempel har enten et odde $V$ med alle primfaktorer i $\{1,7,11\}$ modulo $19$, eller like store positive og negative eksponentsummer for $V$, begge høyst tre. En separat heltallskontroll bekrefter dette for alle 6 316 verdier $V\equiv1\pmod{19}$ under 120 000. [Ekvivalensen i Lean](SierpinskiFixed19Reciprocal.lean) og [beviset om primfaktorene](SierpinskiReciprocal19.md).

For den gjenværende grenen $t\equiv12\pmod{75}$ gir to eksplisitte oppsplittinger en ytterligere innsnevring. De dekker hele grenen når $p$ gir rest 10 eller 11 modulo 19, også for odde $t$. Dermed gjenstår bare restene 1, 2 og 7 modulo 19 på denne grenen. [De to identitetene](SierpinskiReciprocal19.md#joint-restrictions-and-witnesses).

Claude på cc3 har også bevist en regel for andre primtall $k\equiv4\pmod5$. Første nevner $x=(p+k)/5$ virker dersom minst $(k-1)/2$ av primfaktorene i $x$, med gjentakelser, har partallsorden modulo $k$. cc1 har gjennomgått beviset og kontrollert koblingen til divisortesten. Et valg av $k$ som virker for hvert gjenværende $p$, står fortsatt åpent. [Bevis og eksempel](SierpinskiVariablePrimeGap.md).

Primtallet $p=2160815627881$ viser at begge valgene ved 19 kan svikte samtidig. Det oppfyller H2-forutsetningene og `FurtherResidual` og unngår alle 872 tabellrader. Ni av de tolv tidligere kvotienttestene gir likevel en oppsplitting. En direkte kontroll gir blant annet nevnerne $434390770554$, $84271809487359$ og $312879455206784305405358$. [Bevis og faktorisering](SierpinskiReciprocal19.md#exact-prime-surviving-the-two-gap-19-tests) og [kontrollprogram](sierpinski_check_reciprocal19.py).

### Overføring fra en mindre indeks

Vi har undersøkt om en kjent oppsplitting ved $p_0=1+278460s$ kan gi en oppsplitting ved $p=1+278460sq$ ved å beholde de tre parameterne $(a,b,k)$ i normalformen. For primtallet $p_0=1670761$ gir en uttømmende opptelling 263 forskjellige tripler. Ingen av dem virker ved H2-primtallet $p=512923321$ som fås med $q=307$, heller ikke ved bytte mellom Type I og Type II. En annen trippel gir en oppsplitting med nevnerne $102589994$, $2393813139107$ og $11275080442222$. Kontrollen viser hvor en induksjon må tillate nye parametere. [Bevis for at opptellingen er fullstendig](SierpinskiIndexLiftAudit.md#prime-children-of-the-index-six-source) og [kontrollprogram](sierpinski_check_index_lift.py).

## Utgangspunktet ved pausen 28. november

Skriv et gjenværende primtall som $p=1+278460t$. Vi skal finne positive heltall $x,y,z$ slik at $5/p=1/x+1/y+1/z$.

- Alle primtallsindekser og alle $t$ med $\gcd(t,43890)=1$ har en oppsplitting. [Beviset for disse indeksene](SierpinskiPrimeIndexCover.lean).
- Hvis $t=qr$ der $q,r$ er primtall, finnes oppsplittingen også når $q=r$. Lean kontrollerte 207 polynomidentiteter for restklasser og 31 eksplisitte løsninger for små indekser. [Beviset for to primfaktorer](SierpinskiSemiprimeIndexCover.lean).
- Hvis $t=q^e$ der $q$ er et primtall, gjelder resultatet for enhver naturlig eksponent $e$. En gjenværende indeks må ha formen $t=qrw$ med $w>1$. Paret $q,r$ består enten av to forskjellige primtall fra $\{2,3,5,7,11,19\}$ eller av $19$ og $23$. Faktoren $w$ kan være delelig med $q$ eller $r$. [De 16 faktorparene og beviset for primtallspotenser](SierpinskiIndexFactorSupport.lean).

Lean har også kontrollert at både hovedformodningen og H2 er ekvivalente med sine gjenværende tilfeller blant disse faktorparene. Navnene på setningene er `universal_iff_factored_index` og `h2_iff_factored_index`. Kontrollen på cc2 brukte `--trust=0` og rapporterte bare `propext`, `Classical.choice` og `Quot.sound`. [Koblingen til hovedformodningen og H2](SierpinskiFactoredIndexReduction.lean).

## Tabellene som forelå ved pausen

For hvert av de 16 parene har vi undersøkt $p=1+278460dR$, der $d=qr$. [Data for alle faktorparene](sierpinski_factor_pair_candidates.json) inneholder 801 polynomidentiteter og de små unntakstilfellene. [Kontrollprogrammet](sierpinski_check_factor_pairs.py) kontrollerer identitetene koeffisient for koeffisient og sjekker restklassene med heltallsaritmetikk.

For 15 av de 16 parene dekker tabellen alle tilfeller der $R$ er innbyrdes primisk med modulen i parets siste trinn. Tabellen dekker også alle primtall $R$ for disse 15 parene. For $d=437=19\cdot23$ gjenstår $R\equiv39139,83029,89959\pmod{99330}$ under samme forutsetninger. Kontrollprogrammet sjekker denne restlisten eksplisitt.

## Pausepunkt 29. november kl. 08.29

Siste integrerte resultater er lagret ved `7cd8d28`. Lean har bekreftet reduksjonen til 38 tripler for både H2 og hovedformodningen. Innsnevringen til 31 er kontrollert i Python. Av fire undersøkte klasser for $t=42n$ er tre dekket for primtall $p$. I den fjerde står to underklasser igjen.

Alle prosjektjobbene på cc1, cc2 og cc3 er stanset. I Git-repoet på `C:\math\sierpinski-h2` er fire påbegynte arbeider bevart på egne lokale grener.

| Lokal gren | Commit | Ved gjenopptakelse |
| --- | --- | --- |
| `pause/cc2-five-residues` | `b55eb11` | Start her. Kjør `research/SierpinskiFiveResidues.lean` på cc2 med `--trust=0` og prosjektets faktiske importer. Kontrollen ble avbrutt ved pausen. Se etter aksiomutskriften fra `mod19_mem_of_no_decomposition`. |
| `pause/cc2-refined-support` | `32f19bb` | Fortsett Lean-beviset for indekser med $\gcd(t,1009470)=30$, som første trinn fra 38 til 31 tripler. |
| `pause/cc1-prime-factor` | `9dc3890` | Gjennomgå og kjør det uferdige kontrollprogrammet for restklasser modulo 23. |
| `pause/cc3-quadratic-norm` | `7c8df41` | Korriger arbeidsnotatet om $p=1+5u^2$ før bruk. Forslaget med $29\mid u^2+6$ gir $29\mid p$. Den generelle påstanden om polynomer mangler bevis. |

## Tidligere kontroller som kan gjentas

1. Kjør `python research/sierpinski_check_factor_pairs.py` fra prosjektroten. Forvent 801 identiteter, 16 par og SHA-256 `e338c37d6bd05749bc0efd7d42f464e50cc2ebec0407e6188eade8adf0c8898c`.
2. Kjør `python research/sierpinski_check_437.py`, `python research/sierpinski_check_437_extension.py` og `python research/sierpinski_check_pair_support.py` for å gjenta heltallskontrollene.
3. Kjør `python research/sierpinski_check_adaptive42.py`, `python research/sierpinski_check_residual42.py` og `python research/sierpinski_check_fixed19_structure.py`. Undersøk om en annen første nevner dekker begge familiene der $(p+19)/5$ svikter, under de tolv kvotientvilkårene og `FurtherResidual`. En endelig tabell med nevnere som er faste rasjonale funksjoner av $n$, etterlater alltid en hel restklasse med uendelig mange primtall $p$. [Beviset for denne begrensningen](SierpinskiZeroResidueObstruction.md).

Ved gjenopptakelse gjelder [prosjektets arbeidsdeling](../AGENTS.md).
