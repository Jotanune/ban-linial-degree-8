import Eleven
namespace BL.Eleven
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem piece1 : Settled 5 0 324597801168477624640734324854785 :=
  ⟨(fork 0 1 (fork 0 2 (fork 0 3 (fork 0 4 (fork 0 5 (degree 0) (fork 0 6 (degree 0) (fork 0 7 (degree 0) (fork 0 8 (degree 0) (fork 0 9 (degree 0) (fork 1 2 (fork 1 3 (fork 1 4 (fork 1 5 (degree 1) (fork 1 6 (degree 1) (fork 1 7 (degree 1) (fork 1 8 (degree 1) (fork 1 9 (degree 1) (fork 2 3 (fork 2 4 (fork 2 5 (degree 2) (fork 2 6 (degree 2) (fork 2 7 (degree 2) (fork 2 8 (degree 2) (fork 2 9 (degree 2) (fork 3 4 (fork 3 5 (degree 3) (fork 3 6 (degree 3) (fork 3 7 (degree 3) (fork 3 8 (degree 3) (fork 3 9 (degree 3) (fork 4 5 (degree 4) (fork 4 6 (degree 4) (fork 4 7 (degree 4) (fork 4 8 (degree 4) (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 7) (degree 9)) (lex 8 5 7))) (lex 6 7 8)) (lex 7 5 6))) (lex 5 6 8)) (lex 5 6 7)) (fork 5 7 (fork 5 8 (fork 5 9 (fork 6 7 (fork 6 8 (fork 6 9 (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 743))) (fork 7 9 (degree 9) (degree 7))) (degree 6)) (degree 6)) (degree 6)) (degree 5)) (degree 5)) (degree 5))))))))))))) (low 3 4))))))) (low 2 4)) (low 2 3))))))) (low 1 4)) (low 1 3)) (low 1 2))))))) (low 0 4)) (low 0 3)) (low 0 2)) (low 0 1)), by decide +kernel⟩
theorem no5 (A : Graph I) : ¬ Valid 5 A := impossible piece1
private theorem piece2 : Settled 4 0 324597801168477624658335105030175 :=
  ⟨(fork 0 5 (degree 0) (lex 0 4 5)), by decide +kernel⟩
private theorem piece3 : Settled 4 17592186044432 324597801168477660669539937949743 :=
  ⟨(fork 0 6 (degree 0) (lex 0 5 6)), by decide +kernel⟩
private theorem piece4 : Settled 4 36046389205008432 324597801168551411617037757192271 :=
  ⟨(fork 0 7 (degree 0) (lex 0 6 7)), by decide +kernel⟩
private theorem piece5 : Settled 4 73823022684043214960 324597801319593352092571565824143 :=
  ⟨(fork 0 8 (degree 0) (lex 0 7 8)), by decide +kernel⟩
private theorem piece6 : Settled 4 151189550474512690053360 324598110653487445985811643767055 :=
  ⟨(fork 0 9 (degree 0) (lex 0 8 9)), by decide +kernel⟩
private theorem piece7 : Settled 4 309636199371819581414834672 325231626468591739376692830992911 :=
  ⟨(fork 1 5 (degree 1) (lex 1 4 5)), by decide +kernel⟩
private theorem piece8 : Settled 4 309636199371854765786956272 325231626468591811399102496864783 :=
  ⟨(fork 1 6 (degree 1) (lex 1 5 6)), by decide +kernel⟩
private theorem piece9 : Settled 4 309636199443912359824949744 325231626468739313294098135415311 :=
  ⟨(fork 1 7 (degree 1) (lex 1 6 7)), by decide +kernel⟩
private theorem piece10 : Settled 4 309636347017864949501493744 325231626770823194245165752809999 :=
  ⟨(fork 1 8 (degree 1) (lex 1 7 8)), by decide +kernel⟩
private theorem piece11 : Settled 4 309938578472768606795432432 326499896038839611433142613211663 :=
  ⟨(degree 1), by decide +kernel⟩
private theorem piece12 : Settled 4 1267960538806702170103499686384 325232245438611382102049113537039 :=
  ⟨(fork 2 5 (degree 2) (lex 2 4 5)), by decide +kernel⟩
private theorem piece13 : Settled 4 1267960538806702240472310972912 325232245438611526146868512324111 :=
  ⟨(fork 2 6 (degree 2) (lex 2 5 6)), by decide +kernel⟩
private theorem piece14 : Settled 4 1267960538806846355660521046512 325232245438906529936859923511823 :=
  ⟨(fork 2 7 (degree 2) (lex 2 6 7)), by decide +kernel⟩
private theorem piece15 : Settled 4 1267960539101994260840142307824 325233483983113577219271399340559 :=
  ⟨(degree 2), by decide +kernel⟩
private theorem piece16 : Settled 4 1269198479141279641116115173872 327767547243530750641990980368911 :=
  ⟨(degree 2), by decide +kernel⟩
private theorem piece17 : Settled 4 3804499679597738444111669068272 325232246043074291979870353783311 :=
  ⟨(fork 3 5 (degree 3) (lex 3 4 5)), by decide +kernel⟩
private theorem piece18 : Settled 4 3804499679597738584986596377072 325232246043074580069646456093199 :=
  ⟨(fork 3 6 (degree 3) (lex 3 5 6)), by decide +kernel⟩
private theorem piece19 : Settled 4 3804499679598026815637625995760 325232247252590407265632574274063 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece20 : Settled 4 3804500888523846431366312329712 325234721923743158412652709444111 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece21 : Settled 4 3806976768602417194115133833712 330302848444577505260288747272719 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece22 : Settled 4 8877579169515334804499993166320 325232246044845757420223462930959 :=
  ⟨(fork 4 7 (fork 4 8 (degree 4) (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (degree 8))))))) (lex 7 4 5)) (lex 6 4 5)))) (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 7) (degree 9)) (fork 7 9 (fork 8 9 (core 1002) (degree 8)) (degree 7)))))))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 8) (degree 7)))))) (lex 8 4 5))) (lex 6 4 5))) (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (core 1001) (degree 8))) (degree 8))))))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (fork 8 9 (degree 8) (core 1001)) (degree 7)) (degree 7)))))) (fork 5 9 (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 9) (degree 7)) (degree 7))))) (degree 5)))) (lex 6 4 5)) (degree 4)))), by decide +kernel⟩
private theorem piece23 : Settled 4 8877579170695927551117311312368 325237200221673952179363531749903 :=
  ⟨(fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 7) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (degree 9)))) (fork 6 9 (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 998) (degree 8)))) (degree 6)))))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (degree 9))))) (fork 6 8 (degree 8) (fork 6 9 (fork 7 8 (degree 8) (fork 7 9 (fork 8 9 (degree 8) (core 998)) (degree 7))) (degree 6))))) (fork 5 9 (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 985) (degree 8)))))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 8) (fork 7 9 (fork 8 9 (degree 8) (core 985)) (degree 7)))) (fork 6 9 (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 985))) (fork 7 9 (degree 9) (degree 7))) (degree 6)))) (degree 5)))) (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 7) (fork 6 8 (degree 8) (degree 6)))) (lex 8 4 5)) (lex 7 4 5)))), by decide +kernel⟩
private theorem piece24 : Settled 4 8882530930853073575816535179760 325232248461516806154664307882511 :=
  ⟨(fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 7) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 997) (degree 8))))) (fork 6 9 (fork 7 8 (degree 7) (degree 8)) (degree 6)))))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 997) (degree 8)))))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 8) (fork 7 9 (fork 8 9 (degree 8) (core 997)) (degree 7)))) (fork 6 9 (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 997))) (fork 7 9 (degree 9) (degree 7))) (degree 6))))) (fork 5 9 (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (degree 8)))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 997))) (fork 7 9 (degree 9) (degree 7)))) (fork 6 9 (degree 9) (degree 6)))) (degree 5)))) (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 7) (fork 6 8 (fork 6 9 (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 997)))) (degree 6)) (degree 6)))) (fork 5 9 (fork 6 7 (degree 7) (fork 6 8 (fork 6 9 (degree 9) (degree 6)) (degree 6))) (degree 5))) (lex 7 4 5))) (degree 4)), by decide +kernel⟩
private theorem piece25 : Settled 4 8877579170695927551117311312368 325232248461516806154664307882511 :=
  merge 4 8877579170695927551117311312368 325232248461516806154664307882511 4 8 piece23 piece24
private theorem piece26 : Settled 4 8877581588547569032175474409968 325232246043665164673606144784911 :=
  ⟨(fork 4 8 (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 995) (degree 8)))))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 8) (fork 7 9 (fork 8 9 (degree 8) (core 995)) (degree 7)))) (fork 6 9 (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 995))) (fork 7 9 (degree 9) (degree 7))) (degree 6)))))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 8) (fork 7 9 (fork 8 9 (degree 8) (core 995)) (degree 7))))) (fork 6 8 (degree 8) (fork 6 9 (fork 7 8 (degree 8) (degree 7)) (degree 6))))) (fork 5 9 (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 995))) (fork 7 9 (degree 9) (degree 7))))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 8) (degree 7))) (fork 6 9 (degree 9) (degree 6)))) (degree 5)))) (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 8) (fork 6 9 (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 995)))) (degree 6))) (fork 6 8 (degree 8) (degree 6)))) (fork 5 9 (fork 6 7 (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 995))))) (fork 6 9 (degree 9) (degree 6))) (fork 6 8 (fork 6 9 (degree 9) (degree 6)) (degree 6))) (degree 5))) (fork 5 8 (fork 5 9 (fork 6 7 (fork 6 8 (degree 8) (fork 6 9 (degree 9) (degree 6))) (fork 6 8 (degree 8) (degree 6))) (degree 5)) (degree 5)))) (degree 4)) (degree 4)), by decide +kernel⟩
private theorem piece27 : Settled 4 8877579170695927551117311312368 325232246043665164673606144784911 :=
  merge 4 8877579170695927551117311312368 325232246043665164673606144784911 4 7 piece25 piece26
private theorem piece28 : Settled 4 8877579169515334804499993166320 325232246043665164673606144784911 :=
  merge 4 8877579169515334804499993166320 325232246043665164673606144784911 4 6 piece22 piece27
private theorem piece29 : Settled 4 8877579169515911828202250011120 325237200222853967902278593051151 :=
  ⟨(fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (degree 9))))))) (lex 8 4 5)) (lex 7 4 5)) (lex 6 4 5))), by decide +kernel⟩
private theorem piece30 : Settled 4 8882530929673057852901473878512 355665771226587668907988420688399 :=
  ⟨(degree 5), by decide +kernel⟩
private theorem piece31 : Settled 4 29164940533343175020922434716144 335383371303768841622740147927567 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece32 : Settled 4 29164950214194464903695122792944 335403168682435583755844426693135 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece33 : Settled 4 29184757273712496919572089635312 375948180867999824450819124132367 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece34 : Settled 4 69749576518794769630423753916912 335423014389800911576897822423567 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece35 : Settled 4 69789229285678129467354116489712 416513077408776688772023646190095 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece36 : Settled 4 150918945071537266499410302829040 9584320597213107793735105431240207 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (degree 10) (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2019)))))) (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2003))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1995))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1900)) (core 1770)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1722)))) (fork 10 7 (fork 10 8 (degree 10) (core 1497)) (core 1497))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1852))) (core 1465)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267)))))), by decide +kernel⟩
private theorem piece37 : Settled 4 5343215803606364895029910927016432 4392023738678280165204604807052815 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1964))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1766)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1493))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1654))) (core 1493))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1852))) (fork 10 8 (fork 10 9 (degree 10) (core 1766)) (core 1493))) (core 1397)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1996))) (fork 10 7 (fork 10 8 (degree 10) (core 1996)) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1852))) (fork 10 8 (fork 10 9 (degree 10) (core 1766)) (core 1465))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1770)) (core 1397)) (core 1766)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1852))) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1493))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1497)) (core 1493))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1853)) (edges 1405)) (core 1465)) (core 1397))))), by decide +kernel⟩
private theorem piece38 : Settled 4 150918945071537266499410302829040 4392023738678280165204604807052815 :=
  merge 4 150918945071537266499410302829040 4392023738678280165204604807052815 10 2 piece36 piece37
private theorem piece39 : Settled 4 2747067374338951080764658469536240 1795875309410866350939356640345615 :=
  ⟨(fork 10 2 (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1459))) (fork 10 7 (fork 10 8 (degree 10) (core 1395)) (fork 10 8 (fork 10 9 (degree 10) (edges 1767)) (core 1395))))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1491))) (fork 10 7 (fork 10 8 (degree 10) (core 1491)) (core 1491))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1878))) (core 1722)) (core 1654)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1994))) (fork 10 7 (fork 10 8 (degree 10) (core 1994)) (fork 10 8 (fork 10 9 (degree 10) (edges 1771)) (core 1994)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1994))) (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1459))) (core 1770))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1878))) (core 1722)) (core 1498)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (edges 1467)) (core 1465)) (core 1654))))) (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1990))) (fork 10 7 (fork 10 8 (degree 10) (core 1990)) (fork 10 8 (fork 10 9 (degree 10) (edges 1767)) (core 1990)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1990))) (core 1766)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1395)) (core 1766)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1878))) (core 1494)) (core 1654)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (edges 1399)) (core 1494)) (core 1397)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1598))) (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990)) (core 1996))) (core 1598)) (core 1598)))), by decide +kernel⟩
private theorem piece40 : Settled 4 150918945071537266499410302829040 1795875309410866350939356640345615 :=
  merge 4 150918945071537266499410302829040 1795875309410866350939356640345615 10 1 piece38 piece39
private theorem piece41 : Settled 4 1448993159705244173632034385135088 8286246382579400886602481348934159 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1763)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1715)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1651))) (fork 10 8 (fork 10 9 (degree 10) (core 1651)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1893))) (core 1465)) (core 1397)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1993)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1993))) (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (edges 1499)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1893))) (core 1465)) (core 1769))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1993))) (fork 10 8 (fork 10 9 (degree 10) (core 1715)) (edges 1467))) (core 1497)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (edges 1467)) (core 1465)) (core 1397))))), by decide +kernel⟩
private theorem piece42 : Settled 4 6641290018240071802162535009322480 3093949524044573258071980724746767 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1989)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1989))) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1893))) (core 1765)) (core 1397))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1989))) (core 1493)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1651)) (edges 1399)) (core 1493))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (edges 1399)) (core 1493)) (core 1397)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1341)) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341)) (core 1996))) (core 1341)) (core 1341))), by decide +kernel⟩
private theorem piece43 : Settled 4 1448993159705244173632034385135088 3093949524044573258071980724746767 :=
  merge 4 1448993159705244173632034385135088 3093949524044573258071980724746767 10 2 piece41 piece42
private theorem piece44 : Settled 4 4045141588972657987897282551842288 497801094777159443806732558039567 :=
  ⟨(fork 10 2 (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (edges 1767)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1763))) (core 1763)) (core 1763))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1491)) (core 1491)) (core 1491)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1491)) (core 1491)) (core 1491)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (core 1211)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (core 1994)) (core 1211))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (edges 1467)) (core 1211)) (core 1763))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1491)) (core 1211)) (core 1491)) (edges 1467)))) (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1990))) (core 1143)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (edges 1399)) (core 1763)) (core 1143))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1491)) (core 1491)) (core 1143)) (edges 1399))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1341)) (core 1211)) (core 1143)) (core 1341)) (core 1341)))), by decide +kernel⟩
private theorem piece45 : Settled 4 1448993159705244173632034385135088 497801094777159443806732558039567 :=
  merge 4 1448993159705244173632034385135088 497801094777159443806732558039567 10 1 piece43 piece44
private theorem piece46 : Settled 4 150918945071537266499410302829040 497801094777159443806732558039567 :=
  merge 4 150918945071537266499410302829040 497801094777159443806732558039567 10 0 piece40 piece45
private theorem piece47 : Settled 4 313336678225779158566175401017840 335383361622917551739967459850767 :=
  ⟨(degree 8), by decide +kernel⟩
private theorem piece48 : Settled 4 150918945071537266499410302829040 335383361622917551739967459850767 :=
  merge 4 150918945071537266499410302829040 335383361622917551739967459850767 8 9 piece46 piece47
private theorem piece49 : Settled 4 69789229285678129467354116489712 335383361622917551739967459850767 :=
  merge 4 69789229285678129467354116489712 335383361622917551739967459850767 7 9 piece35 piece48
private theorem piece50 : Settled 4 69749576518794769630423753916912 335383361622917551739967459850767 :=
  merge 4 69749576518794769630423753916912 335383361622917551739967459850767 7 8 piece34 piece49
private theorem piece51 : Settled 4 29184757273712496919572089635312 335383361622917551739967459850767 :=
  merge 4 29184757273712496919572089635312 335383361622917551739967459850767 6 9 piece33 piece50
private theorem piece52 : Settled 4 29164950214194464903695122792944 335383361622917551739967459850767 :=
  merge 4 29164950214194464903695122792944 335383361622917551739967459850767 6 8 piece32 piece51
private theorem piece53 : Settled 4 29164940533343175020922434716144 335383361622917551739967459850767 :=
  merge 4 29164940533343175020922434716144 335383361622917551739967459850767 6 7 piece31 piece52
private theorem piece54 : Settled 4 8882530929673057852901473878512 335383361622917551739967459850767 :=
  merge 4 8882530929673057852901473878512 335383361622917551739967459850767 5 9 piece30 piece53
private theorem piece55 : Settled 4 8892434449996564267137521648112 335373458102594045325731412081167 :=
  ⟨(fork 5 9 (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (degree 8))))) (degree 5)), by decide +kernel⟩
private theorem piece56 : Settled 4 8882530929673057852901473878512 335373458102594045325731412081167 :=
  merge 4 8882530929673057852901473878512 335373458102594045325731412081167 5 8 piece54 piece55
private theorem piece57 : Settled 4 8882535765380947997436600091120 335373453266886155181196285868559 :=
  ⟨(lex 7 4 5), by decide +kernel⟩
private theorem piece58 : Settled 4 8882530929673057852901473878512 335373453266886155181196285868559 :=
  merge 4 8882530929673057852901473878512 335373453266886155181196285868559 5 7 piece56 piece57
private theorem piece59 : Settled 4 8882530932036546937345510179312 335373453264522666096752249567759 :=
  ⟨(lex 6 4 5), by decide +kernel⟩
private theorem piece60 : Settled 4 8882530929673057852901473878512 335373453264522666096752249567759 :=
  merge 4 8882530929673057852901473878512 335373453264522666096752249567759 5 6 piece58 piece59
private theorem piece61 : Settled 4 19023735731498902072074354262512 325232248462696821877579369183759 :=
  ⟨(degree 4), by decide +kernel⟩
private theorem piece62 : Settled 4 8882530929673057852901473878512 325232248462696821877579369183759 :=
  merge 4 8882530929673057852901473878512 325232248462696821877579369183759 4 9 piece60 piece61
private theorem piece63 : Settled 4 8877579169515911828202250011120 325232248462696821877579369183759 :=
  merge 4 8877579169515911828202250011120 325232248462696821877579369183759 4 8 piece29 piece62
private theorem piece64 : Settled 4 8877581587367553309260413108720 355670720568893173451629481458191 :=
  ⟨(degree 5), by decide +kernel⟩
private theorem piece65 : Settled 4 29159991191037670477281373946352 335388320646074346166381208697359 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece66 : Settled 4 29160000871888960360054062023152 335408118024741088299485487462927 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece67 : Settled 4 29179807931406992375931028865520 375953130210305328994460184902159 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece68 : Settled 4 69744627176489265086782693147120 335427963732106416120538883193359 :=
  ⟨(degree 8), by decide +kernel⟩
private theorem piece69 : Settled 4 69784279943372624923713055719920 578935759905324085382429805148687 :=
  ⟨(degree 8), by decide +kernel⟩
private theorem piece70 : Settled 4 232202013097614516990478153908720 9503037529187030543244037580160527 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (degree 10) (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2019)))))) (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2003))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1995))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1900)) (core 1770)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1722)))) (fork 10 7 (fork 10 8 (degree 10) (core 1497)) (core 1497))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1465)) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1465))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267)))))), by decide +kernel⟩
private theorem piece71 : Settled 4 5424498871632442145520978778096112 4310740670652202914713536955973135 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1461))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1895))) (core 1269)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1493))) (fork 10 7 (fork 10 8 (degree 10) (core 1493)) (core 1493))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1852)) (fork 10 8 (fork 10 9 (degree 10) (core 1750)) (core 1461))) (core 1654)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1996))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1901))) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1853))) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1461))) (core 1900))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1852)) (fork 10 8 (fork 10 9 (degree 10) (core 1750)) (core 1493))) (core 1500)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1853)) (core 1465)) (edges 1469)) (core 1654))))), by decide +kernel⟩
private theorem piece72 : Settled 4 232202013097614516990478153908720 4310740670652202914713536955973135 :=
  merge 4 232202013097614516990478153908720 4310740670652202914713536955973135 10 2 piece70 piece71
private theorem piece73 : Settled 4 2828350442365028331255726320615920 6906889099919616728978789413453327 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1962))) (fork 10 7 (fork 10 8 (degree 10) (core 1894)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1491))) (fork 10 7 (fork 10 8 (degree 10) (core 1491)) (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1491)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1894))) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1491))) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1994))) (fork 10 7 (fork 10 8 (degree 10) (core 1994)) (core 1994))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1894))) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1465))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1994)) (core 1894)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1946))) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1491))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1491)) (core 1497))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1465)) (edges 1275)) (core 1267))))), by decide +kernel⟩
private theorem piece74 : Settled 4 8020647300899855959786226944803312 1714592241384789100448288789265935 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1990))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1895))) (core 1990))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1894)) (fork 10 8 (fork 10 9 (degree 10) (core 1990)) (core 1461))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1894)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1494)) (fork 10 8 (fork 10 9 (degree 10) (core 1750)) (core 1491))) (core 1654)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1494)) (edges 1271)) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1598))) (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1994)) (core 1990))) (core 1598)) (core 1598))), by decide +kernel⟩
private theorem piece75 : Settled 4 2828350442365028331255726320615920 1714592241384789100448288789265935 :=
  merge 4 2828350442365028331255726320615920 1714592241384789100448288789265935 10 2 piece73 piece74
private theorem piece76 : Settled 4 232202013097614516990478153908720 1714592241384789100448288789265935 :=
  merge 4 232202013097614516990478153908720 1714592241384789100448288789265935 10 1 piece72 piece75
private theorem piece77 : Settled 4 1530276227731321424123102236214768 8204963314553323636111413497854479 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1893)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1845)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1651))) (fork 10 8 (fork 10 9 (degree 10) (core 1651)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1465)) (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1465))) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1993)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1993))) (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (edges 1499)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1465)) (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1465))) (core 1897))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1845))) (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (edges 1467))) (core 1497)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1465)) (edges 1275)) (core 1267))))), by decide +kernel⟩
private theorem piece78 : Settled 4 6722573086266149052653602860402160 3012666456018496007580912873667087 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1989)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1895))) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1893)) (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1461))) (core 1893))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1493)) (core 1493)) (core 1493)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1893)) (core 1493)) (core 1493)) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1341)) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (core 1341)) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1893)) (core 1341)) (edges 1469)) (core 1893))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1853)) (core 1341)) (core 1493)) (core 1493)) (edges 1469)))), by decide +kernel⟩
private theorem piece79 : Settled 4 1530276227731321424123102236214768 3012666456018496007580912873667087 :=
  merge 4 1530276227731321424123102236214768 3012666456018496007580912873667087 10 2 piece77 piece78
private theorem piece80 : Settled 4 4126424656998735238388350402921968 416518026751082193315664706959887 :=
  ⟨(fork 10 2 (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1891)) (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1891))) (core 1267))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1491)) (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1491))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1651)) (core 1491)) (edges 1271))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1491)) (edges 1271)) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (core 1211)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1994)) (core 1211))) (core 1211)) (core 1211))) (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1990))) (core 1143)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1893)) (core 1891)) (edges 1271)) (core 1143))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1491)) (core 1493)) (core 1143)) (edges 1271))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1341)) (core 1211)) (core 1143)) (core 1211)) (core 1211)))), by decide +kernel⟩
private theorem piece81 : Settled 4 1530276227731321424123102236214768 416518026751082193315664706959887 :=
  merge 4 1530276227731321424123102236214768 416518026751082193315664706959887 10 1 piece79 piece80
private theorem piece82 : Settled 4 232202013097614516990478153908720 416518026751082193315664706959887 :=
  merge 4 232202013097614516990478153908720 416518026751082193315664706959887 10 0 piece76 piece81
private theorem piece83 : Settled 4 69784279943372624923713055719920 416518026751082193315664706959887 :=
  merge 4 69784279943372624923713055719920 416518026751082193315664706959887 8 9 piece69 piece82
private theorem piece84 : Settled 4 150913995729231761955769242059248 335388310965223056283608520620559 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece85 : Settled 4 69784279943372624923713055719920 335388310965223056283608520620559 :=
  merge 4 69784279943372624923713055719920 335388310965223056283608520620559 7 9 piece83 piece84
private theorem piece86 : Settled 4 69744627176489265086782693147120 335388310965223056283608520620559 :=
  merge 4 69744627176489265086782693147120 335388310965223056283608520620559 7 8 piece68 piece85
private theorem piece87 : Settled 4 29179807931406992375931028865520 335388310965223056283608520620559 :=
  merge 4 29179807931406992375931028865520 335388310965223056283608520620559 6 9 piece67 piece86
private theorem piece88 : Settled 4 29160000871888960360054062023152 335388310965223056283608520620559 :=
  merge 4 29160000871888960360054062023152 335388310965223056283608520620559 6 8 piece66 piece87
private theorem piece89 : Settled 4 29159991191037670477281373946352 335388310965223056283608520620559 :=
  merge 4 29159991191037670477281373946352 335388310965223056283608520620559 6 7 piece65 piece88
private theorem piece90 : Settled 4 8877581587367553309260413108720 335388310965223056283608520620559 :=
  merge 4 8877581587367553309260413108720 335388310965223056283608520620559 5 9 piece64 piece89
private theorem piece91 : Settled 4 8887485107691059723496460878320 355660826729420956920166121765391 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece92 : Settled 4 8887494788542349606269148955120 355680624108087699053270400530959 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece93 : Settled 4 8907301848060381622146115797488 396225636293651939748245097970191 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece94 : Settled 4 49472121093142654332997780079088 436830185601312163906379982600719 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece95 : Settled 4 130601836879001791365053966418416 518118202969694918941088894450191 :=
  ⟨(degree 8), by decide +kernel⟩
private theorem piece96 : Settled 4 293019570033243683431819064607216 9442219972251401376802696669462031 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (degree 10) (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2019)))))) (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2003))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1995))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1900)) (core 1513)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1497)) (core 1754))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1722))) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1465))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267)))))), by decide +kernel⟩
private theorem piece97 : Settled 4 5485316428568071311962319688794608 4249923113716573748272196045274639 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1718)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1895))) (core 1269)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1493))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1750))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1852))) (fork 10 8 (fork 10 9 (degree 10) (core 1718)) (core 1493))) (core 1397)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1996))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1901))) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1853))) (fork 10 8 (fork 10 9 (degree 10) (core 1718)) (core 1465))) (core 1900))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1852))) (fork 10 8 (fork 10 9 (degree 10) (core 1750)) (core 1493))) (core 1756)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (edges 1405)) (edges 1469)) (core 1397))))), by decide +kernel⟩
private theorem piece98 : Settled 4 293019570033243683431819064607216 4249923113716573748272196045274639 :=
  merge 4 293019570033243683431819064607216 4249923113716573748272196045274639 10 2 piece96 piece97
private theorem piece99 : Settled 4 2889167999300657497697067231314416 6846071542983987562537448502754831 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1507))) (fork 10 7 (fork 10 8 (degree 10) (core 1894)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1846)))) (fork 10 7 (fork 10 8 (degree 10) (core 1395)) (fork 10 8 (fork 10 9 (degree 10) (edges 1751)) (core 1395)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1846))) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1507))) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1994))) (fork 10 7 (fork 10 8 (degree 10) (core 1994)) (fork 10 8 (fork 10 9 (degree 10) (edges 1755)) (core 1994)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1894))) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1507))) (core 1898))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1846))) (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1465))) (core 1754)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (edges 1467)) (edges 1275)) (core 1267))))), by decide +kernel⟩
private theorem piece100 : Settled 4 8081464857835485126227567855501808 1653774684449159934006947878567439 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1990))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1895))) (fork 10 8 (fork 10 9 (degree 10) (edges 1751)) (core 1990)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1894)) (fork 10 8 (fork 10 9 (degree 10) (core 1718)) (core 1507))) (core 1894))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1846))) (core 1750)) (core 1750)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1750)) (core 1894)) (core 1750)) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1598))) (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1994)) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1894)) (edges 1726)) (core 1894))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (edges 1854)) (core 1750)) (core 1750)) (edges 1726)))), by decide +kernel⟩
private theorem piece101 : Settled 4 2889167999300657497697067231314416 1653774684449159934006947878567439 :=
  merge 4 2889167999300657497697067231314416 1653774684449159934006947878567439 10 2 piece99 piece100
private theorem piece102 : Settled 4 293019570033243683431819064607216 1653774684449159934006947878567439 :=
  merge 4 293019570033243683431819064607216 1653774684449159934006947878567439 10 1 piece98 piece101
private theorem piece103 : Settled 4 1591093784666950590564443146913264 8144145757617694469670072587155983 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1893))) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1397)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1893))) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1465))) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1993)) (core 1993))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1893))) (fork 10 8 (fork 10 9 (degree 10) (core 1961)) (core 1465))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1893)) (core 1993)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1945))) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1465))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1397)) (core 1993))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (edges 1467)) (edges 1275)) (core 1267))))), by decide +kernel⟩
private theorem piece104 : Settled 4 6783390643201778219094943771100656 2951848899082866841139571962968591 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1989))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1895))) (core 1989))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1893))) (fork 10 8 (fork 10 9 (degree 10) (core 1893)) (core 1989))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1893)) (edges 1399)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1749))) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1493))) (core 1397)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1749)) (edges 1399)) (edges 1271)) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1341)) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (core 1341)) (core 1989))) (core 1341)) (core 1341))), by decide +kernel⟩
private theorem piece105 : Settled 4 1591093784666950590564443146913264 2951848899082866841139571962968591 :=
  merge 4 1591093784666950590564443146913264 2951848899082866841139571962968591 10 2 piece103 piece104
private theorem piece106 : Settled 4 4187242213934364404829691313620464 355700469815453026874323796261391 :=
  ⟨(fork 10 2 (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1987))) (fork 10 7 (fork 10 8 (degree 10) (core 1987)) (fork 10 8 (fork 10 9 (degree 10) (edges 1751)) (core 1987)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1891))) (fork 10 8 (fork 10 9 (degree 10) (core 1891)) (core 1507))) (core 1267))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1747))) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1987))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1395)) (edges 1271))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (edges 1399)) (edges 1271)) (core 1267)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (core 1211)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (core 1987)) (core 1211))) (core 1211)) (core 1211))) (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1987))) (core 1143)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1891)) (core 1894)) (edges 1271)) (core 1143))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (edges 1399)) (core 1750)) (core 1143)) (edges 1271))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1341)) (core 1211)) (core 1143)) (core 1211)) (core 1211)))), by decide +kernel⟩
private theorem piece107 : Settled 4 1591093784666950590564443146913264 355700469815453026874323796261391 :=
  merge 4 1591093784666950590564443146913264 355700469815453026874323796261391 10 1 piece105 piece106
private theorem piece108 : Settled 4 293019570033243683431819064607216 355700469815453026874323796261391 :=
  merge 4 293019570033243683431819064607216 355700469815453026874323796261391 10 0 piece102 piece107
private theorem piece109 : Settled 4 130601836879001791365053966418416 355700469815453026874323796261391 :=
  merge 4 130601836879001791365053966418416 355700469815453026874323796261391 8 9 piece95 piece108
private theorem piece110 : Settled 4 49472121093142654332997780079088 355700469815453026874323796261391 :=
  merge 4 49472121093142654332997780079088 355700469815453026874323796261391 7 9 piece94 piece109
private theorem piece111 : Settled 4 49511773860026014169928142651888 355660817048569667037393433688591 :=
  ⟨(fork 7 9 (degree 9) (degree 7)), by decide +kernel⟩
private theorem piece112 : Settled 4 49472121093142654332997780079088 355660817048569667037393433688591 :=
  merge 4 49472121093142654332997780079088 355660817048569667037393433688591 7 8 piece110 piece111
private theorem piece113 : Settled 4 8907301848060381622146115797488 355660817048569667037393433688591 :=
  merge 4 8907301848060381622146115797488 355660817048569667037393433688591 6 9 piece93 piece112
private theorem piece114 : Settled 4 8887494788542349606269148955120 355660817048569667037393433688591 :=
  merge 4 8887494788542349606269148955120 355660817048569667037393433688591 6 8 piece92 piece113
private theorem piece115 : Settled 4 8887485107691059723496460878320 355660817048569667037393433688591 :=
  merge 4 8887485107691059723496460878320 355660817048569667037393433688591 6 7 piece91 piece114
private theorem piece116 : Settled 4 29169894711361176891517421715952 335378407444899549869372472850959 :=
  ⟨(degree 5), by decide +kernel⟩
private theorem piece117 : Settled 4 8887485107691059723496460878320 335378407444899549869372472850959 :=
  merge 4 8887485107691059723496460878320 335378407444899549869372472850959 5 9 piece115 piece116
private theorem piece118 : Settled 4 8877581587367553309260413108720 335378407444899549869372472850959 :=
  merge 4 8877581587367553309260413108720 335378407444899549869372472850959 5 8 piece90 piece117
private theorem piece119 : Settled 4 8877586423075443453795539321328 335378402609191659724837346638351 :=
  ⟨(fork 5 8 (fork 5 9 (fork 6 7 (degree 6) (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 8) (degree 7))))) (degree 5)) (degree 5)), by decide +kernel⟩
private theorem piece120 : Settled 4 8877581587367553309260413108720 335378402609191659724837346638351 :=
  merge 4 8877581587367553309260413108720 335378402609191659724837346638351 5 7 piece118 piece119
private theorem piece121 : Settled 4 8877581589731042393704449409520 335378402606828170640393310337551 :=
  ⟨(lex 6 4 5), by decide +kernel⟩
private theorem piece122 : Settled 4 8877581587367553309260413108720 335378402606828170640393310337551 :=
  merge 4 8877581587367553309260413108720 335378402606828170640393310337551 5 6 piece120 piece121
private theorem piece123 : Settled 4 19018786389193397528433293492720 325237197805002326421220429953551 :=
  ⟨(degree 4), by decide +kernel⟩
private theorem piece124 : Settled 4 8877581587367553309260413108720 325237197805002326421220429953551 :=
  merge 4 8877581587367553309260413108720 325237197805002326421220429953551 4 9 piece122 piece123
private theorem piece125 : Settled 4 8882533347524699333959636976112 325232246044845180396521206086159 :=
  ⟨(degree 4), by decide +kernel⟩
private theorem piece126 : Settled 4 8877581587367553309260413108720 325232246044845180396521206086159 :=
  merge 4 8877581587367553309260413108720 325232246044845180396521206086159 4 8 piece124 piece125
private theorem piece127 : Settled 4 8877579169515911828202250011120 325232246044845180396521206086159 :=
  merge 4 8877579169515911828202250011120 325232246044845180396521206086159 4 7 piece63 piece126
private theorem piece128 : Settled 4 8877579170696504574819568157168 355670722985564222186070326409743 :=
  ⟨(degree 5), by decide +kernel⟩
private theorem piece129 : Settled 4 29159988774366621742840528994800 335388323062745394900822053648911 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece130 : Settled 4 29159998455217911625613217071600 335408120441412137033926332414479 :=
  ⟨(degree 8), by decide +kernel⟩
private theorem piece131 : Settled 4 29179805514735943641490183913968 375992785393859737565831392426511 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece132 : Settled 4 29219458281619303478420546486768 457082848412835514760957216193039 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece133 : Settled 4 110349174067478440510476732826096 538370865781218269795666128042511 :=
  ⟨(degree 8), by decide +kernel⟩
private theorem piece134 : Settled 4 272766907221720332577241831014896 9462472635062924727657273903054351 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (degree 10) (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2019)))))) (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2003))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1995))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (core 1401)) (core 1273)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1497))) (fork 10 7 (fork 10 8 (degree 10) (core 1497)) (core 1497))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1852)) (core 1722)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267)))))), by decide +kernel⟩
private theorem piece135 : Settled 4 5465063765756547961107742455202288 4270175776528097099126773278866959 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1964))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1766)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1493))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1654))) (core 1493))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (fork 10 8 (fork 10 9 (degree 10) (core 1750)) (core 1397))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1965)))) (fork 10 7 (fork 10 8 (degree 10) (core 1996)) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1853))) (core 1964)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1273)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1852)) (core 1500)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1497)) (core 1493))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1853)) (core 1397)) (core 1722)) (edges 1405))))), by decide +kernel⟩
private theorem piece136 : Settled 4 272766907221720332577241831014896 4270175776528097099126773278866959 :=
  merge 4 272766907221720332577241831014896 4270175776528097099126773278866959 10 2 piece134 piece135
private theorem piece137 : Settled 4 2868915336489134146842489997722096 6866324205795510913392025736347151 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1962))) (fork 10 7 (fork 10 8 (degree 10) (core 1894)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1491))) (fork 10 7 (fork 10 8 (degree 10) (core 1491)) (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1491)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1878))) (core 1267)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1491)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (core 1994)) (core 1994))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1962)) (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1962))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1401)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1498)) (core 1722)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1491)) (core 1497))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1498)) (core 1267)) (edges 1275))))), by decide +kernel⟩
private theorem piece138 : Settled 4 8061212195023961775372990621909488 1674027347260683284861525112159759 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1990))) (fork 10 7 (fork 10 8 (degree 10) (core 1990)) (core 1990))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1990))) (fork 10 8 (fork 10 9 (degree 10) (core 1990)) (core 1958))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1878))) (fork 10 8 (fork 10 9 (degree 10) (core 1750)) (core 1491))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1491)) (core 1493))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1397)) (core 1267)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1598))) (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990)) (core 1990))) (core 1598)) (core 1598))), by decide +kernel⟩
private theorem piece139 : Settled 4 2868915336489134146842489997722096 1674027347260683284861525112159759 :=
  merge 4 2868915336489134146842489997722096 1674027347260683284861525112159759 10 2 piece137 piece138
private theorem piece140 : Settled 4 272766907221720332577241831014896 1674027347260683284861525112159759 :=
  merge 4 272766907221720332577241831014896 1674027347260683284861525112159759 10 1 piece136 piece139
private theorem piece141 : Settled 4 1570841121855427239709865913320944 8164398420429217820524649820748303 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1961))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1715)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1845))) (fork 10 8 (fork 10 9 (degree 10) (core 1715)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1993))) (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (edges 1499)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1961)) (core 1961)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1497)) (core 1497)) (core 1497)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1961)) (core 1397)) (core 1267)) (core 1497))))), by decide +kernel⟩
private theorem piece142 : Settled 4 6763137980390254868240366537508336 2972101561894390191994149196560911 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1989)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1989))) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1957)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1845))) (core 1493)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (edges 1399)) (core 1493))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1397)) (core 1267)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1341)) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341)) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1961)) (core 1341)) (core 1957)) (edges 1405))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1853)) (core 1341)) (core 1493)) (core 1497)) (edges 1405)))), by decide +kernel⟩
private theorem piece143 : Settled 4 1570841121855427239709865913320944 2972101561894390191994149196560911 :=
  merge 4 1570841121855427239709865913320944 2972101561894390191994149196560911 10 2 piece141 piece142
private theorem piece144 : Settled 4 4166989551122841053975114080028144 375953132626976377728901029853711 :=
  ⟨(fork 10 2 (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (edges 1495)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1955)) (core 1267)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1955)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1491)) (fork 10 8 (fork 10 9 (degree 10) (core 1715)) (core 1491))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1491)) (edges 1271))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1491)) (core 1267)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (core 1211)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1994)) (core 1211))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1961)) (core 1955)) (core 1211)) (edges 1275))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1491)) (core 1211)) (core 1497)) (edges 1275)))) (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1990))) (core 1143)) (core 1143)) (core 1143)) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1341)) (core 1211)) (core 1143)) (core 1143)) (core 1143)))), by decide +kernel⟩
private theorem piece145 : Settled 4 1570841121855427239709865913320944 375953132626976377728901029853711 :=
  merge 4 1570841121855427239709865913320944 375953132626976377728901029853711 10 1 piece143 piece144
private theorem piece146 : Settled 4 272766907221720332577241831014896 375953132626976377728901029853711 :=
  merge 4 272766907221720332577241831014896 375953132626976377728901029853711 10 0 piece140 piece145
private theorem piece147 : Settled 4 110349174067478440510476732826096 375953132626976377728901029853711 :=
  merge 4 110349174067478440510476732826096 375953132626976377728901029853711 8 9 piece133 piece146
private theorem piece148 : Settled 4 29219458281619303478420546486768 375953132626976377728901029853711 :=
  merge 4 29219458281619303478420546486768 375953132626976377728901029853711 7 9 piece132 piece147
private theorem piece149 : Settled 4 29179805514735943641490183913968 375953132626976377728901029853711 :=
  merge 4 29179805514735943641490183913968 375953132626976377728901029853711 7 8 piece131 piece148
private theorem piece150 : Settled 4 69744624759818216352341848195568 335388313381894105018049365572111 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece151 : Settled 4 29179805514735943641490183913968 335388313381894105018049365572111 :=
  merge 4 29179805514735943641490183913968 335388313381894105018049365572111 6 9 piece149 piece150
private theorem piece152 : Settled 4 29159998455217911625613217071600 335388313381894105018049365572111 :=
  merge 4 29159998455217911625613217071600 335388313381894105018049365572111 6 8 piece130 piece151
private theorem piece153 : Settled 4 29159988774366621742840528994800 335388313381894105018049365572111 :=
  merge 4 29159988774366621742840528994800 335388313381894105018049365572111 6 7 piece129 piece152
private theorem piece154 : Settled 4 8877579170696504574819568157168 335388313381894105018049365572111 :=
  merge 4 8877579170696504574819568157168 335388313381894105018049365572111 5 9 piece128 piece153
private theorem piece155 : Settled 4 8887482691020010989055615926768 355660829146092005654606966716943 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece156 : Settled 4 8887492371871300871828304003568 396245445769841020498562909764111 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece157 : Settled 4 49452311616953573582679968285168 355720279291642107624641608055311 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece158 : Settled 4 49491964383836933419610330857968 436810342310617884819767431821839 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece159 : Settled 4 130621680169696070451666517197296 518098359679000639854476343671311 :=
  ⟨(degree 8), by decide +kernel⟩
private theorem piece160 : Settled 4 293039413323937962518431615386096 9442200128960707097716084118683151 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (degree 10) (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2019)))))) (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2003))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1995))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1658))) (core 1273)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1497)) (core 1754))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1852))) (core 1465)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267)))))), by decide +kernel⟩
private theorem piece161 : Settled 4 5485336271858765591048932239573488 4249903270425879469185583494495759 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1964))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1509)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1493))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1750))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1654))) (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1493))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1965)))) (fork 10 7 (fork 10 8 (degree 10) (core 1996)) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1853))) (core 1964)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1509)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1852))) (core 1756)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1754)) (core 1397)) (core 1750))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (edges 1405)) (core 1465)) (edges 1405))))), by decide +kernel⟩
private theorem piece162 : Settled 4 293039413323937962518431615386096 4249903270425879469185583494495759 :=
  merge 4 293039413323937962518431615386096 4249903270425879469185583494495759 10 2 piece160 piece161
private theorem piece163 : Settled 4 2889187842591351776783679782093296 6846051699693293283450835951975951 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1962))) (fork 10 7 (fork 10 8 (degree 10) (core 1507)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1459))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1846))) (fork 10 8 (fork 10 9 (degree 10) (edges 1751)) (core 1459)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1654))) (core 1267)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1507)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (core 1994)) (fork 10 8 (fork 10 9 (degree 10) (edges 1755)) (core 1994)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1962)) (core 1962)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1507)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1846))) (core 1754)) (core 1754)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1962)) (core 1267)) (core 1754))))), by decide +kernel⟩
private theorem piece164 : Settled 4 8081484701126179405314180406280688 1653754841158465654920335327788559 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1990))) (fork 10 7 (fork 10 8 (degree 10) (core 1990)) (fork 10 8 (fork 10 9 (degree 10) (edges 1751)) (core 1990)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1654))) (core 1958)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1507)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1846))) (core 1750)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1397)) (core 1750))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (edges 1399)) (core 1267)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1598))) (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990)) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1962)) (core 1958)) (edges 1662))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (edges 1854)) (core 1750)) (core 1754)) (edges 1662)))), by decide +kernel⟩
private theorem piece165 : Settled 4 2889187842591351776783679782093296 1653754841158465654920335327788559 :=
  merge 4 2889187842591351776783679782093296 1653754841158465654920335327788559 10 2 piece163 piece164
private theorem piece166 : Settled 4 293039413323937962518431615386096 1653754841158465654920335327788559 :=
  merge 4 293039413323937962518431615386096 1653754841158465654920335327788559 10 1 piece162 piece165
private theorem piece167 : Settled 4 1591113627957644869651055697692144 8144125914327000190583460036377103 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1961)))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1397)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1877))) (core 1267)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (core 1993)) (core 1993))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1961))) (fork 10 8 (fork 10 9 (degree 10) (core 1961)) (edges 1467))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1893)) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1877))) (core 1465)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1397)) (core 1465))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1753)) (edges 1467)) (core 1267)) (edges 1275))))), by decide +kernel⟩
private theorem piece168 : Settled 4 6783410486492472498181556321879536 2951829055792172562052959412189711 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1989))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1989))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1989))) (fork 10 8 (fork 10 9 (degree 10) (core 1957)) (core 1989))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1893)) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1877))) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1493))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1397)) (core 1989))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (edges 1399)) (core 1267)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1341)) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341)) (core 1989))) (core 1341)) (core 1341))), by decide +kernel⟩
private theorem piece169 : Settled 4 1591113627957644869651055697692144 2951829055792172562052959412189711 :=
  merge 4 1591113627957644869651055697692144 2951829055792172562052959412189711 10 2 piece167 piece168
private theorem piece170 : Settled 4 4187262057225058683916303864399344 355680626524758747787711245482511 :=
  ⟨(fork 10 2 (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1987))) (fork 10 7 (fork 10 8 (degree 10) (core 1987)) (fork 10 8 (fork 10 9 (degree 10) (edges 1751)) (core 1987)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1955))) (core 1267)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1955)) (core 1507)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1747))) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1459))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1987)) (edges 1271))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (edges 1399)) (core 1267)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (core 1211)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (core 1987)) (core 1211))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1955)) (core 1962)) (core 1211)) (edges 1275))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (edges 1467)) (core 1211)) (core 1754)) (edges 1275)))) (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1987))) (core 1143)) (core 1143)) (core 1143)) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1341)) (core 1211)) (core 1143)) (core 1143)) (core 1143)))), by decide +kernel⟩
private theorem piece171 : Settled 4 1591113627957644869651055697692144 355680626524758747787711245482511 :=
  merge 4 1591113627957644869651055697692144 355680626524758747787711245482511 10 1 piece169 piece170
private theorem piece172 : Settled 4 293039413323937962518431615386096 355680626524758747787711245482511 :=
  merge 4 293039413323937962518431615386096 355680626524758747787711245482511 10 0 piece166 piece171
private theorem piece173 : Settled 4 130621680169696070451666517197296 355680626524758747787711245482511 :=
  merge 4 130621680169696070451666517197296 355680626524758747787711245482511 8 9 piece159 piece172
private theorem piece174 : Settled 4 49491964383836933419610330857968 355680626524758747787711245482511 :=
  merge 4 49491964383836933419610330857968 355680626524758747787711245482511 7 9 piece158 piece173
private theorem piece175 : Settled 4 49452311616953573582679968285168 355680626524758747787711245482511 :=
  merge 4 49452311616953573582679968285168 355680626524758747787711245482511 7 8 piece157 piece174
private theorem piece176 : Settled 4 8887492371871300871828304003568 355680626524758747787711245482511 :=
  merge 4 8887492371871300871828304003568 355680626524758747787711245482511 6 9 piece156 piece175
private theorem piece177 : Settled 4 8907299431389332887705270845936 355660819465240715771834278640143 :=
  ⟨(fork 6 9 (degree 9) (degree 6)), by decide +kernel⟩
private theorem piece178 : Settled 4 8887492371871300871828304003568 355660819465240715771834278640143 :=
  merge 4 8887492371871300871828304003568 355660819465240715771834278640143 6 8 piece176 piece177
private theorem piece179 : Settled 4 8887482691020010989055615926768 355660819465240715771834278640143 :=
  merge 4 8887482691020010989055615926768 355660819465240715771834278640143 6 7 piece155 piece178
private theorem piece180 : Settled 4 29169892294690128157076576764400 335378409861570598603813317802511 :=
  ⟨(degree 5), by decide +kernel⟩
private theorem piece181 : Settled 4 8887482691020010989055615926768 335378409861570598603813317802511 :=
  merge 4 8887482691020010989055615926768 335378409861570598603813317802511 5 9 piece179 piece180
private theorem piece182 : Settled 4 8877579170696504574819568157168 335378409861570598603813317802511 :=
  merge 4 8877579170696504574819568157168 335378409861570598603813317802511 5 8 piece154 piece181
private theorem piece183 : Settled 4 8877584006404394719354694369776 355690534890225653940184855116303 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece184 : Settled 4 8897391065922426735231661212144 396235547075789894635159552555535 :=
  ⟨(degree 6), by decide +kernel⟩
private theorem piece185 : Settled 4 49462210311004699446083325493744 355710380597590981761238250846735 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece186 : Settled 4 49501863077888059283013688066544 436800443616566758956364074613263 :=
  ⟨(degree 7), by decide +kernel⟩
private theorem piece187 : Settled 4 130631578863747196315069874405872 518088460984949513991072986462735 :=
  ⟨(degree 8), by decide +kernel⟩
private theorem piece188 : Settled 4 293049312017989088381834972594672 9442190230266655971852680761474575 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (degree 10) (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2019)))))) (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 2003))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1995))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (core 1401)) (fork 10 8 (fork 10 9 (degree 10) (core 1658)) (core 1401))))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (core 1884)) (core 1497))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1465)) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1465))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267)))))), by decide +kernel⟩
private theorem piece189 : Settled 4 5485346170552816716912335596782064 4249893371731828343322180137287183 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1964))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1509)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1461))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1879))) (fork 10 8 (fork 10 9 (degree 10) (core 1718)) (core 1461)))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1965)))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1885))) (core 1996))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1964)) (core 1964)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1509)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1884)) (fork 10 8 (fork 10 9 (degree 10) (core 1718)) (core 1461))) (core 1884)) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (core 1964)) (core 1884))))), by decide +kernel⟩
private theorem piece190 : Settled 4 293049312017989088381834972594672 4249893371731828343322180137287183 :=
  merge 4 293049312017989088381834972594672 4249893371731828343322180137287183 10 2 piece188 piece189
private theorem piece191 : Settled 4 2889197741285402902647083139301872 6846041800999242157587432594767375 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1962))) (fork 10 7 (fork 10 8 (degree 10) (core 1507)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1491))) (fork 10 7 (fork 10 8 (degree 10) (core 1878)) (core 1267))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1654))) (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1491))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1507)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (core 1994)) (core 1994))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1962)) (fork 10 8 (fork 10 9 (degree 10) (edges 1723)) (core 1962))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1507)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1882)) (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1491))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1722)) (core 1878)) (core 1267))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1465)) (edges 1275)) (edges 1275))))), by decide +kernel⟩
private theorem piece192 : Settled 4 8081494599820230531177583763489264 1653744942464414529056931970579983 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1990))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1879))) (core 1990))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1958)) (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1958))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1507)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1878)) (fork 10 8 (fork 10 9 (degree 10) (core 1718)) (core 1491))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (edges 1655)) (core 1878)) (core 1267))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (edges 1271)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1598))) (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1990))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1994)) (core 1990))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1958)) (core 1964)) (edges 1662))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1878)) (edges 1726)) (core 1884)) (edges 1662)))), by decide +kernel⟩
private theorem piece193 : Settled 4 2889197741285402902647083139301872 1653744942464414529056931970579983 :=
  merge 4 2889197741285402902647083139301872 1653744942464414529056931970579983 10 2 piece191 piece192
private theorem piece194 : Settled 4 293049312017989088381834972594672 1653744942464414529056931970579983 :=
  merge 4 293049312017989088381834972594672 1653744942464414529056931970579983 10 1 piece190 piece193
private theorem piece195 : Settled 4 1591123526651695995514459054900720 8144116015632949064720056679168527 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (degree 10) (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1991))))) (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1961)))) (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1465))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1877))) (core 1267))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1397))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1397)) (core 1267))))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1963)))) (fork 10 7 (fork 10 8 (degree 10) (core 1993)) (core 1993))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1961))) (fork 10 8 (fork 10 9 (degree 10) (core 1961)) (edges 1467))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1465)) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1465))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1877)) (core 1465)) (core 1267))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1881)) (core 1397)) (edges 1275)) (edges 1275))))), by decide +kernel⟩
private theorem piece196 : Settled 4 6783420385186523624044959679088112 2951819157098121436189556054981135 :=
  ⟨(fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1989))) (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (edges 1879))) (core 1989))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1397)) (fork 10 8 (fork 10 9 (degree 10) (core 1957)) (core 1397))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1397)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1877))) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1461))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1877)) (edges 1399)) (core 1267))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1877)) (core 1397)) (edges 1271)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (core 1341)) (fork 10 8 (fork 10 9 (degree 10) (core 1989)) (core 1341))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1993)) (core 1341)) (core 1989))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1957)) (core 1341)) (core 1964)) (edges 1405))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1877)) (core 1341)) (edges 1469)) (core 1884)) (edges 1405)))), by decide +kernel⟩
private theorem piece197 : Settled 4 1591123526651695995514459054900720 2951819157098121436189556054981135 :=
  merge 4 1591123526651695995514459054900720 2951819157098121436189556054981135 10 2 piece195 piece196
private theorem piece198 : Settled 4 4187271955919109809779707221607920 355670727830707621924307888273935 :=
  ⟨(fork 10 2 (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (degree 10) (fork 10 8 (degree 10) (core 1987))) (fork 10 7 (fork 10 8 (degree 10) (core 1987)) (core 1267))) (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1955))) (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1987))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1763)) (core 1507)) (core 1267)))) (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1875))) (fork 10 8 (fork 10 9 (degree 10) (core 1747)) (core 1491))) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1987)) (core 1267))) (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1654)) (core 1397)) (edges 1271)) (edges 1271)))) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (core 1211)) (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1987)) (core 1211))) (core 1211)) (core 1211))) (fork 10 3 (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (degree 10) (fork 10 9 (degree 10) (core 1987))) (fork 10 8 (fork 10 9 (degree 10) (core 1987)) (core 1987))) (core 1143)) (core 1143)) (core 1143)) (fork 10 4 (fork 10 5 (fork 10 6 (fork 10 7 (fork 10 8 (fork 10 9 (degree 10) (core 1598)) (core 1341)) (core 1211)) (core 1143)) (core 1143)) (core 1143)))), by decide +kernel⟩
private theorem piece199 : Settled 4 1591123526651695995514459054900720 355670727830707621924307888273935 :=
  merge 4 1591123526651695995514459054900720 355670727830707621924307888273935 10 1 piece197 piece198
private theorem piece200 : Settled 4 293049312017989088381834972594672 355670727830707621924307888273935 :=
  merge 4 293049312017989088381834972594672 355670727830707621924307888273935 10 0 piece194 piece199
private theorem piece201 : Settled 4 130631578863747196315069874405872 355670727830707621924307888273935 :=
  merge 4 130631578863747196315069874405872 355670727830707621924307888273935 8 9 piece187 piece200
private theorem piece202 : Settled 4 49501863077888059283013688066544 355670727830707621924307888273935 :=
  merge 4 49501863077888059283013688066544 355670727830707621924307888273935 7 9 piece186 piece201
private theorem piece203 : Settled 4 49462210311004699446083325493744 355670727830707621924307888273935 :=
  merge 4 49462210311004699446083325493744 355670727830707621924307888273935 7 8 piece185 piece202
private theorem piece204 : Settled 4 8897391065922426735231661212144 355670727830707621924307888273935 :=
  merge 4 8897391065922426735231661212144 355670727830707621924307888273935 6 9 piece184 piece203
private theorem piece205 : Settled 4 8877584006404394719354694369776 355670727830707621924307888273935 :=
  merge 4 8877584006404394719354694369776 355670727830707621924307888273935 6 8 piece183 piece204
private theorem piece206 : Settled 4 8877593687255684602127382446576 355670718149856332041535200197135 :=
  ⟨(fork 6 8 (degree 8) (fork 6 9 (degree 9) (degree 6))), by decide +kernel⟩
private theorem piece207 : Settled 4 8877584006404394719354694369776 355670718149856332041535200197135 :=
  merge 4 8877584006404394719354694369776 355670718149856332041535200197135 6 7 piece205 piece206
private theorem piece208 : Settled 4 29159993610074511887375655207408 335388308546186214873514239359503 :=
  ⟨(degree 5), by decide +kernel⟩
private theorem piece209 : Settled 4 8877584006404394719354694369776 335388308546186214873514239359503 :=
  merge 4 8877584006404394719354694369776 335388308546186214873514239359503 5 9 piece207 piece208
private theorem piece210 : Settled 4 8887487526727901133590742139376 335378405025862708459278191589903 :=
  ⟨(degree 5), by decide +kernel⟩
private theorem piece211 : Settled 4 8877584006404394719354694369776 335378405025862708459278191589903 :=
  merge 4 8877584006404394719354694369776 335378405025862708459278191589903 5 8 piece209 piece210
private theorem piece212 : Settled 4 8877579170696504574819568157168 335378405025862708459278191589903 :=
  merge 4 8877579170696504574819568157168 335378405025862708459278191589903 5 7 piece182 piece211
private theorem piece213 : Settled 4 8877579173059993659263604457968 335378405023499219374834155289103 :=
  ⟨(fork 5 7 (fork 5 8 (fork 5 9 (fork 6 7 (degree 7) (fork 6 8 (degree 8) (degree 6))) (degree 5)) (degree 5)) (degree 5)), by decide +kernel⟩
private theorem piece214 : Settled 4 8877579170696504574819568157168 335378405023499219374834155289103 :=
  merge 4 8877579170696504574819568157168 335378405023499219374834155289103 5 6 piece212 piece213
private theorem piece215 : Settled 4 19018783972522348793992448541168 325237200221673375155661274905103 :=
  ⟨(degree 4), by decide +kernel⟩
private theorem piece216 : Settled 4 8877579170696504574819568157168 325237200221673375155661274905103 :=
  merge 4 8877579170696504574819568157168 325237200221673375155661274905103 4 9 piece214 piece215
private theorem piece217 : Settled 4 8882530930853650599518792024560 325232248461516229130962051037711 :=
  ⟨(degree 4), by decide +kernel⟩
private theorem piece218 : Settled 4 8877579170696504574819568157168 325232248461516229130962051037711 :=
  merge 4 8877579170696504574819568157168 325232248461516229130962051037711 4 8 piece216 piece217
private theorem piece219 : Settled 4 8877581588548146055877731254768 325232246043664587649903887940111 :=
  ⟨(degree 4), by decide +kernel⟩
private theorem piece220 : Settled 4 8877579170696504574819568157168 325232246043664587649903887940111 :=
  merge 4 8877579170696504574819568157168 325232246043664587649903887940111 4 7 piece218 piece219
private theorem piece221 : Settled 4 8877579169515911828202250011120 325232246043664587649903887940111 :=
  merge 4 8877579169515911828202250011120 325232246043664587649903887940111 4 6 piece127 piece220
private theorem piece222 : Settled 4 8877579169515334804499993166320 325232246043664587649903887940111 :=
  merge 4 8877579169515334804499993166320 325232246043664587649903887940111 4 5 piece28 piece221
private theorem piece223 : Settled 4 3806976768602417194115133833712 325232246043664587649903887940111 :=
  merge 4 3806976768602417194115133833712 325232246043664587649903887940111 3 9 piece21 piece222
private theorem piece224 : Settled 4 3804500888523846431366312329712 325232246043664587649903887940111 :=
  merge 4 3804500888523846431366312329712 325232246043664587649903887940111 3 8 piece20 piece223
private theorem piece225 : Settled 4 3804499679598026815637625995760 325232246043664587649903887940111 :=
  merge 4 3804499679598026815637625995760 325232246043664587649903887940111 3 7 piece19 piece224
private theorem piece226 : Settled 4 3804499680188322626546087461360 325234723132078682217472934312463 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece227 : Settled 4 3806975560266893389294908965360 330302849652913029065108972141071 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece228 : Settled 4 8877577961179810999679768297968 325232247252000688478426369653263 :=
  ⟨(fork 4 6 (fork 4 7 (fork 4 8 (degree 4) (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (degree 7) (lex 7 4 5)) (lex 6 4 5)))) (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 7) (lex 7 5 6)))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (degree 9))))) (fork 6 8 (degree 8) (lex 8 4 6)))) (lex 8 4 5))) (lex 6 4 5))) (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 7) (lex 7 5 6)))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 997) (degree 8)))))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 8) (fork 7 9 (fork 8 9 (degree 8) (core 997)) (degree 7)))) (lex 8 5 6)))) (fork 5 9 (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (degree 8)))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 981))) (fork 7 9 (degree 9) (degree 7)))) (fork 6 9 (degree 9) (degree 6)))) (degree 5)))) (lex 6 4 5)) (degree 4)))) (lex 4 5 6)), by decide +kernel⟩
private theorem piece229 : Settled 4 8877577961180388023382025142768 325232247252000111454724112808463 :=
  ⟨(fork 4 6 (fork 4 7 (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (degree 7) (lex 7 4 5)) (lex 6 4 5))) (fork 4 9 (fork 5 6 (fork 5 7 (degree 7) (lex 7 4 5)) (lex 6 4 5)) (degree 4))) (fork 4 8 (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 7) (fork 6 8 (degree 8) (fork 6 9 (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 381)))) (degree 6))))) (fork 5 9 (fork 6 7 (degree 7) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 638))))) (fork 6 9 (degree 9) (degree 6)))) (degree 5))) (fork 5 8 (fork 5 9 (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 381)))))) (fork 6 8 (degree 8) (fork 6 9 (degree 9) (degree 6)))) (degree 5)) (degree 5))) (lex 6 4 5)) (degree 4)) (degree 4))) (fork 4 7 (fork 4 8 (fork 4 9 (fork 5 6 (fork 5 7 (degree 7) (fork 5 8 (fork 5 9 (fork 6 7 (degree 7) (fork 6 8 (degree 8) (degree 6))) (degree 5)) (degree 5))) (fork 5 7 (degree 7) (degree 5))) (degree 4)) (degree 4)) (degree 4))), by decide +kernel⟩
private theorem piece230 : Settled 4 8877577961179810999679768297968 325232247252000111454724112808463 :=
  merge 4 8877577961179810999679768297968 325232247252000111454724112808463 4 5 piece228 piece229
private theorem piece231 : Settled 4 3806975560266893389294908965360 325232247252000111454724112808463 :=
  merge 4 3806975560266893389294908965360 325232247252000111454724112808463 3 9 piece227 piece230
private theorem piece232 : Settled 4 3804499680188322626546087461360 325232247252000111454724112808463 :=
  merge 4 3804499680188322626546087461360 325232247252000111454724112808463 3 8 piece226 piece231
private theorem piece233 : Settled 4 3804500889114142242274773795312 325232246043074291838995426474511 :=
  ⟨(lex 7 2 3), by decide +kernel⟩
private theorem piece234 : Settled 4 3804499680188322626546087461360 325232246043074291838995426474511 :=
  merge 4 3804499680188322626546087461360 325232246043074291838995426474511 3 7 piece232 piece233
private theorem piece235 : Settled 4 3804499679598026815637625995760 325232246043074291838995426474511 :=
  merge 4 3804499679598026815637625995760 325232246043074291838995426474511 3 6 piece225 piece234
private theorem piece236 : Settled 4 3804499679597738584986596377072 325232246043074291838995426474511 :=
  merge 4 3804499679597738584986596377072 325232246043074291838995426474511 3 5 piece18 piece235
private theorem piece237 : Settled 4 3804499679597738444111669068272 325232246043074291838995426474511 :=
  merge 4 3804499679597738444111669068272 325232246043074291838995426474511 3 4 piece17 piece236
private theorem piece238 : Settled 4 1269198479141279641116115173872 325232246043074291838995426474511 :=
  merge 4 1269198479141279641116115173872 325232246043074291838995426474511 2 9 piece16 piece237
private theorem piece239 : Settled 4 1267960539101994260840142307824 325232246043074291838995426474511 :=
  merge 4 1267960539101994260840142307824 325232246043074291838995426474511 2 8 piece15 piece238
private theorem piece240 : Settled 4 1267961143564904068155266531824 327768784579107126214951829010959 :=
  ⟨(degree 2), by decide +kernel⟩
private theorem piece241 : Settled 4 3803262344021362871150820426224 325233483378650667552831202425359 :=
  ⟨(fork 3 5 (degree 3) (lex 3 4 5)), by decide +kernel⟩
private theorem piece242 : Settled 4 3803262344021363012025747735024 325233483378650955642607304735247 :=
  ⟨(fork 3 6 (degree 3) (lex 3 5 6)), by decide +kernel⟩
private theorem piece243 : Settled 4 3803262344021651242676777353712 325233483379240963222864736582159 :=
  ⟨(fork 3 7 (degree 3) (lex 3 6 7)), by decide +kernel⟩
private theorem piece244 : Settled 4 3803262344611947053585238819312 325235960467655057790433782954511 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece245 : Settled 4 3805738224690517816334060323312 330304086988489404638069820783119 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece246 : Settled 4 8876340625603435426718919655920 325233484587577064051387218295311 :=
  ⟨(fork 4 6 (fork 4 7 (fork 4 8 (degree 4) (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 7) (lex 7 4 6)))) (lex 7 4 5)) (lex 6 4 5)))) (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (degree 9))))) (lex 7 5 6)))) (fork 5 8 (degree 8) (lex 8 4 5))) (lex 6 4 5))) (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 995) (degree 8)))))) (lex 7 5 6)))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 8) (fork 7 9 (fork 8 9 (degree 8) (core 995)) (degree 7))))) (fork 6 8 (degree 8) (lex 8 5 6)))) (fork 5 9 (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 979))) (fork 7 9 (degree 9) (degree 7))))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 8) (degree 7))) (fork 6 9 (degree 9) (degree 6)))) (degree 5)))) (lex 6 4 5)) (degree 4)))) (lex 4 5 6)), by decide +kernel⟩
private theorem piece247 : Settled 4 8876340625604012450421176500720 325233484587576487027684961450511 :=
  ⟨(fork 4 6 (fork 4 7 (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 8) (lex 8 4 5)) (lex 7 4 5)) (lex 6 4 5))) (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 7) (fork 6 8 (degree 8) (fork 6 9 (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 247)))) (degree 6))))) (fork 5 9 (fork 6 7 (degree 7) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 247))))) (fork 6 9 (degree 9) (degree 6)))) (degree 5))) (lex 7 4 5)) (lex 6 4 5)) (degree 4))) (fork 4 8 (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 8) (fork 5 9 (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 638)))))) (fork 6 8 (degree 8) (fork 6 9 (degree 9) (degree 6)))) (degree 5))) (fork 5 8 (degree 8) (degree 5))) (lex 6 4 5)) (degree 4)) (degree 4))) (fork 4 7 (fork 4 8 (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 8) (fork 5 9 (fork 6 7 (degree 7) (lex 7 5 6)) (degree 5))) (fork 5 8 (degree 8) (degree 5))) (fork 5 7 (fork 5 8 (degree 8) (degree 5)) (degree 5))) (degree 4)) (degree 4)) (degree 4))), by decide +kernel⟩
private theorem piece248 : Settled 4 8876340625603435426718919655920 325233484587576487027684961450511 :=
  merge 4 8876340625603435426718919655920 325233484587576487027684961450511 4 5 piece246 piece247
private theorem piece249 : Settled 4 3805738224690517816334060323312 325233484587576487027684961450511 :=
  merge 4 3805738224690517816334060323312 325233484587576487027684961450511 3 9 piece245 piece248
private theorem piece250 : Settled 4 3803262344611947053585238819312 325233484587576487027684961450511 :=
  merge 4 3803262344611947053585238819312 325233484587576487027684961450511 3 8 piece244 piece249
private theorem piece251 : Settled 4 3803263553537766669313925153264 325233483378650667411956275116559 :=
  ⟨(fork 3 8 (fork 3 9 (degree 3) (fork 4 5 (fork 4 6 (fork 4 7 (fork 4 8 (degree 4) (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (degree 9))))) (lex 7 4 6)))) (lex 5 6 7)) (lex 6 4 5)))) (lex 4 5 7)) (lex 4 5 6)) (fork 4 6 (fork 4 7 (fork 4 8 (degree 8) (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 8) (fork 5 9 (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 638)))))) (fork 6 8 (degree 8) (fork 6 9 (degree 9) (degree 6)))) (degree 5))) (lex 5 6 7)) (lex 6 4 5)) (degree 4))) (lex 4 6 7)) (fork 4 7 (fork 4 8 (degree 8) (degree 4)) (degree 4))))) (lex 8 1 3)), by decide +kernel⟩
private theorem piece252 : Settled 4 3803262344611947053585238819312 325233483378650667411956275116559 :=
  merge 4 3803262344611947053585238819312 325233483378650667411956275116559 3 7 piece250 piece251
private theorem piece253 : Settled 4 3803262344021651242676777353712 325233483378650667411956275116559 :=
  merge 4 3803262344021651242676777353712 325233483378650667411956275116559 3 6 piece243 piece252
private theorem piece254 : Settled 4 3803262344021363012025747735024 325233483378650667411956275116559 :=
  merge 4 3803262344021363012025747735024 325233483378650667411956275116559 3 5 piece242 piece253
private theorem piece255 : Settled 4 3803262344021362871150820426224 325233483378650667411956275116559 :=
  merge 4 3803262344021362871150820426224 325233483378650667411956275116559 3 4 piece241 piece254
private theorem piece256 : Settled 4 1267961143564904068155266531824 325233483378650667411956275116559 :=
  merge 4 1267961143564904068155266531824 325233483378650667411956275116559 2 9 piece240 piece255
private theorem piece257 : Settled 4 1269199083604189448431239397872 325232245438611382031680302250511 :=
  ⟨(lex 8 1 2), by decide +kernel⟩
private theorem piece258 : Settled 4 1267961143564904068155266531824 325232245438611382031680302250511 :=
  merge 4 1267961143564904068155266531824 325232245438611382031680302250511 2 8 piece256 piece257
private theorem piece259 : Settled 4 1267960539101994260840142307824 325232245438611382031680302250511 :=
  merge 4 1267960539101994260840142307824 325232245438611382031680302250511 2 7 piece239 piece258
private theorem piece260 : Settled 4 1267960538806846355660521046512 325232245438611382031680302250511 :=
  merge 4 1267960538806846355660521046512 325232245438611382031680302250511 2 6 piece14 piece259
private theorem piece261 : Settled 4 1267960538806702240472310972912 325232245438611382031680302250511 :=
  merge 4 1267960538806702240472310972912 325232245438611382031680302250511 2 5 piece13 piece260
private theorem piece262 : Settled 4 1267960538806702170103499686384 325232245438611382031680302250511 :=
  merge 4 1267960538806702170103499686384 325232245438611382031680302250511 2 4 piece12 piece261
private theorem piece263 : Settled 4 1267960538806702170137892979184 325232245438611382031645908957711 :=
  ⟨(low 2 3), by decide +kernel⟩
private theorem piece264 : Settled 4 1267960538806702170103499686384 325232245438611382031645908957711 :=
  merge 4 1267960538806702170103499686384 325232245438611382031645908957711 2 3 piece262 piece263
private theorem piece265 : Settled 4 309938578472768606795432432 325232245438611382031645908957711 :=
  merge 4 309938578472768606795432432 325232245438611382031645908957711 1 9 piece11 piece264
private theorem piece266 : Settled 4 928908598115458744245518832 326499277068819968813408367704591 :=
  ⟨(fork 2 5 (degree 2) (lex 2 4 5)), by decide +kernel⟩
private theorem piece267 : Settled 4 928908598115529113056805360 326499277068820112858227766491663 :=
  ⟨(fork 2 6 (degree 2) (lex 2 5 6)), by decide +kernel⟩
private theorem piece268 : Settled 4 928908598259644301266878960 326499277069115116648219177679375 :=
  ⟨(fork 2 7 (degree 2) (lex 2 6 7)), by decide +kernel⟩
private theorem piece269 : Settled 4 928908893407549480888140272 326499277673282878550354680642063 :=
  ⟨(fork 2 8 (degree 2) (lex 2 7 8)), by decide +kernel⟩
private theorem piece270 : Settled 4 929513356317356796012364272 329035816209315712926311083178511 :=
  ⟨(degree 2), by decide +kernel⟩
private theorem piece271 : Settled 4 2536230713812776159791566258672 326500515008859254264190456592911 :=
  ⟨(fork 3 5 (degree 3) (lex 3 4 5)), by decide +kernel⟩
private theorem piece272 : Settled 4 2536230713812776300666493567472 326500515008859542353966558902799 :=
  ⟨(fork 3 6 (degree 3) (lex 3 5 6)), by decide +kernel⟩
private theorem piece273 : Settled 4 2536230713813064531317523186160 326500515009449549934223990749711 :=
  ⟨(fork 3 7 (degree 3) (lex 3 6 7)), by decide +kernel⟩
private theorem piece274 : Settled 4 2536230714403360342225984651760 326502992097863644501793037122063 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece275 : Settled 4 2538706594481931104974806155760 331571118618697991349429074950671 :=
  ⟨(degree 3), by decide +kernel⟩
private theorem piece276 : Settled 4 7609308995394848715359665488368 326500516217785650762746472462863 :=
  ⟨(fork 4 6 (fork 4 7 (fork 4 8 (degree 4) (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (degree 7) (lex 7 4 6)))) (lex 7 4 5)) (lex 6 4 5)))) (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 997) (degree 8)))))) (lex 7 5 6)))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 8) (fork 7 9 (fork 8 9 (degree 8) (core 981)) (degree 7))))) (fork 6 8 (degree 8) (lex 8 4 6)))) (lex 8 4 5))) (lex 6 4 5))) (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (degree 8)))) (lex 7 5 6)))) (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 995))) (fork 7 9 (degree 9) (degree 7))))) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 8) (degree 7))) (lex 8 5 6)))) (fork 5 9 (degree 9) (degree 5)))) (lex 6 4 5)) (degree 4)))) (lex 4 5 6)), by decide +kernel⟩
private theorem piece277 : Settled 4 7609308995395425739061922333168 326500516217785073739044215618063 :=
  ⟨(fork 4 6 (fork 4 7 (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 7) (fork 6 8 (degree 8) (fork 6 9 (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 247)))) (degree 6))))) (lex 8 4 5)) (lex 7 4 5)) (lex 6 4 5))) (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 7) (fork 6 8 (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 247))))) (fork 6 9 (degree 9) (degree 6))))) (fork 5 9 (degree 9) (degree 5))) (lex 7 4 5)) (lex 6 4 5)) (degree 4))) (fork 4 8 (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 379)))))) (fork 6 8 (degree 8) (fork 6 9 (degree 9) (degree 6))))) (fork 5 9 (degree 9) (degree 5))) (fork 5 8 (fork 5 9 (degree 9) (degree 5)) (degree 5))) (lex 6 4 5)) (degree 4)) (degree 4))) (fork 4 7 (fork 4 8 (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (degree 7) (lex 7 5 6))) (fork 5 9 (degree 9) (degree 5))) (fork 5 8 (fork 5 9 (degree 9) (degree 5)) (degree 5))) (fork 5 7 (fork 5 8 (fork 5 9 (degree 9) (degree 5)) (degree 5)) (degree 5))) (degree 4)) (degree 4)) (degree 4))), by decide +kernel⟩
private theorem piece278 : Settled 4 7609308995394848715359665488368 326500516217785073739044215618063 :=
  merge 4 7609308995394848715359665488368 326500516217785073739044215618063 4 5 piece276 piece277
private theorem piece279 : Settled 4 2538706594481931104974806155760 326500516217785073739044215618063 :=
  merge 4 2538706594481931104974806155760 326500516217785073739044215618063 3 9 piece275 piece278
private theorem piece280 : Settled 4 2536230714403360342225984651760 326500516217785073739044215618063 :=
  merge 4 2536230714403360342225984651760 326500516217785073739044215618063 3 8 piece274 piece279
private theorem piece281 : Settled 4 2536231923329179957954670985712 326500515008859254123315529284111 :=
  ⟨(fork 3 8 (fork 3 9 (degree 3) (fork 4 5 (fork 4 6 (fork 4 7 (fork 4 8 (degree 4) (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (core 885) (degree 8)))))) (lex 7 4 6)))) (lex 5 6 7)) (lex 6 4 5)))) (lex 4 5 7)) (lex 4 5 6)) (fork 4 6 (fork 4 7 (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 8) (lex 8 4 5)) (lex 5 6 7)) (lex 6 4 5))) (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 885)))))) (fork 6 8 (degree 8) (fork 6 9 (degree 9) (degree 6))))) (fork 5 9 (degree 9) (degree 5))) (lex 5 6 7)) (lex 6 4 5)) (degree 4))) (lex 4 6 7)) (fork 4 7 (fork 4 8 (fork 4 9 (fork 5 6 (fork 5 7 (fork 5 8 (degree 8) (fork 5 9 (degree 9) (degree 5))) (fork 5 8 (degree 8) (degree 5))) (fork 5 7 (fork 5 8 (degree 8) (degree 5)) (degree 5))) (degree 4)) (degree 4)) (degree 4))))) (lex 8 2 3)), by decide +kernel⟩
private theorem piece282 : Settled 4 2536230714403360342225984651760 326500515008859254123315529284111 :=
  merge 4 2536230714403360342225984651760 326500515008859254123315529284111 3 7 piece280 piece281
private theorem piece283 : Settled 4 2536230713813064531317523186160 326500515008859254123315529284111 :=
  merge 4 2536230713813064531317523186160 326500515008859254123315529284111 3 6 piece273 piece282
private theorem piece284 : Settled 4 2536230713812776300666493567472 326500515008859254123315529284111 :=
  merge 4 2536230713812776300666493567472 326500515008859254123315529284111 3 5 piece272 piece283
private theorem piece285 : Settled 4 2536230713812776159791566258672 326500515008859254123315529284111 :=
  merge 4 2536230713812776159791566258672 326500515008859254123315529284111 3 4 piece271 piece284
private theorem piece286 : Settled 4 929513356317356796012364272 326500515008859254123315529284111 :=
  merge 4 929513356317356796012364272 326500515008859254123315529284111 2 9 piece270 piece285
private theorem piece287 : Settled 4 2167453395602737071985230320 326499277068819968743039556418063 :=
  ⟨(fork 2 9 (fork 3 4 (fork 3 5 (degree 3) (lex 3 4 5)) (fork 3 5 (fork 3 6 (degree 3) (lex 3 5 6)) (fork 3 6 (fork 3 7 (degree 3) (lex 3 6 7)) (fork 3 7 (fork 3 8 (degree 3) (lex 3 7 8)) (fork 3 8 (fork 3 9 (degree 3) (fork 4 5 (fork 4 6 (fork 4 7 (fork 4 8 (degree 4) (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (degree 5) (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (degree 8)))) (lex 7 4 6)))) (lex 5 6 7)) (lex 6 4 5)))) (lex 4 5 7)) (lex 4 5 6)) (fork 4 6 (fork 4 7 (fork 4 8 (fork 4 9 (degree 4) (fork 5 6 (fork 5 7 (fork 5 8 (fork 5 9 (degree 5) (fork 6 7 (fork 6 8 (degree 6) (fork 6 9 (degree 6) (fork 7 8 (degree 7) (fork 7 9 (degree 7) (fork 8 9 (degree 8) (core 375)))))) (fork 6 8 (degree 8) (fork 6 9 (degree 9) (degree 6))))) (lex 8 4 5)) (lex 5 6 7)) (lex 6 4 5))) (fork 4 9 (degree 9) (degree 4))) (lex 4 6 7)) (fork 4 7 (fork 4 8 (fork 4 9 (degree 9) (degree 4)) (degree 4)) (degree 4))))) (fork 3 9 (degree 9) (degree 3))))))) (degree 2)), by decide +kernel⟩
private theorem piece288 : Settled 4 929513356317356796012364272 326499277068819968743039556418063 :=
  merge 4 929513356317356796012364272 326499277068819968743039556418063 2 8 piece286 piece287
private theorem piece289 : Settled 4 928908893407549480888140272 326499277068819968743039556418063 :=
  merge 4 928908893407549480888140272 326499277068819968743039556418063 2 7 piece269 piece288
private theorem piece290 : Settled 4 928908598259644301266878960 326499277068819968743039556418063 :=
  merge 4 928908598259644301266878960 326499277068819968743039556418063 2 6 piece268 piece289
private theorem piece291 : Settled 4 928908598115529113056805360 326499277068819968743039556418063 :=
  merge 4 928908598115529113056805360 326499277068819968743039556418063 2 5 piece267 piece290
private theorem piece292 : Settled 4 928908598115458744245518832 326499277068819968743039556418063 :=
  merge 4 928908598115458744245518832 326499277068819968743039556418063 2 4 piece266 piece291
private theorem piece293 : Settled 4 928908598115458778638811632 326499277068819968743005163125263 :=
  ⟨(low 2 3), by decide +kernel⟩
private theorem piece294 : Settled 4 928908598115458744245518832 326499277068819968743005163125263 :=
  merge 4 928908598115458744245518832 326499277068819968743005163125263 2 3 piece292 piece293
private theorem piece295 : Settled 4 1268579508826344860240949772784 325231626468591739341508458871311 :=
  ⟨(degree 1), by decide +kernel⟩
private theorem piece296 : Settled 4 928908598115458744245518832 325231626468591739341508458871311 :=
  merge 4 928908598115458744245518832 325231626468591739341508458871311 1 9 piece294 piece295
private theorem piece297 : Settled 4 309938578472768606795432432 325231626468591739341508458871311 :=
  merge 4 309938578472768606795432432 325231626468591739341508458871311 1 8 piece265 piece296
private theorem piece298 : Settled 4 309636347017864949501493744 325231626468591739341508458871311 :=
  merge 4 309636347017864949501493744 325231626468591739341508458871311 1 7 piece10 piece297
private theorem piece299 : Settled 4 309636199443912359824949744 325231626468591739341508458871311 :=
  merge 4 309636199443912359824949744 325231626468591739341508458871311 1 6 piece9 piece298
private theorem piece300 : Settled 4 309636199371854765786956272 325231626468591739341508458871311 :=
  merge 4 309636199371854765786956272 325231626468591739341508458871311 1 5 piece8 piece299
private theorem piece301 : Settled 4 309636199371819581414834672 325231626468591739341508458871311 :=
  merge 4 309636199371819581414834672 325231626468591739341508458871311 1 4 piece7 piece300
private theorem piece302 : Settled 4 309636199371819598594720240 325231626468591739341491278985743 :=
  ⟨(low 1 3), by decide +kernel⟩
private theorem piece303 : Settled 4 309636199371819581414834672 325231626468591739341491278985743 :=
  merge 4 309636199371819581414834672 325231626468591739341491278985743 1 3 piece301 piece302
private theorem piece304 : Settled 4 309636199371819581423231472 325231626468591739341491270588943 :=
  ⟨(low 1 2), by decide +kernel⟩
private theorem piece305 : Settled 4 309636199371819581414834672 325231626468591739341491270588943 :=
  merge 4 309636199371819581414834672 325231626468591739341491270588943 1 2 piece303 piece304
private theorem piece306 : Settled 4 634134936313486520329766437872 324597801168477624640742918985743 :=
  ⟨(degree 0), by decide +kernel⟩
private theorem piece307 : Settled 4 309636199371819581414834672 324597801168477624640742918985743 :=
  merge 4 309636199371819581414834672 324597801168477624640742918985743 0 9 piece305 piece306
private theorem piece308 : Settled 4 151189550474512690053360 324597801168477624640742918985743 :=
  merge 4 151189550474512690053360 324597801168477624640742918985743 0 8 piece6 piece307
private theorem piece309 : Settled 4 73823022684043214960 324597801168477624640742918985743 :=
  merge 4 73823022684043214960 324597801168477624640742918985743 0 7 piece5 piece308
private theorem piece310 : Settled 4 36046389205008432 324597801168477624640742918985743 :=
  merge 4 36046389205008432 324597801168477624640742918985743 0 6 piece4 piece309
private theorem piece311 : Settled 4 17592186044432 324597801168477624640742918985743 :=
  merge 4 17592186044432 324597801168477624640742918985743 0 5 piece3 piece310
private theorem piece312 : Settled 4 0 324597801168477624640742918985743 :=
  merge 4 0 324597801168477624640742918985743 0 4 piece2 piece311
private theorem piece313 : Settled 4 8589934600 324597801168477624640734329051143 :=
  ⟨(low 0 3), by decide +kernel⟩
private theorem piece314 : Settled 4 0 324597801168477624640734329051143 :=
  merge 4 0 324597801168477624640734329051143 0 3 piece312 piece313
private theorem piece315 : Settled 4 4194308 324597801168477624640734324856835 :=
  ⟨(low 0 2), by decide +kernel⟩
private theorem piece316 : Settled 4 0 324597801168477624640734324856835 :=
  merge 4 0 324597801168477624640734324856835 0 2 piece314 piece315
private theorem piece317 : Settled 4 2050 324597801168477624640734324854785 :=
  ⟨(low 0 1), by decide +kernel⟩
private theorem piece318 : Settled 4 0 324597801168477624640734324854785 :=
  merge 4 0 324597801168477624640734324854785 0 1 piece316 piece317
theorem no4 (A : Graph I) : ¬ Valid 4 A := impossible piece318
end BL.Eleven
