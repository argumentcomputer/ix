import LSpec
import IxCCAiur.Compression.PairingPure

/-! # Compiled LSpec Suite for `IxCCAiur.Compression.PairingPure`

Migrated verbatim from inline `#guard` assertions in `PairingPure.lean`. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.PairingPureTests

open KzgWire
open PairingPure

/-! ## Section 12: Cryptographic Ground-Truth `#guard` Suite (`ark-bn254` & `ark-bls12-381`) -/


/-! ### 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS12-381 -/

private def sampleA : Fp12 := mkFp12 2 3 5 7 11 13 17 19 23 29 31 37
private def sampleB : Fp12 := mkFp12 41 43 47 53 59 61 67 71 73 79 83 89
private def sampleC : Fp12 := mkFp12 97 101 103 107 109 113 127 131 137 139 149 151

private def checkTowerLaws (p : PairingParams) : Bool :=
  let q := p.curve.fqMod
  let xi0 := p.xi0
  let u : Fp2 := { c0 := 11 % q, c1 := 17 % q }
  let v : Fp2 := { c0 := 23 % q, c1 := 29 % q }
  let w : Fp2 := { c0 := 31 % q, c1 := 37 % q }
  let ok2 :=
    (fqNeg q 0 == 0) &&
    (fqNeg q (11 % q) == fqNegMod q (11 % q)) &&
    (fp2Mul q u (fp2Inv q u) == fp2One) &&
    (fp2Sqr q u == fp2Mul q u u) &&
    (fp2Mul q (fp2Mul q u v) w == fp2Mul q u (fp2Mul q v w)) &&
    (fp2Mul q u (fp2Add q v w) == fp2Add q (fp2Mul q u v) (fp2Mul q u w)) &&
    (fp2Conj q (fp2Mul q u v) == fp2Mul q (fp2Conj q u) (fp2Conj q v)) &&
    (fp2MulByNonResidue q xi0 u == fp2Mul q u { c0 := xi0, c1 := 1 }) &&
    (fp2Add q u (fp2Neg q u) == fp2Zero) &&
    (fp2Sub q (fp2Add q u v) v == u)
  let f6a : Fp6 := { c0 := u, c1 := v, c2 := w }
  let f6b : Fp6 := { c0 := v, c1 := w, c2 := u }
  let ok6 :=
    (fp6Mul q xi0 f6a (fp6Inv q xi0 f6a) == fp6One) &&
    (fp6Sqr q xi0 f6a == fp6Mul q xi0 f6a f6a) &&
    (fp6MulBy01 q xi0 f6a u v == fp6Mul q xi0 f6a { c0 := u, c1 := v, c2 := fp2Zero }) &&
    (fp6MulBy1 q xi0 f6a v == fp6Mul q xi0 f6a { c0 := fp2Zero, c1 := v, c2 := fp2Zero }) &&
    (fp6Frob3 p f6a == fp6Frob1 p (fp6Frob2 p f6a)) &&
    (fp6Frob2 p (fp6Frob2 p (fp6Frob2 p f6a)) == f6a) &&
    (fp6Frob1 p (fp6Mul q xi0 f6a f6b) == fp6Mul q xi0 (fp6Frob1 p f6a) (fp6Frob1 p f6b))
  let a : Fp12 := { c0 := f6a, c1 := f6b }
  let b : Fp12 := { c0 := f6b, c1 := { c0 := w, c1 := u, c2 := v } }
  let c : Fp12 := { c0 := { c0 := v, c1 := u, c2 := w }, c1 := f6a }
  let ok12 :=
    (fp12Mul q xi0 a (fp12Inv q xi0 a) == fp12One) &&
    (fp12Sqr q xi0 a == fp12Mul q xi0 a a) &&
    (fp12Mul q xi0 (fp12Mul q xi0 a b) c == fp12Mul q xi0 a (fp12Mul q xi0 b c)) &&
    (fp12MulBy034 q xi0 a u v w ==
      fp12Mul q xi0 a { c0 := { c0 := u, c1 := fp2Zero, c2 := fp2Zero }
                        c1 := { c0 := v, c1 := w, c2 := fp2Zero } }) &&
    (fp12MulBy014 q xi0 a u v w ==
      fp12Mul q xi0 a { c0 := { c0 := u, c1 := v, c2 := fp2Zero }
                        c1 := { c0 := fp2Zero, c1 := w, c2 := fp2Zero } }) &&
    (fp12Frob3 p a == fp12Frob1 p (fp12Frob2 p a)) &&
    (fp12Frob3 p (fp12Frob3 p a) == fp12Conj q a) &&
    (fp12Frob1 p (fp12Mul q xi0 a b) == fp12Mul q xi0 (fp12Frob1 p a) (fp12Frob1 p b)) &&
    (fp12Frob2 p (fp12Mul q xi0 a b) == fp12Mul q xi0 (fp12Frob2 p a) (fp12Frob2 p b)) &&
    (fp12Frob3 p (fp12Mul q xi0 a b) == fp12Mul q xi0 (fp12Frob3 p a) (fp12Frob3 p b))
  ok2 && ok6 && ok12


/-! ### 2. `G2` Curve & Twist Generator Checks -/


/-! ### 3. Bit-for-Bit Ground-Truth Match Against `ark-bn254 0.5.0` & `ark-bls12-381 0.5.0` -/

-- Exact `ark_bn254::Bn254::multi_miller_loop([G1], [G2])`
private def arkBn254MlGen : Fp12 :=
  mkFp12
    7839923261617885508987657002451344696432320114614434307852847339179413313131
    12717477091189878191750757105631642814394974815225599372235521871186456047185
    4495351289242968368489443409990120909266958997534941096233383580904652570968
    18260482371840806269258274155140294304605237478103224910052874688449597450291
    1279265302254125767302656014297491966433341127593655239766626748952970630698
    1388121835306334572356808027484473543889687237652069077660202994440235528548
    19852083908929483692825705709699891513888357475021762293723964644225448489959
    19585424606244653125874350451545466165975231973942042158315113677433890127948
    16200718250890395597511978989568765255542844217061356566590841434924851848883
    18471953788557918301135801699439586176981449163871144189161405096649508064561
    17475922307275585000629274569182183704942867998604624902575839562555121108505
    4598062826746979912844329033999650324061844598778337136104700815112494089718

-- Exact `ark_bn254::Bn254::multi_miller_loop([[a]G1, [-ab]G1], [[b]G2, G2])` for a=1234567, b=7654321
private def arkBn254Ml2AB : Fp12 :=
  mkFp12
    13011790729169000921356995020691422957809294107035965878354371218287864965588
    2464191529122886218022644276866030511819461270255594974477580909586629281592
    20766251611241228557909011221283276921083073294049008140211607075570497084117
    21622336817639062215021356864325938594151384656854759546913193861148945747977
    7639558478705952302848357076329159430614375807658231237569363280634781311455
    21511954418440141920859178870561024852961983059985252996879868508480825837891
    5397729440214513521354035985045714425483225714560008334044732576824945435987
    12100446126570364023741986818779259429636597008695738820848857048056431233399
    2011945281265293985832837235165589864263310705298971149013730652901768183206
    11938557297285554719318586762393329562014618930415337757428697081427217070104
    10470449120674282905483200525667426530779123541965902904716227275958988329508
    21487748889676100425302429786814939667591434404276969233251064620320991570657

-- Exact `ark_bls12_381::Bls12_381::multi_miller_loop([G1], [G2])`
private def arkBls12381MlGen : Fp12 :=
  mkFp12
    2082832974237641092700420664926212012601923689321750436277964672672466536406068201391665791157739850107688972746723
    2188998168044730298369128305152617103558675018239082824861291130746754380139617137865114204136019107138471213476851
    2392336401811501404745774377129891330347374745753842119062499171206650384830277273345589160779190732386820480773659
    2633045349740707708071811800161088362676323126630562725433977227413906176602622446132729452955879868723530145381966
    220748764745913447756616354453889028747773582571363238211358562489175229758597385143868154838763104895463695242885
    631781936522367680475545670092627650330243772619608713241745327312228585305293682680521772395066786082446537943839
    1331696699251905410180704770706671086342918940957143356409587882796411629070773603814760989432089851060345349778181
    2344596306628961987025484248373516032661659559588734882325833675660660388259339056457447637116879751070682700499607
    2546534044808734448228467327151204779936667041736650915457913919208182951668421256585932861753262399523238937574278
    3471751334380596922231014636298395844847003886219426491236805320479630385655533623159962318932856265232738790198772
    1685173958410217589186006011054297327645795762812958662649817251938118499431747451147745368068631578852635242391711
    3388308247563799343103555425754048897856489204905093664441072753245169907800054576324061510606358470377904354636815

-- Exact `ark_bls12_381::Bls12_381::multi_miller_loop([[a]G1, [-ab]G1], [[b]G2, G2])` for a=1234567, b=7654321
private def arkBls12381Ml2AB : Fp12 :=
  mkFp12
    3240874310197804661911881611856171828737523996001107340249008394403599079390624360024392942667914903813032583678680
    767719734504837337685143852793198846690800458782674640160031530312037404886223433818824873104481160994228073143306
    2306801583521121377353115672633618682792559459632228637895939710281803558975264906215477500222729139366417273635749
    3332789149802894814896205640760883791983551745837109789901967916604339038243721999045139208171608069826923424229282
    1706017205894272967369630961771660449087984762997653141371910062687326667612917511106334568937718646733070211457484
    1982173703992353757213746515588772851521843071686504922176285816554747983322124247563899653024509760546630189674076
    3229676240603466418074292950971145191821818040713760568166292860684346094129883148631810773506215650963100201429432
    2569764863540091907893020644989563315993844794738484579235339047411050205122506991694375453967457755115110629254323
    3735989603264660242346882341169617184918792761270899918217724640687413578127068235229031009273470748641289110842667
    1171948799101660371934563614067579173960554279021907115442480305792591432391512940472243642306106735647243032394850
    3883407939533057262996686181109535215543135849380059822412761025212508824638253277445311632262607212953900486341698
    288503280625559951875639127825804886045384735389802327636928763255458087668818852727991576490977107304639275419733

private def bnP0AB : G1Point :=
  { x := 5260701971153217998271766165282167317134796743668792602672522694732953126276
    y := 4825124334084439482326934656042154820606002828296494717134849704227696847413
    isInf := 0 }

private def bnQ0AB : G2Point :=
  { x :=
      { c0 := 5429662431327998444524588871484129577439597916341682256162312263537367199432
        c1 := 14034149922221847126241739062830657115173472053134873970260331559661301757434 }
    y :=
      { c0 := 11911708527650426885517571179201187924477332847263552419101105598668477148127
        c1 := 3985162613871310317199713205349226866242092849337398109472157537461646360812 }
    isInf := 0 }

private def bnP1AB : G1Point :=
  { x := 13674220374567792143136402119478748262690646710992366809721271156164470463267
    y := 20357313559113068286415407371972093874122923974059081924707495126153644403733
    isInf := 0 }

private def bnWitnessAB : Fp12 :=
  mkFp12
    7534611045590187447265218351901945461120367592195345704804327961142673434088
    7589055145679365930177747479740493796170100365322492171008990593176573198307
    15079757237246443898405663596661290970263925709198725336199248124275784986492
    18245842547683789768712170021077860143382974546371200708705302925721031289770
    10291614857819399494505401614238469463005062944134071862600728151207611537926
    21573807755089562509790919089494074035354711325140612772852069462536957367772
    854712967294453013731602126282833974428788737121784942745610669655863962445
    9894638458863197386370287393859758061735656448614358899554770050324946930809
    16885232252528456825695767921313218660428936683414102264811435056431917086019
    20360205924195180141740445726852348246270979786482466514394002411207497107448
    7005678217175330466246602651789304708042632397855511600263617117235088026939
    7206113703784450550951731739311410945747294947488764621002330967529172360157

private def bnWitnessTableAB : Fp12 :=
  mkFp12
    8927440168791993930361383509263706368870377684182110211004975909473321755039
    21297791915146303488393865693428065102380603783211904146756706887218431511355
    1790836443471683928375166478474245847534431133230603490815010055630430322595
    17139588382432213857522077743972380257359133883133603353284068903636988422620
    2916934058682611689669416965303785959030110053136662892697105357112205975958
    18269564769175984780234723115147510880656315348309690713728458682248333998749
    7182332527721818069848297932603412171736398527585599649883099649925611116095
    4808781746819489924395150270521122689834817127591608930782260856797221274131
    21711081020534888986770223442272037342090168105857681590258398821227257788118
    8777960327047371525230909632339052293018201009706991415641603571050241979611
    9382862105902724635256696659225261212930517542745323323948162554722558279996
    7293577595589497095411403128587724623952832047943322935889817677724190414216

private def blsP0AB : G1Point :=
  { x := 2692774828344496329302857221881558456687930215547239128764741076961478364983749016898548084741404528993590529237160
    y := 2854663322886649950013803173936538691128363050644696522278545158974587049233023478599735149127378986005097616945785
    isInf := 0 }

private def blsQ0AB : G2Point :=
  { x :=
      { c0 := 1588758840457702647441544296423502352517059201809668935726930959596905950184177688786328175660997440522432299509575
        c1 := 3626570105011496832388020516310481832319472981702556244580781261171801470593791037600355307349809757620153298776413 }
    y :=
      { c0 := 2294474814859042078686954785842783817132638451169326232465977890331827607786150957678454922054692092236713538320186
        c1 := 1528365689840967917276980822189838434517896578947369795205042368120826027515006566675140536824444769116400480884404 }
    isInf := 0 }

private def blsP1AB : G1Point :=
  { x := 2848498605988143773024694891718208784622800276456225343988983382642180643397710894359745881963663669498255765859380
    y := 85779643834639491078973317682294919305596982012268692605377528220784239722338445648458201196126334659634363154411
    isInf := 0 }

private def blsWitnessAB : Fp12 :=
  mkFp12
    3049559761788789418548182105209632547604157781987897996917127743891168182613329492953313660325892234348253490572562
    3420053536932637721195216898121079144349828989518170964181329483767335734855774954805315819543487674055473006131789
    1457509975769951769818105949583701270628665561891251656714059440394098403595477950184917595710908103903373081312213
    3095273247690663996461819008658766448051301024510443806555300660272059818962903038083050115496088222026577078822542
    2597844484521450539565810950066931919111057628523463955276314360134698266829710622787471651226213819815096498908141
    2365987699060640212217204558270412961828839807313915152093945563979043510974077663900302900796385336760570046516256
    3301352808411318628738138398942664023142434995662656300077782745043131854023293749916739767290175075567255744915416
    1763744445189527145540613789560888918622146516727711563133086297881407577230815112348268536055771500170391284818398
    516526377051990387810121652354453801246353420205922811361949944430996872667552109388930308757757554523054734470529
    1856631131630901777053212197470635229336372961663936537449262179324733061917219768256865832424766638733688113960389
    3712234709775805943396211087507280264457638837711330057393112028255160677950543129810900279552218374578777298354911
    3054157647056317057646674317235530894972045333335164354520846283484458953275111673859361700326105844832064956120524

-- Bit-for-bit match against `ark-bn254 0.5.0`

-- Bit-for-bit match against `ark-bls12-381 0.5.0` (both `BitList`, zero-ROM binary, and prepared lines!)

-- Verify every entry in BN254 `w[0..2]` is a genuine `r`-th power (`w[k]^27 == 1`, `27 | (q^12-1)/r`)

/-! ### 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 Words) -/

private def bnPair11 : AffinePairBN254 :=
  encodeAffinePairBN254 radix80 (g1Gen bn254CurveParams) (g1Neg bn254CurveParams (g1Gen bn254CurveParams))
private def bnPairAB : AffinePairBN254 :=
  encodeAffinePairBN254 radix80 bnP0AB bnP1AB
private def bnPairOO : AffinePairBN254 :=
  encodeAffinePairBN254 radix80 g1Inf g1Inf


private def blsPair11 : AffinePairBLS12381 :=
  encodeAffinePairBLS12381 radix80 (g1Gen bls12381CurveParams) (g1Neg bls12381CurveParams (g1Gen bls12381CurveParams))
private def blsPairAB : AffinePairBLS12381 :=
  encodeAffinePairBLS12381 radix80 blsP0AB blsP1AB
private def blsPairOO : AffinePairBLS12381 :=
  encodeAffinePairBLS12381 radix80 g1Inf g1Inf


/-! ### 5. Comprehensive Negative Controls Rejected on BOTH Real BN254 & Real BLS12-381 -/

-- BN254 negative controls:

-- BLS12-381 negative controls:

-- Real BLS12-381 torsion point ON curve y² = x³ + 4 OUTSIDE prime-order G1 subgroup!
private def blsTorsionPoint : G1Point :=
  { x := 4
    y := 1630892974828014537729259858097113969650871260980656934049590190201941782487224876496582135785777461178964897591404
    isInf := 0 }


/-! ### 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative Controls) -/




/-! ### 7. Production Real 381-Bit BLS12-381 `7 × 55`-Bit (`< 2^56`) `#guard` Suite -/

-- Exact constant correspondence with `bls12381PairingParams` & Filecoin `challenge_19`

-- Tier-2 `fq7MulDivModCheck` positive & tampered negative controls

-- Bit-for-bit match of `7 × 55`-bit `millerLoop2L7` against `ark-bls12-381 0.5.0`!

-- Real 381-bit `pairingCheckBLS12381L7` positive controls (`blsPair11`, `blsPairAB`, `blsPairOO`)

-- Real 381-bit `pairingCheckBLS12381L7` negative controls (torsion `(4, y)` & `(0, 2)`, bad witness,
-- off-curve, non-canonical limb, malformed infinity)

-- Real 381-bit Filecoin-anchored `entryPairingCheckBLS12381` & bound `entryTerminalPairingBLS12381`

-- Real 381-bit terminal vector (`bls12_381_terminal_args`): `nat-add-comm` claim digest as the root,
-- accumulator `(A, B) = ([s] tau_F G1, -[s] G1)` under the Filecoin `challenge_19` anchors, arkworks
-- residue witness. Accepted as given; a one-word change to the root digest is rejected.

-- The same vector through the pairing-only flat entry.

-- Parity `#guard`s for `verifyFinalExpMergedBLS12381` & `entryTerminalPairingMergedBLS12381`
-- (positive `(O, O)` control + negative controls: zero `d`, zero `s`, mutated public binding,
-- mutated root claim, stage < 2, torsion `(0, 2)` and `(4, y)`).

def suite : LSpec.Spec := LSpec.describe "PairingPure" do
  LSpec.itCheck "guard_001: 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS" (fun () =>
    checkTowerLaws bn254PairingParams == true
  )
  LSpec.itCheck "guard_002: 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS" (fun () =>
    checkTowerLaws bls12381PairingParams == true
  )
  LSpec.itCheck "guard_003: 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS" (fun () =>
    checkTowerLaws bn254CircuitPairingParams == true
  )
  LSpec.itCheck "guard_004: 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS" (fun () =>
    checkTowerLaws bls12381CircuitPairingParams == true
  )
  LSpec.itCheck "guard_005: 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS" (fun () =>
    fp12Mul bn254Fp 9 sampleA (fp12Inv bn254Fp 9 sampleA) == fp12One
  )
  LSpec.itCheck "guard_006: 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS" (fun () =>
    fp12Mul bls12381Fp 1 sampleA (fp12Inv bls12381Fp 1 sampleA) == fp12One
  )
  LSpec.itCheck "guard_007: 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS" (fun () =>
    fp12Mul bn254Fp 9 (fp12Mul bn254Fp 9 sampleA sampleB) sampleC ==
      fp12Mul bn254Fp 9 sampleA (fp12Mul bn254Fp 9 sampleB sampleC)
  )
  LSpec.itCheck "guard_008: 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS" (fun () =>
    fp12Mul bls12381Fp 1 (fp12Mul bls12381Fp 1 sampleA sampleB) sampleC ==
      fp12Mul bls12381Fp 1 sampleA (fp12Mul bls12381Fp 1 sampleB sampleC)
  )
  LSpec.itCheck "guard_009: 2. `G2` Curve & Twist Generator Checks" (fun () =>
    g2OnTwist bn254PairingParams bn254PairingParams.g2Gen == true
  )
  LSpec.itCheck "guard_010: 2. `G2` Curve & Twist Generator Checks" (fun () =>
    g2OnTwist bls12381PairingParams bls12381PairingParams.g2Gen == true
  )
  LSpec.itCheck "guard_011: 2. `G2` Curve & Twist Generator Checks" (fun () =>
    g2OnTwist bn254CircuitPairingParams bn254CircuitPairingParams.g2Gen == true
  )
  LSpec.itCheck "guard_012: 2. `G2` Curve & Twist Generator Checks" (fun () =>
    g2OnTwist bls12381CircuitPairingParams bls12381CircuitPairingParams.g2Gen == true
  )
  LSpec.itCheck "guard_013: 2. `G2` Curve & Twist Generator Checks" (fun () =>
    g2OnTwist bn254CircuitPairingParams staticBnAnchorQ0 == true
  )
  LSpec.itCheck "guard_014: 2. `G2` Curve & Twist Generator Checks" (fun () =>
    g2OnTwist bls12381CircuitPairingParams staticBlsAnchorQ0 == true
  )
  LSpec.itCheck "guard_015: 2. `G2` Curve & Twist Generator Checks" (fun () =>
    g2ScalarMul bn254CircuitPairingParams.curve.fqMod 51 bn254CircuitPairingParams.g2Gen == staticBnAnchorQ0
  )
  LSpec.itCheck "guard_016: 2. `G2` Curve & Twist Generator Checks" (fun () =>
    g2ScalarMul bls12381CircuitPairingParams.curve.fqMod 161 bls12381CircuitPairingParams.g2Gen == staticBlsAnchorQ0
  )
  LSpec.itCheck "guard_017: Bit-for-bit match against `ark-bn254 0.5.0`" (fun () =>
    millerLoop2 bn254PairingParams bn254AteLoopDigits
      (g1Gen bn254CurveParams) bn254PairingParams.g2Gen g1Inf bn254PairingParams.g2Gen == arkBn254MlGen
  )
  LSpec.itCheck "guard_018: Bit-for-bit match against `ark-bn254 0.5.0`" (fun () =>
    millerLoop2 bn254PairingParams bn254AteLoopDigits
      bnP0AB bnQ0AB bnP1AB bn254PairingParams.g2Gen == arkBn254Ml2AB
  )
  LSpec.itCheck "guard_019: Bit-for-bit match against `ark-bn254 0.5.0`" (fun () =>
    millerLoop2Prepared bn254PairingParams bn254AteLoopDigits
      bnP0AB (precomputeG2Lines bn254PairingParams bn254AteLoopDigits bnQ0AB)
      bnP1AB (precomputeG2Lines bn254PairingParams bn254AteLoopDigits bn254PairingParams.g2Gen) == arkBn254Ml2AB
  )
  LSpec.itCheck "guard_020: Bit-for-bit match against `ark-bls12-381 0.5.0` (both `BitList`, zero-RO" (fun () =>
    millerLoop2 bls12381PairingParams bls12381AteLoopDigits
      (g1Gen bls12381CurveParams) bls12381PairingParams.g2Gen g1Inf bls12381PairingParams.g2Gen == arkBls12381MlGen
  )
  LSpec.itCheck "guard_021: Bit-for-bit match against `ark-bls12-381 0.5.0` (both `BitList`, zero-RO" (fun () =>
    millerLoop2 bls12381PairingParams bls12381AteLoopDigits
      blsP0AB blsQ0AB blsP1AB bls12381PairingParams.g2Gen == arkBls12381Ml2AB
  )
  LSpec.itCheck "guard_022: Bit-for-bit match against `ark-bls12-381 0.5.0` (both `BitList`, zero-RO" (fun () =>
    millerLoop2Binary bls12381PairingParams
      blsP0AB blsQ0AB blsP1AB bls12381PairingParams.g2Gen == arkBls12381Ml2AB
  )
  LSpec.itCheck "guard_023: Bit-for-bit match against `ark-bls12-381 0.5.0` (both `BitList`, zero-RO" (fun () =>
    millerLoop2Prepared bls12381PairingParams bls12381AteLoopDigits
      blsP0AB (precomputeG2Lines bls12381PairingParams bls12381AteLoopDigits blsQ0AB)
      blsP1AB (precomputeG2Lines bls12381PairingParams bls12381AteLoopDigits bls12381PairingParams.g2Gen) == arkBls12381Ml2AB
  )
  LSpec.itCheck "guard_024: Verify every entry in BN254 `w[0..2]` is a genuine `r`-th power (`w[k]^2" (fun () =>
    ((bn254Fp ^ 12 - 1) / bn254Fr) % 27 == 0
  )
  LSpec.itCheck "guard_025: Verify every entry in BN254 `w[0..2]` is a genuine `r`-th power (`w[k]^2" (fun () =>
    fp12Pow bn254Fp 9 6 (fp12OfFp6 bn254ResidueW0) 27 == fp12One
  )
  LSpec.itCheck "guard_026: Verify every entry in BN254 `w[0..2]` is a genuine `r`-th power (`w[k]^2" (fun () =>
    fp12Pow bn254Fp 9 6 (fp12OfFp6 bn254ResidueW1) 27 == fp12One
  )
  LSpec.itCheck "guard_027: Verify every entry in BN254 `w[0..2]` is a genuine `r`-th power (`w[k]^2" (fun () =>
    fp12Pow bn254Fp 9 6 (fp12OfFp6 bn254ResidueW2) 27 == fp12One
  )
  LSpec.itCheck "guard_028: Verify every entry in BN254 `w[0..2]` is a genuine `r`-th power (`w[k]^2" (fun () =>
    fp12Pow bn254Fp 9 6 (fp12OfFp6 bn254ResidueW1) 9 != fp12One
  )
  LSpec.itCheck "guard_029: Verify every entry in BN254 `w[0..2]` is a genuine `r`-th power (`w[k]^2" (fun () =>
    fp12Mul bn254Fp 9 (fp12OfFp6 bn254ResidueW1) (fp12OfFp6 bn254ResidueW1) == fp12OfFp6 bn254ResidueW2
  )
  LSpec.itCheck "guard_030: 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 W" (fun () =>
    pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPair11
      bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 1
  )
  LSpec.itCheck "guard_031: 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 W" (fun () =>
    pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairAB
      bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 1
  )
  LSpec.itCheck "guard_032: 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 W" (fun () =>
    pairingCheckAffineTableBN254 bnPairAB
      bnQ0AB bn254PairingParams.g2Gen bnWitnessTableAB 1 == 1
  )
  LSpec.itCheck "guard_033: 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 W" (fun () =>
    pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairOO
      bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 1
  )
  LSpec.itCheck "guard_034: 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 W" (fun () =>
    pairingCheckAffineBLS12381 bls12381PairingParams blsPair11
      bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 1
  )
  LSpec.itCheck "guard_035: 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 W" (fun () =>
    pairingCheckAffineBLS12381 bls12381PairingParams blsPairAB
      blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 1
  )
  LSpec.itCheck "guard_036: 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 W" (fun () =>
    pairingCheckAffineBLS12381 bls12381PairingParams blsPairOO
      bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 1
  )
  LSpec.itCheck "guard_037: BN254 negative controls:" (fun () =>
      let badPair := encodeAffinePairBN254 radix80 (g1Gen bn254CurveParams)
        (g1Neg bn254CurveParams (g1Double bn254CurveParams (g1Gen bn254CurveParams)))
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits badPair
        bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 0
  )
  LSpec.itCheck "guard_038: BN254 negative controls:" (fun () =>
      let singleInf := encodeAffinePairBN254 radix80 (g1Gen bn254CurveParams) g1Inf
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits singleInf
        bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 0
  )
  LSpec.itCheck "guard_039: BN254 negative controls:" (fun () =>
      let offCurve : AffinePairBN254 :=
        { bnPairAB with a := { bnPairAB.a with y := { bnPairAB.a.y with l0 := bnPairAB.a.y.l0 + 1 } } }
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits offCurve
        bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0
  )
  LSpec.itCheck "guard_040: BN254 negative controls:" (fun () =>
      let badLimb0 : AffinePairBN254 :=
        { bnPairAB with a := { bnPairAB.a with x := { bnPairAB.a.x with l0 := radix80 } } }
      let badTop : AffinePairBN254 :=
        { bnPairAB with a := { bnPairAB.a with x := { bnPairAB.a.x with l3 := 16384 } } }
      let modX : AffinePairBN254 :=
        { bnPairAB with a := { bnPairAB.a with x := toLimb4 bn254Fp } }
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits badLimb0 bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0 &&
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits badTop bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0 &&
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits modX bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0
  )
  LSpec.itCheck "guard_041: BN254 negative controls:" (fun () =>
      let badC : Fp12 :=
        { bnWitnessAB with c0 := { bnWitnessAB.c0 with c0 := { bnWitnessAB.c0.c0 with c0 := bnWitnessAB.c0.c0.c0 + 1 } } }
      let nonCanonC : Fp12 :=
        { bnWitnessAB with c0 := { bnWitnessAB.c0 with c0 := { bnWitnessAB.c0.c0 with c0 := bn254Fp } } }
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairAB bnQ0AB bn254PairingParams.g2Gen badC == 0 &&
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairAB bnQ0AB bn254PairingParams.g2Gen fp12Zero == 0 &&
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairAB bnQ0AB bn254PairingParams.g2Gen nonCanonC == 0
  )
  LSpec.itCheck "guard_042: BN254 negative controls:" (fun () =>
      pairingCheckAffineTableBN254 bnPairAB bnQ0AB bn254PairingParams.g2Gen bnWitnessTableAB 0 == 0 &&
      pairingCheckAffineTableBN254 bnPairAB bnQ0AB bn254PairingParams.g2Gen bnWitnessTableAB 2 == 0 &&
      pairingCheckAffineTableBN254 bnPairAB bnQ0AB bn254PairingParams.g2Gen bnWitnessTableAB 3 == 0
  )
  LSpec.itCheck "guard_043: BN254 negative controls:" (fun () =>
      let infFlag2 : AffinePairBN254 := { bnPairOO with a := { bnPairOO.a with isInf := 2 } }
      let infNonZero : AffinePairBN254 := { bnPairAB with a := { bnPairAB.a with isInf := 1 } }
      let finiteZero : AffinePairBN254 := { bnPairOO with a := { bnPairOO.a with isInf := 0 } }
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits infFlag2 bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 0 &&
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits infNonZero bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0 &&
      pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits finiteZero bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 0
  )
  LSpec.itCheck "guard_044: BLS12-381 negative controls:" (fun () =>
      let badPair := encodeAffinePairBLS12381 radix80 (g1Gen bls12381CurveParams)
        (g1Neg bls12381CurveParams (g1Double bls12381CurveParams (g1Gen bls12381CurveParams)))
      pairingCheckAffineBLS12381 bls12381PairingParams badPair
        bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 0
  )
  LSpec.itCheck "guard_045: BLS12-381 negative controls:" (fun () =>
      let offCurve : AffinePairBLS12381 :=
        { blsPairAB with a := { blsPairAB.a with y := { blsPairAB.a.y with l0 := blsPairAB.a.y.l0 + 1 } } }
      pairingCheckAffineBLS12381 bls12381PairingParams offCurve
        blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0
  )
  LSpec.itCheck "guard_046: BLS12-381 negative controls:" (fun () =>
      let badLimb0 : AffinePairBLS12381 :=
        { blsPairAB with a := { blsPairAB.a with x := { blsPairAB.a.x with l0 := radix80 } } }
      let badTop : AffinePairBLS12381 :=
        { blsPairAB with a := { blsPairAB.a with x := { blsPairAB.a.x with l4 := 2305843009213693952 } } }
      let modX : AffinePairBLS12381 :=
        { blsPairAB with a := { blsPairAB.a with x := toLimb5 bls12381Fp } }
      pairingCheckAffineBLS12381 bls12381PairingParams badLimb0 blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0 &&
      pairingCheckAffineBLS12381 bls12381PairingParams badTop blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0 &&
      pairingCheckAffineBLS12381 bls12381PairingParams modX blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0
  )
  LSpec.itCheck "guard_047: BLS12-381 negative controls:" (fun () =>
      let badC : Fp12 :=
        { blsWitnessAB with c1 := { blsWitnessAB.c1 with c2 := { blsWitnessAB.c1.c2 with c1 := blsWitnessAB.c1.c2.c1 + 1 } } }
      let nonCanonC : Fp12 :=
        { blsWitnessAB with c0 := { blsWitnessAB.c0 with c0 := { blsWitnessAB.c0.c0 with c0 := bls12381Fp } } }
      pairingCheckAffineBLS12381 bls12381PairingParams blsPairAB blsQ0AB bls12381PairingParams.g2Gen badC == 0 &&
      pairingCheckAffineBLS12381 bls12381PairingParams blsPairAB blsQ0AB bls12381PairingParams.g2Gen fp12Zero == 0 &&
      pairingCheckAffineBLS12381 bls12381PairingParams blsPairAB blsQ0AB bls12381PairingParams.g2Gen nonCanonC == 0
  )
  LSpec.itCheck "guard_048: BLS12-381 negative controls:" (fun () =>
      let infFlag2 : AffinePairBLS12381 := { blsPairOO with a := { blsPairOO.a with isInf := 2 } }
      let infNonZero : AffinePairBLS12381 := { blsPairAB with a := { blsPairAB.a with isInf := 1 } }
      let finiteZero : AffinePairBLS12381 := { blsPairOO with a := { blsPairOO.a with isInf := 0 } }
      pairingCheckAffineBLS12381 bls12381PairingParams infFlag2 bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 0 &&
      pairingCheckAffineBLS12381 bls12381PairingParams infNonZero blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0 &&
      pairingCheckAffineBLS12381 bls12381PairingParams finiteZero bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 0
  )
  LSpec.itCheck "guard_049: Real BLS12-381 torsion point ON curve y² = x³ + 4 OUTSIDE prime-order G1" (fun () =>
    g1OnCurve bls12381CurveParams blsTorsionPoint == true
  )
  LSpec.itCheck "guard_050: Real BLS12-381 torsion point ON curve y² = x³ + 4 OUTSIDE prime-order G1" (fun () =>
    g1InSubgroup bls12381PairingParams blsTorsionPoint == false
  )
  LSpec.itCheck "guard_051: Real BLS12-381 torsion point ON curve y² = x³ + 4 OUTSIDE prime-order G1" (fun () =>
    g1InSubgroup bls12381PairingParams (g1Gen bls12381CurveParams) == true
  )
  LSpec.itCheck "guard_052: Real BLS12-381 torsion point ON curve y² = x³ + 4 OUTSIDE prime-order G1" (fun () =>
    g1InSubgroup bls12381PairingParams blsP0AB == true
  )
  LSpec.itCheck "guard_053: Real BLS12-381 torsion point ON curve y² = x³ + 4 OUTSIDE prime-order G1" (fun () =>
      let torsionPair := encodeAffinePairBLS12381 radix80 blsTorsionPoint (g1Neg bls12381CurveParams blsTorsionPoint)
      pairingCheckAffineBLS12381 bls12381PairingParams torsionPair
        bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 0
  )
  LSpec.itCheck "guard_054: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryFp12MulBN254 2 3 5 7 == 1
  )
  LSpec.itCheck "guard_055: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryFp12MulBN254 103 3 5 7 == 0
  )
  LSpec.itCheck "guard_056: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryFp12MulBLS12381 2 3 5 7 == 1
  )
  LSpec.itCheck "guard_057: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryFp12MulBLS12381 727 3 5 7 == 0
  )
  LSpec.itCheck "guard_058: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBN254
      9 3 0 0  2 0 0 0  0
      6 4 0 0  2 1 0 0  0
      50 44 39 60 6 14 98 91 71 49 41 64 == 1
  )
  LSpec.itCheck "guard_059: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBN254
      9 3 0 0  2 0 0 0  0
      6 4 0 0  2 1 0 0  0
      51 44 39 60 6 14 98 91 71 49 41 64 == 0
  )
  LSpec.itCheck "guard_060: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBN254
      9 3 0 0  3 0 0 0  0
      6 4 0 0  2 1 0 0  0
      50 44 39 60 6 14 98 91 71 49 41 64 == 0
  )
  LSpec.itCheck "guard_061: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBN254
      16 3 0 0  2 0 0 0  0
      6 4 0 0  2 1 0 0  0
      50 44 39 60 6 14 98 91 71 49 41 64 == 0
  )
  LSpec.itCheck "guard_062: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBN254
      0 0 0 0  0 0 0 0  1
      0 0 0 0  0 0 0 0  1
      1 0 0 0 0 0 0 0 0 0 0 0 == 1
  )
  LSpec.itCheck "guard_063: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBN254
      0 0 0 0  0 0 0 0  2
      0 0 0 0  0 0 0 0  1
      1 0 0 0 0 0 0 0 0 0 0 0 == 0
  )
  LSpec.itCheck "guard_064: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBLS12381Toy
      1 6 1 0 0  15 11 2 0 0  0
      8 10 1 0 0  14 8 0 0 0  0
      667 411 405 246 357 40 413 516 211 624 429 697 == 1
  )
  LSpec.itCheck "guard_065: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBLS12381Toy
      1 6 1 0 0  15 11 2 0 0  0
      8 10 1 0 0  14 8 0 0 0  0
      668 411 405 246 357 40 413 516 211 624 429 697 == 0
  )
  LSpec.itCheck "guard_066: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBLS12381Toy
      1 6 1 0 0  14 11 2 0 0  0
      8 10 1 0 0  14 8 0 0 0  0
      667 411 405 246 357 40 413 516 211 624 429 697 == 0
  )
  LSpec.itCheck "guard_067: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBLS12381Toy
      16 6 1 0 0  15 11 2 0 0  0
      8 10 1 0 0  14 8 0 0 0  0
      667 411 405 246 357 40 413 516 211 624 429 697 == 0
  )
  LSpec.itCheck "guard_068: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    g1OnCurve bls12381CircuitPairingParams.curve { x := 1, y := 673, isInf := 0 } == true
  )
  LSpec.itCheck "guard_069: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    g1InSubgroup bls12381CircuitPairingParams { x := 1, y := 673, isInf := 0 } == false
  )
  LSpec.itCheck "guard_070: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBLS12381Toy
      1 0 0 0 0  1 10 2 0 0  0
      1 0 0 0 0  6 3 0 0 0  0
      1 0 0 0 0 0 0 0 0 0 0 0 == 0
  )
  LSpec.itCheck "guard_071: 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative C" (fun () =>
    entryPairingCheckBLS12381Toy
      0 0 0 0 0  0 0 0 0 0  1
      0 0 0 0 0  0 0 0 0 0  1
      1 0 0 0 0 0 0 0 0 0 0 0 == 1
  )
  LSpec.itCheck "guard_072: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    ofFqLimb7 bls12381Fp7 == bls12381Fp
  )
  LSpec.itCheck "guard_073: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    ofFqLimb7 bls12381TwoInv7 == bls12381PairingParams.twoInv
  )
  LSpec.itCheck "guard_074: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    ofFqLimb7 bls12381EndoBeta7 == bls12381PairingParams.g1EndoBeta
  )
  LSpec.itCheck "guard_075: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    ofG1L7 bls12381G1GenL7 == g1Gen bls12381CurveParams
  )
  LSpec.itCheck "guard_076: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    ofG2L7 bls12381G2GenL7 == bls12381PairingParams.g2Gen
  )
  LSpec.itCheck "guard_077: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    ofFp2L7 bls12381Frob6C1_1L7 == bls12381PairingParams.frob6C1_1
  )
  LSpec.itCheck "guard_078: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    ofFp2L7 bls12381Frob6C2_1L7 == bls12381PairingParams.frob6C2_1
  )
  LSpec.itCheck "guard_079: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    ofFp2L7 bls12381Frob12C1_1L7 == bls12381PairingParams.frob12C1_1
  )
  LSpec.itCheck "guard_080: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    bls12381XHi * 4294967296 + bls12381XLo == bls12381PairingParams.loopExp
  )
  LSpec.itCheck "guard_081: Exact constant correspondence with `bls12381PairingParams` & Filecoin `c" (fun () =>
    g2OnTwist bls12381PairingParams (ofG2L7 filecoinTauG2L7) == true
  )
  LSpec.itCheck "guard_082: Tier-2 `fq7MulDivModCheck` positive & tampered negative controls" (fun () =>
      let a := bls12381G1GenL7.x
      let b := bls12381G1GenL7.y
      let qr := fq7MulDivMod a b
      fq7MulDivModCheck a b qr == true &&
      ofFqLimb7 qr.r == (bls12381G1X * bls12381G1Y) % bls12381Fp &&
      fq7MulDivModCheck a b { qr with r := { qr.r with l0 := qr.r.l0 + 1 } } == false
  )
  LSpec.itCheck "guard_083: Bit-for-bit match of `7 × 55`-bit `millerLoop2L7` against `ark-bls12-381" (fun () =>
    ofFp12L7 (millerLoop2L7 (toG1L7 blsP0AB) (toG2L7 blsQ0AB) (toG1L7 blsP1AB) bls12381G2GenL7) ==
      arkBls12381Ml2AB
  )
  LSpec.itCheck "guard_084: Real 381-bit `pairingCheckBLS12381L7` positive controls (`blsPair11`, `b" (fun () =>
      let pair11 : AffinePairBLS12381L7 :=
        { a := bls12381G1GenL7, b := toG1L7 (g1Neg bls12381CurveParams (g1Gen bls12381CurveParams)) }
      pairingCheckBLS12381L7 pair11 bls12381G2GenL7 bls12381G2GenL7 fp12L7One == 1
  )
  LSpec.itCheck "guard_085: Real 381-bit `pairingCheckBLS12381L7` positive controls (`blsPair11`, `b" (fun () =>
      let pairAB : AffinePairBLS12381L7 := { a := toG1L7 blsP0AB, b := toG1L7 blsP1AB }
      pairingCheckBLS12381L7 pairAB (toG2L7 blsQ0AB) bls12381G2GenL7 (toFp12L7 blsWitnessAB) == 1
  )
  LSpec.itCheck "guard_086: Real 381-bit `pairingCheckBLS12381L7` positive controls (`blsPair11`, `b" (fun () =>
      let pairOO : AffinePairBLS12381L7 := { a := g1PointL7Inf, b := g1PointL7Inf }
      pairingCheckBLS12381L7 pairOO bls12381G2GenL7 bls12381G2GenL7 fp12L7One == 1
  )
  LSpec.itCheck "guard_087: off-curve, non-canonical limb, malformed infinity)" (fun () =>
    g1ValidateL7 bls12381G1GenL7 == true
  )
  LSpec.itCheck "guard_088: off-curve, non-canonical limb, malformed infinity)" (fun () =>
    g1ValidateL7 (toG1L7 blsTorsionPoint) == false
  )
  LSpec.itCheck "guard_089: off-curve, non-canonical limb, malformed infinity)" (fun () =>
    g1ValidateL7 { x := fq7Zero, y := { l0 := 2, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, l6 := 0 }, isInf := 0 } == false
  )
  LSpec.itCheck "guard_090: off-curve, non-canonical limb, malformed infinity)" (fun () =>
      let torA := toG1L7 blsTorsionPoint
      let torB := toG1L7 (g1Neg bls12381CurveParams blsTorsionPoint)
      pairingCheckBLS12381L7 { a := torA, b := torB } bls12381G2GenL7 bls12381G2GenL7 fp12L7One == 0
  )
  LSpec.itCheck "guard_091: off-curve, non-canonical limb, malformed infinity)" (fun () =>
      let pairAB : AffinePairBLS12381L7 := { a := toG1L7 blsP0AB, b := toG1L7 blsP1AB }
      let wAB := toFp12L7 blsWitnessAB
      let badW := { wAB with c0 := { wAB.c0 with c0 := { wAB.c0.c0 with c0 := { wAB.c0.c0.c0 with l0 := wAB.c0.c0.c0.l0 + 1 } } } }
      let offCurve : AffinePairBLS12381L7 :=
        { pairAB with a := { pairAB.a with y := { pairAB.a.y with l0 := pairAB.a.y.l0 + 1 } } }
      let nonCanon : AffinePairBLS12381L7 :=
        { pairAB with a := { pairAB.a with x := bls12381Fp7 } }
      let badLimb : AffinePairBLS12381L7 :=
        { pairAB with a := { pairAB.a with x := { pairAB.a.x with l0 := radix55 } } }
      let infFlag2 : AffinePairBLS12381L7 :=
        { a := { g1PointL7Inf with isInf := 2 }, b := g1PointL7Inf }
      pairingCheckBLS12381L7 pairAB (toG2L7 blsQ0AB) bls12381G2GenL7 badW == 0 &&
      pairingCheckBLS12381L7 offCurve (toG2L7 blsQ0AB) bls12381G2GenL7 wAB == 0 &&
      pairingCheckBLS12381L7 nonCanon (toG2L7 blsQ0AB) bls12381G2GenL7 wAB == 0 &&
      pairingCheckBLS12381L7 badLimb (toG2L7 blsQ0AB) bls12381G2GenL7 wAB == 0 &&
      pairingCheckBLS12381L7 infFlag2 bls12381G2GenL7 bls12381G2GenL7 fp12L7One == 0
  )
  LSpec.itCheck "guard_092: Real 381-bit Filecoin-anchored `entryPairingCheckBLS12381` & bound `entr" (fun () =>
    entryPairingCheckBLS12381 { a := g1PointL7Inf, b := g1PointL7Inf } fp12L7One == 1
  )
  LSpec.itCheck "guard_093: Real 381-bit Filecoin-anchored `entryPairingCheckBLS12381` & bound `entr" (fun () =>
      let torA := toG1L7 blsTorsionPoint
      let torB := toG1L7 (g1Neg bls12381CurveParams blsTorsionPoint)
      entryPairingCheckBLS12381 { a := torA, b := torB } fp12L7One == 0
  )
  LSpec.itCheck "guard_094: Real 381-bit Filecoin-anchored `entryPairingCheckBLS12381` & bound `entr" (fun () =>
      let polDig : DigestWords := { d0 := 1, d1 := 2, d2 := 3, d3 := 4, d4 := 5, d5 := 6, d6 := 7, d7 := 8 }
      let rootDig : DigestWords := { d0 := 11, d1 := 22, d2 := 33, d3 := 44, d4 := 55, d5 := 66, d6 := 77, d7 := 88 }
      let keyDig : DigestWords := { d0 := 9, d1 := 10, d2 := 11, d3 := 12, d4 := 13, d5 := 14, d6 := 15, d7 := 16 }
      let pairOO : AffinePairBLS12381L7 := { a := g1PointL7Inf, b := g1PointL7Inf }
      let tag := terminalClaimBindingDigest polDig rootDig keyDig 2 pairOO
      let badRoot : DigestWords := { rootDig with d0 := rootDig.d0 + 1 }
      let badPol : DigestWords := { polDig with d0 := polDig.d0 + 1 }
      let zeroDig : DigestWords := { d0 := 0, d1 := 0, d2 := 0, d3 := 0, d4 := 0, d5 := 0, d6 := 0, d7 := 0 }
      entryTerminalPairingBLS12381 polDig rootDig keyDig tag 2 pairOO fp12L7One == 1 &&
      entryTerminalPairingBLS12381 polDig badRoot keyDig tag 2 pairOO fp12L7One == 0 &&
      entryTerminalPairingBLS12381 badPol rootDig keyDig tag 2 pairOO fp12L7One == 0 &&
      entryTerminalPairingBLS12381 polDig rootDig keyDig tag 1 pairOO fp12L7One == 0 &&
      entryTerminalPairingBLS12381 zeroDig rootDig keyDig (terminalClaimBindingDigest zeroDig rootDig keyDig 2 pairOO) 2 pairOO fp12L7One == 0
  )
  LSpec.itCheck "guard_095: residue witness. Accepted as given; a one-word change to the root digest" (fun () =>
    entryTerminalPairingBLS12381Flat
        648528372 4093266526 2919908661 1090452115 1272613977 185243497 4158759756 1307068070
        2071426674 1884628550 760717033 3156619298 3360097963 3074478894 861932665 1668759107
        1381941343 912778242 3470554101 1433730373 2065011424 2832539409 1557977234 3509010968
        1087052293 3173323713 2268430473 972831981 2346041408 3598580903 2305910912 227940085 2
        4723949982046261 26389186136336841 22955272957228828 22576668396035382 3295141326912528
        27088287905603990 1626172343349748 34382561886139656 35118616544203344 22421831432215121
        715316485293993 3544016585857323 4747914519987390 549602399075547 0 31166152418316071
        24656158665645344 23862960266364986 4961791289559304 28513888841515496 10732077016656831
        646140636328684 5925942936473066 28547250980141282 14787245535183835 26421227826033703
        16951673667089376 35601599504673550 866473536916383 0 30241870206953459 20911176682300593
        31974793896184537 7169244387030379 18565281794696597 1293675757405020 997911016200219
        8166707122789356 13338899287514774 17208109689609746 23754124550082930 734222561229937
        6696526574841481 638239852923207 11967918744928580 28849062461347930 11025283849284305
        25572646105815191 7003667151087234 5159538147032177 1787190366663853 30303401009803205
        24224656151487751 34147712519544446 35600605674628487 35510628220301613 25546940576721077
        1674943181367303 31658673271037848 5723275100948652 31634512474107082 21381451252079155
        24039968394056477 4534408860157868 1799281140261727 9944681363306693 27505225836858928
        31890208072007662 28563187693232210 11029790983053839 20298343059056757 875466104465316
        9886713871335771 35008877280784470 4111208400032388 15197336424128849 22653283019723159
        3335452104532828 913503015204506 7333644762394812 18232133211007570 10646658936958380
        9193448602786830 5328723098002990 9065439155559154 1566716448340299 23590361809256363
        19461747460203915 35600650035393833 19531414008432640 26304004910254996 12335438504241751
        943061112266638 18316823042247343 32275944783082484 26779690145117689 10597500759406819
        32093288930624174 797926132788144 1166260857859419 1596489130225761 7145774252413232
        30877820215255195 35309339324508614 5600216891472911 9908449249536584 466893669566603
        26016547168003852 1689005490223322 34576509019106579 919619344143704 14877767745808777
        23465015822610897 1697865807784285
        == 1
  )
  LSpec.itCheck "guard_096: residue witness. Accepted as given; a one-word change to the root digest" (fun () =>
    entryTerminalPairingBLS12381Flat
        648528372 4093266526 2919908661 1090452115 1272613977 185243497 4158759756 1307068070
        2071426675 1884628550 760717033 3156619298 3360097963 3074478894 861932665 1668759107
        1381941343 912778242 3470554101 1433730373 2065011424 2832539409 1557977234 3509010968
        1087052293 3173323713 2268430473 972831981 2346041408 3598580903 2305910912 227940085 2
        4723949982046261 26389186136336841 22955272957228828 22576668396035382 3295141326912528
        27088287905603990 1626172343349748 34382561886139656 35118616544203344 22421831432215121
        715316485293993 3544016585857323 4747914519987390 549602399075547 0 31166152418316071
        24656158665645344 23862960266364986 4961791289559304 28513888841515496 10732077016656831
        646140636328684 5925942936473066 28547250980141282 14787245535183835 26421227826033703
        16951673667089376 35601599504673550 866473536916383 0 30241870206953459 20911176682300593
        31974793896184537 7169244387030379 18565281794696597 1293675757405020 997911016200219
        8166707122789356 13338899287514774 17208109689609746 23754124550082930 734222561229937
        6696526574841481 638239852923207 11967918744928580 28849062461347930 11025283849284305
        25572646105815191 7003667151087234 5159538147032177 1787190366663853 30303401009803205
        24224656151487751 34147712519544446 35600605674628487 35510628220301613 25546940576721077
        1674943181367303 31658673271037848 5723275100948652 31634512474107082 21381451252079155
        24039968394056477 4534408860157868 1799281140261727 9944681363306693 27505225836858928
        31890208072007662 28563187693232210 11029790983053839 20298343059056757 875466104465316
        9886713871335771 35008877280784470 4111208400032388 15197336424128849 22653283019723159
        3335452104532828 913503015204506 7333644762394812 18232133211007570 10646658936958380
        9193448602786830 5328723098002990 9065439155559154 1566716448340299 23590361809256363
        19461747460203915 35600650035393833 19531414008432640 26304004910254996 12335438504241751
        943061112266638 18316823042247343 32275944783082484 26779690145117689 10597500759406819
        32093288930624174 797926132788144 1166260857859419 1596489130225761 7145774252413232
        30877820215255195 35309339324508614 5600216891472911 9908449249536584 466893669566603
        26016547168003852 1689005490223322 34576509019106579 919619344143704 14877767745808777
        23465015822610897 1697865807784285
        == 0
  )
  LSpec.itCheck "guard_097: The same vector through the pairing-only flat entry." (fun () =>
    entryPairingCheckBLS12381Flat
        4723949982046261 26389186136336841 22955272957228828 22576668396035382 3295141326912528
        27088287905603990 1626172343349748 34382561886139656 35118616544203344 22421831432215121
        715316485293993 3544016585857323 4747914519987390 549602399075547 0 31166152418316071
        24656158665645344 23862960266364986 4961791289559304 28513888841515496 10732077016656831
        646140636328684 5925942936473066 28547250980141282 14787245535183835 26421227826033703
        16951673667089376 35601599504673550 866473536916383 0 30241870206953459 20911176682300593
        31974793896184537 7169244387030379 18565281794696597 1293675757405020 997911016200219
        8166707122789356 13338899287514774 17208109689609746 23754124550082930 734222561229937
        6696526574841481 638239852923207 11967918744928580 28849062461347930 11025283849284305
        25572646105815191 7003667151087234 5159538147032177 1787190366663853 30303401009803205
        24224656151487751 34147712519544446 35600605674628487 35510628220301613 25546940576721077
        1674943181367303 31658673271037848 5723275100948652 31634512474107082 21381451252079155
        24039968394056477 4534408860157868 1799281140261727 9944681363306693 27505225836858928
        31890208072007662 28563187693232210 11029790983053839 20298343059056757 875466104465316
        9886713871335771 35008877280784470 4111208400032388 15197336424128849 22653283019723159
        3335452104532828 913503015204506 7333644762394812 18232133211007570 10646658936958380
        9193448602786830 5328723098002990 9065439155559154 1566716448340299 23590361809256363
        19461747460203915 35600650035393833 19531414008432640 26304004910254996 12335438504241751
        943061112266638 18316823042247343 32275944783082484 26779690145117689 10597500759406819
        32093288930624174 797926132788144 1166260857859419 1596489130225761 7145774252413232
        30877820215255195 35309339324508614 5600216891472911 9908449249536584 466893669566603
        26016547168003852 1689005490223322 34576509019106579 919619344143704 14877767745808777
        23465015822610897 1697865807784285
        == 1
  )
  LSpec.itCheck "guard_098: mutated root claim, stage < 2, torsion `(0, 2)` and `(4, y)`)." (fun () =>
    verifyFinalExpMergedBLS12381 fp12One fp12One fp6One == 1
  )
  LSpec.itCheck "guard_099: mutated root claim, stage < 2, torsion `(0, 2)` and `(4, y)`)." (fun () =>
    verifyFinalExpMergedBLS12381 fp12One fp12Zero fp6One == 0
  )
  LSpec.itCheck "guard_100: mutated root claim, stage < 2, torsion `(0, 2)` and `(4, y)`)." (fun () =>
    verifyFinalExpMergedBLS12381 fp12One fp12One fp6Zero == 0
  )
  LSpec.itCheck "guard_101: mutated root claim, stage < 2, torsion `(0, 2)` and `(4, y)`)." (fun () =>
    verifyFinalExpMergedBLS12381 fp12Zero fp12One fp6One == 0
  )
  LSpec.itCheck "guard_102: mutated root claim, stage < 2, torsion `(0, 2)` and `(4, y)`)." (fun () =>
      let polDig : DigestWords := { d0 := 1, d1 := 2, d2 := 3, d3 := 4, d4 := 5, d5 := 6, d6 := 7, d7 := 8 }
      let rootDig : DigestWords := { d0 := 11, d1 := 22, d2 := 33, d3 := 44, d4 := 55, d5 := 66, d6 := 77, d7 := 88 }
      let keyDig : DigestWords := { d0 := 9, d1 := 10, d2 := 11, d3 := 12, d4 := 13, d5 := 14, d6 := 15, d7 := 16 }
      let pairOO : AffinePairBLS12381L7 := { a := g1PointL7Inf, b := g1PointL7Inf }
      let tag := terminalClaimBindingDigest polDig rootDig keyDig 2 pairOO
      let lo := tag.d0 + 4294967296 * (tag.d1 + 4294967296 * (tag.d2 + 4294967296 * tag.d3))
      let hi := tag.d4 + 4294967296 * (tag.d5 + 4294967296 * (tag.d6 + 4294967296 * tag.d7))
      let badRoot : DigestWords := { rootDig with d0 := rootDig.d0 + 1 }
      let tor02 : G1PointL7 := { x := fq7Zero, y := { l0 := 2, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, l6 := 0 }, isInf := 0 }
      let tor4 : G1PointL7 := toG1L7 blsTorsionPoint
      let tor4Neg : G1PointL7 := toG1L7 (g1Neg bls12381CurveParams blsTorsionPoint)
      let torTag02 := terminalClaimBindingDigest polDig rootDig keyDig 2 { a := tor02, b := g1PointL7Inf }
      let torLo02 := torTag02.d0 + 4294967296 * (torTag02.d1 + 4294967296 * (torTag02.d2 + 4294967296 * torTag02.d3))
      let torHi02 := torTag02.d4 + 4294967296 * (torTag02.d5 + 4294967296 * (torTag02.d6 + 4294967296 * torTag02.d7))
      let torTag4 := terminalClaimBindingDigest polDig rootDig keyDig 2 { a := tor4, b := tor4Neg }
      let torLo4 := torTag4.d0 + 4294967296 * (torTag4.d1 + 4294967296 * (torTag4.d2 + 4294967296 * torTag4.d3))
      let torHi4 := torTag4.d4 + 4294967296 * (torTag4.d5 + 4294967296 * (torTag4.d6 + 4294967296 * torTag4.d7))
      entryTerminalPairingMergedBLS12381 polDig rootDig keyDig lo hi 2 pairOO fp12One fp6One == 1 &&
      entryTerminalPairingMergedBLS12381 polDig rootDig keyDig (lo + 1) hi 2 pairOO fp12One fp6One == 0 &&
      entryTerminalPairingMergedBLS12381 polDig badRoot keyDig lo hi 2 pairOO fp12One fp6One == 0 &&
      entryTerminalPairingMergedBLS12381 polDig rootDig keyDig lo hi 1 pairOO fp12One fp6One == 0 &&
      entryTerminalPairingMergedBLS12381 polDig rootDig keyDig torLo02 torHi02 2 { a := tor02, b := g1PointL7Inf } fp12One fp6One == 0 &&
      entryTerminalPairingMergedBLS12381 polDig rootDig keyDig torLo4 torHi4 2 { a := tor4, b := tor4Neg } fp12One fp6One == 0
  )

end IxCCAiurTests.PairingPureTests
