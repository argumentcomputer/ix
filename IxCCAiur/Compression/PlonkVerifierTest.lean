import IxCCAiur.Compression.PlonkVerifier

/-!
# The Lean PLONK verifier on the shipped BN254 fixture

`contracts/plonk/testdata/nat-add-comm.json`: a `MarshalSolidity` proof under the 0.5 release
Ignition BN254 PLONK verifying key, for the `Nat.add_comm` aggregate root claim digest. The key is
rebuilt from the constants of `contracts/plonk/src/PlonkVerifier.sol` (generated from that key).

The fixture's `verifyingKeySHA256` (`RELEASE_KEY_SHA256` of `IxPlonkVerifier.t.sol`) is the
SHA-256 of the key file `verifying-keys/0.5/plonk-verifying-key.bin` in gnark's `WriteTo` layout
(compressed points and the precomputed `G2` Miller-loop lines), not of the `IXNPVK01` bytes that
`verify_inner` pins, so it cannot serve as the trusted digest here. `releaseVkNativeSha256` is the
`IXNPVK01` digest of the rebuilt key, computed by `vkBytes`; it is a regression pin, not an
independent reference.

Solidity stores a `G2` coordinate `c0 + c1·u` as `(c1, c0)` (`*_X_0 = c1`, `*_X_1 = c0`).
-/

namespace IxCCAiur.Compression.PlonkVerifierTest

open PlonkTranscript PlonkVerifier
open PairingPure (G2Point)

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- Bytes of an even-length hex string. -/
def hexBytes (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * hexDigit a + hexDigit b) :: go rest
    | _ => []
  go s.toList

def hexVec32 (s : String) : Vector UInt8 32 :=
  let l := hexBytes s
  Vector.ofFn fun i : Fin 32 => l.getD i.val 0

def pt (x y : Nat) : Pt := (mkPt (some (x, y))).getD default

def g2 (x0 x1 y0 y1 : Nat) : G2Point := { x := ⟨x1, x0⟩, y := ⟨y1, y0⟩, isInf := 0 }

/-- The release verifying key, from `PlonkVerifier.sol`. -/
def releaseVk : Vk where
  domainSize := 16777216
  domainSizeInv := 21888241567198334088790460357988866238279339518792980768180410072331574733841
  omega := 5709868443893258075976348696661355716898495876243883251619397131511003808859
  cosetShift := 5
  numPublicInputs := 2
  commitmentConstraintIndexes := [6605937]
  ql := pt 21445456504037112226380078772946041671190399132197316936025328488371003362730
    15459764451263225069464821025852607229305288446335776566375849782684961275829
  qr := pt 21326193510725206650503004159886409334279143141044694700407211756925475640809
    4851010758689743175254864905176798387538760151501708730739269515519065238914
  qm := pt 5239381154987698918310533667232658681310379240364562914181899418368461785659
    9616932686734852458824136373247481399104238024039770711949202378710840946211
  qo := pt 16275161893095592002213812203956207055260179555293865484530216619475198593995
    21198080110531965520782504125075228614467185826312430014057893393857685474850
  qk := pt 18357377407355073240471364154077850203560402239825134415542572097141723096399
    16246077074754285983168493503114035912436358055529430237679614518528339152774
  s1 := pt 15548901893771914321087064217478726335968292184554446073270472098073089326755
    13166443549330798765807689322891165871075380075256247621444385830989296890067
  s2 := pt 7955781026354203452589554225374220212766552440613775489687925581117867184559
    8786574853807680451078122883363307174489460686928251906442485072764265481249
  s3 := pt 17453986334771543323730624527532189682423275107019492492924321665490043688184
    12202294685091451950182483580500377772337265974030473860883163463709382988284
  qcp := [pt 702894495404921747040882999559443325481315811321423144682134994508821021561
    2238860125024758269845360067005340439763138063574744151909941948055880777473]
  g1 := pt 14312776538779914388377568895031746459131577658076416373430523308756343304251
    11763105256161367503191792604679297387056316997144156930871823008787082098465
  g2 := g2 11559732032986387107991004021392285783925812861821192530917403151452391805634
    10857046999023057135944570762232829481370756359578518086990519993285655852781
    4082367875863433681332203403145435568316851327593401208105741076214120093531
    8495653923123431417604973247489272438418190587263600148770280649306958101930
  tauG2 := g2 15805639136721018565402881920352193254830339253282065586954346329754995870280
    19089565590083334368588890253123139704298730990782503769911324779715431555531
    9779648407879205346559610309258181044130619080926897934572699915909528404984
    6779728121489434657638426458390319301070371227460768374343986326751507916979

/-- `verifyingKeySHA256` (`RELEASE_KEY_SHA256`). -/
def releaseVkSha256 : Vector UInt8 32 :=
  hexVec32 "ae9638f047b26990e810bf46dc664d2cc1fd502e8f09e01fc9fb3b192bca2c25"

/-- SHA-256 of `vkBytes releaseVk` (`VerifyingKey::to_bytes` of the rebuilt key). -/
def releaseVkNativeSha256 : Vector UInt8 32 :=
  hexVec32 "08213c2d7afc33b50e5bb5ac5927b09a2d58152775e559a6bd7a5711912a9819"

/-- `claimDigest`. -/
def claimDigest : List UInt8 :=
  hexBytes "c9f440791f4be07cca16a1afe221ce2138a9cc508c8bf74c28f47cf6f567ddf0"

/-- `proof` (864 bytes: `0x300 + 0x60`). -/
def proofBytes : List UInt8 := hexBytes (
  "1b9491a9ddf29d43ef7100d273b6375859a7e3c0afddf411b020c4cfc3698de703091acbfdfc4e2a8a01a8c1fce14e00" ++
  "b4789b7fbc860bc800cfaa7f740a371e2524be2b45aa2797facc9361c463723c24e7cd734532c3530f78e439d93de14e" ++
  "19364e8b20fde8c099df2743c992ba8aae7d063331c6b2a7b8aee1c49edf0052046d0a1cba6b10d1fcbb583d10fa2d15" ++
  "7b9d721288118bc1964235e14274ab390742500b62e9552597ad0160953dc6566217921560f93927371ae8cf8815c38c" ++
  "1040ddf316d41261053a17c1672930b14333d49bb5bce284262df821a2123d36244df1921ff7478799e0ef9d01484049" ++
  "185274155de2913a3c1c980ee01ff7c418cd892d4d9445b1b6610f3213682abc936399ce176f4a1dd5bc39202fe256f1" ++
  "0af7ada6b87cd9dc78ca8d32102dcf0024329c7d8073dbc5636b7a6a79331f9f29e07ca43f31a5ccfb5e04f22a014ba9" ++
  "641191e51213e8048c6144a6667ba7c5183515edb1f369cfd57aeb8dd5d391f2db4cd970a24c2ea766bbc8d32fd7f966" ++
  "271f17306a5cf803549870fd246bea9500d6af104914ed081d2c4b3f21cc044708d58ffd89ec7c982f443633d67ed49d" ++
  "6f70363b916dbb392ca7fa3ea1e43ac913714bea30ae15f04571243757665ca5f0f6e001ddf32a3bf2d8da5049411f8a" ++
  "27462efdd59a1ec7ff0ed62e008d13d9dfe2640b07b1ae288bda93e7243529592a8340998d706c06a7d61db836dbcabb" ++
  "ad1a25bbf327df0660ddb33d57bff4a113dc5a10f0be06f2371bb9d68c944a95e91c495adb3f2e73808b5669fce76db1" ++
  "2acbb812bf68cf8e4ca27353f72a3bf8b3b18c5d2dd75b22d172c701f00097282c081a7bf6744bf2d8b78c73ebbd8abe" ++
  "09d05f5c282c885618d4960544735ef01fd431945f7c3e0cbd7fa4eece4f9c3f42067133e32d87c221a0e2239f4636a9" ++
  "11460720bc60b45270b5038caf2629966ed6cae6ab6e897796f4d34be46e41951ad695bee9671c3cbdbd0b98010d1321" ++
  "03375b4910e35f1acb8324336c88642a2e540e4689f2d0581924a1de5216dd697db6e9d55cea6227b3428941097d5ebf" ++
  "15dc13bcdb08a694e84c5b23b1534d296d97bb6f226899702cb75ade56c2527c2f814e4fd587ad10f799be7c50ef57cb" ++
  "0b0eaf8cc37850e522c1050884027f6225cd425adadbb0a9a743dab2de2188dd2bc2c1eb2523153343f0f0475adabdd4" ++
  "")

/-- `bs` with byte `i` xor-ed with `m`. -/
def flipByte (bs : List UInt8) (i : Nat) (m : UInt8) : List UInt8 :=
  bs.modify i (· ^^^ m)

/-! ## The verifying key -/

-- Every constant is a curve point (`pt` falls back to infinity otherwise).
#guard [releaseVk.ql, releaseVk.qr, releaseVk.qm, releaseVk.qo, releaseVk.qk, releaseVk.s1,
  releaseVk.s2, releaseVk.s3, releaseVk.g1].all fun P => P.1.isSome
#guard releaseVk.qcp.all fun P => P.1.isSome

#guard H (vkBytes releaseVk) = releaseVkNativeSha256
#guard H (vkBytes releaseVk) ≠ releaseVkSha256

#guard vkValid releaseVk

/-! ## Decoding -/

#guard proofBytes.length = solidityProofSize 1
#guard (decodeSolidityProof proofBytes 1).isSome
#guard (decodeSolidityProof proofBytes.dropLast 1).isNone
#guard (decodeSolidityProof (proofBytes ++ [0]) 1).isNone
-- `IxPlonkVerifier.t.sol` `testMalformedProofs`: `wrong[0] ^= 1` moves `L` off the curve.
#guard (decodeSolidityProof (flipByte proofBytes 0 1) 1).isNone

/-! ## Verification

Each accepting run and each run rejected only at the pairing evaluates the whole verifier
(transcript replay, three multi-scalar multiplications, the Miller loop and the final
exponentiation) in the interpreter. -/

-- The fixture proof verifies for its claim digest (`IxPlonkVerifier.t.sol` `testValidProof`).
#guard verifyStatement releaseVk releaseVkNativeSha256 proofBytes claimDigest

-- Both digest halves are bound (`testBothDigestHalvesAreBound`: `digest ^ 1`, `digest ^ (1 << 128)`).
#guard !verifyStatement releaseVk releaseVkNativeSha256 proofBytes (flipByte claimDigest 31 1)
#guard !verifyStatement releaseVk releaseVkNativeSha256 proofBytes (flipByte claimDigest 15 1)

-- A perturbed proof byte that still decodes: the low bit of `S2(ζ)` (bytes `512..544)`).
#guard (decodeSolidityProof (flipByte proofBytes 543 1) 1).isSome
#guard !verifyStatement releaseVk releaseVkNativeSha256 (flipByte proofBytes 543 1) claimDigest

-- A different pinned key digest (the gnark-layout digest, and zero).
#guard !verifyStatement releaseVk releaseVkSha256 proofBytes claimDigest
#guard !verifyStatement releaseVk (hexVec32 "00") proofBytes claimDigest

-- A key differing in one field (the public-input count) changes the digest and is rejected.
#guard !verifyStatement { releaseVk with numPublicInputs := 3 } releaseVkNativeSha256 proofBytes
  claimDigest

-- A key with `Ql` replaced, under its own digest: the transcript and the pairing bind the key.
#guard let vk := { releaseVk with ql := releaseVk.qr }
  !verifyStatement vk (H (vkBytes vk)) proofBytes claimDigest

/-- The decoded fixture proof with `claimed[0] = lin(ζ) + δ`, verified with the native
`claimed[0]` comparison. -/
def nativeCheck (δ : Fr) : Bool :=
  match decodeSolidityProof proofBytes 1 with
  | some pf =>
    let pub := statementPublicInputs claimDigest
    verifyCore releaseVk releaseVkNativeSha256 pub
      { pf with claimed := (linC releaseVk pub pf + δ) :: pf.claimed.drop 1 } true
  | none => false

#guard nativeCheck 0
#guard !nativeCheck 1

end IxCCAiur.Compression.PlonkVerifierTest
