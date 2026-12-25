import IxCC.Src.Table.Check
import IxCC.Src.ArraySpec

/-!
# DR3 / DR4 Array, ByteArray & String Table Entries (`IxCC.Src.Table.Array`)

Unfolding-table equation builders and validators for DR3 `Array` / `ByteArray`
primitives and DR4 `String` representation bridges, mirroring
`IxCC.Src.Table.Word` so Wave 3 can wire them directly into `Src.Table.Check`
and `SrcEval` with zero rework.

For each pinned operation, `arrayEqnType` / `byteArrayEqnType` / `stringEqnType`
constructs the exact syntactic `IxCC.Src.Term` equation relating the operation
to its Lean 4.34.1 reference body (`Array.toList`, `ByteArray.data`,
`String.toByteArray`). `checkArrayOp` / `checkByteArrayOp` / `checkStringOp`
verify that:
1. the constant's address matches its pin in `ArrayPins`;
2. the proposed justification theorem `thm` is a safe theorem read with its
   proof (never `Program.byStatement`);
3. its statement fits `maxTermNodes` and is syntactically equivalent (`Term.eqv`)
   to the canonical reference-body equation;
4. its transitive constant closure passes `checkAxiomClosure` (standard axioms
   `[propext, Classical.choice, Quot.sound]` only).
-/

namespace IxCC.Src.Table

open IxCC.Ixon

/-- Pinned constant addresses for DR3 `Array` / `ByteArray` and DR4 `String`
table validation (supplied by Wave 3 from `Src.Pinned`). -/
structure ArrayPins where
  arrayType : Option Nat := none
  arrayMk : Option Nat := none
  arrayToList : Option Nat := none
  byteArrayType : Option Nat := none
  byteArrayMk : Option Nat := none
  byteArrayData : Option Nat := none
  stringType : Option Nat := none
  stringOfByteArray : Option Nat := none
  stringToByteArray : Option Nat := none
  listType : Option Nat := none
  listNil : Option Nat := none
  listCons : Option Nat := none
  listLength : Option Nat := none
  listConcat : Option Nat := none
  listDropLast : Option Nat := none
  listSet : Option Nat := none
  listGetD : Option Nat := none
  uint8Type : Option Nat := none
  uint64Type : Option Nat := none
  arrayOps : List (ArrayOp × Nat) := []
  byteArrayOps : List (ByteArrayOp × Nat) := []
  stringOps : List (StringOp × Nat) := []
  /-- Additional pinned `Array`/`ByteArray` variants in Lean 4.34.1 (`uget`/`uset`/`empty`/`swapIfInBounds`/`get!`/`set!`). -/
  arrayUget : Option Nat := none
  arrayUset : Option Nat := none
  arraySetBang : Option Nat := none
  arraySwapIfInBounds : Option Nat := none
  byteArrayEmpty : Option Nat := none
  byteArrayUget : Option Nat := none
  byteArrayUset : Option Nat := none
  byteArrayGetBang : Option Nat := none
  byteArraySetBang : Option Nat := none
  deriving Inhabited

/-- Exact Lean 4.34.1 Ixon v5 content addresses for `Array`, `ByteArray`, `String`, and `List`
(extracted via `ix addr-of` against the frozen Lean 4.34.1 prelude). -/
def ArrayPins.fixed : ArrayPins where
  arrayType := some 0x1a31b4f2797c86158ebf5401b11364b35cb1058ce4b0be81a29f167da2d1c06f
  arrayMk := some 0xc356c7e900e3853cb89a8dd81e459d31d17eb9e2d75ad23a0c77892ce3df02c2
  arrayToList := some 0x9f1ae95cb8cd9030b88c6e421e25ef6a1e2629ce9917427585aa00f829bd138c
  byteArrayType := some 0x6b445a78e86e8fce5ebf9cfd88f6e29ad42fabb3ff7d1c330e1bb67c5cabf817
  byteArrayMk := some 0x7b9e02fc85465ac6a3f62c910e4f4d21a95543e0b552dc3c4614e1b2a1363ec9
  byteArrayData := some 0x5adfaf5600ad7afcadd7dbac1848ba5dd95190de3918edebfa16cd02e6bb3aca
  stringType := some 0x9964f625c7e537f667af5c445f1c1cd4ea18d6094dd7b7083c49f59613566306
  stringOfByteArray := some 0x7b66454521da4be88795d96d021b712db573aa0bc848a02b3e9dd0b044bdbc1f
  stringToByteArray := some 0x6fabcaf163e83cf02d51624cade44120c65b6e5dc439578fe68eb1972870d1dc
  listType := some 0x487a90b33c7dcd5f3434aa04338e1a5b290552cbe922eeb59b025b1dcdbf5de0
  listNil := some 0xacc4102c8c32f222b755f3f15b5046484ca98618da9a4932143a9711786818fa
  listCons := some 0x63cc7dc0943c85e1d79b41c5ca23cbb5e080b67aec17e5c6bfca4fd0073e01ab
  listLength := some 0x4e86835f8ec37d0ed6edd9037f45d80d2a15034ed691eb71d8d661f6eea83b8f
  listConcat := some 0xedfad99820172f098102f6f052e869846802415cb4945e7ade00b76ca0665c22
  listDropLast := some 0xe8f9a98cfc2d2442c71ba70d09bb45a4079b44bf3111e74f9e96758468a688ce
  listSet := some 0xb96681cb5af57d060aa275332caca920408e675d27fe3716b1fa1ab7a8b3cf94
  listGetD := some 0x449a2c3d29901f317a33177393416c8657f99cca3d3d1ffa8c6c20f5c4337fa2
  uint8Type := some 0x93be7ce2ba5276dcfdc71099cb3d30f67a72965636ea4d24ceb7a845d2f52ca6
  uint64Type := some 0x7a31307b020bb907fa3c972dc19cdafcf213109498e9b124fd0466a71b429934
  arrayOps :=
    [ (.mk,                0xc356c7e900e3853cb89a8dd81e459d31d17eb9e2d75ad23a0c77892ce3df02c2),
      (.emptyWithCapacity, 0xd27013066dc5af007427fdaa0bd0f55b01483edb54343bdbca2c37cdb457b450),
      (.size,              0x981e548b7f36a9b6af5c5c5f257cb40b2999db0dc3ab103c242d1dc4dd877324),
      (.getInternal,       0x82bc2b6a0b914596e5e67905c7c377bd65c0e15768a40b0a2abda21c479c1725),
      (.getD,              0x6a9e14ad03378a18e8aaf60077993962b78fcac1f74cd435d1ae2931233aac0a),
      (.set,               0xc1999b81eba0e71a0ffd0507d82d372353a7232d3e05d04eeb0b28798d6cbdbc),
      (.setIfInBounds,     0x6c64930c7f983effe131fef9da1202cd01c287649a95b2fd334d8d0d32e1727a),
      (.push,              0xb5dab32a8c14b54dab8d779860c45f90f4a7198980d5e1dbdd53ba8174641fe1),
      (.pop,               0xd0a0c0846201ca3b44f228dc60964fdaecfde5553149dd72f15330779e6cddbe),
      (.extract,           0xcae6f7dd5032e386f05d11a61292de91835e0eb7d357e66b5b29aba9eeed537a),
      (.swap,              0x814193a95739618f8281423f7870fae2837893bbb653c4ad1aa171db68513220),
      (.toLimbs,           0xe17b98a9f929049e7ac89bf145df322046ae638a3379128e4f2cfa78399122d5),
      (.ofLimbs,           0x1ccd6c726e75dcc90d6a7f57c6aa5cb17b5108f9f8e5736e7dfaa077de19387f) ]
  byteArrayOps :=
    [ (.emptyWithCapacity, 0x15d22788c97d2dba8589b1b22152c5bbdd4b6e9571d684677f65e851be0a16c6),
      (.size,              0xbbae44fa0a44e824e6dc66bb671a62d8b9f893471978e831f7a0bfe3a6c3c1bb),
      (.get,               0x5b984a8c14903ae52470346077d73b1d72be44214273f284f6ba7f288d62216b),
      (.set,               0xac24641561b9caedc194238770bdae323f0026f68492de75ffee6c4fb6378a80),
      (.push,              0x1470babb7696bcd82315672578fcf74412b3e539884e0b1b0ebb5250805a8c9e),
      (.extract,           0x780f0fb766e23024ed5e32c0f8134c1d56a914e7ee94504bde07618b4527e47a),
      (.copySlice,         0x86238da8a725fd1772de16308f851297f575d21761b02b28b756328c614ea996) ]
  stringOps :=
    [ (.ofByteArray,       0x7b66454521da4be88795d96d021b712db573aa0bc848a02b3e9dd0b044bdbc1f),
      (.toByteArray,       0x6fabcaf163e83cf02d51624cade44120c65b6e5dc439578fe68eb1972870d1dc),
      (.utf8ByteSize,      0xe47a3627ce6d979fee7b68a3aa86abf2b2b67b8eb24d4d984f10e284c2384d7a),
      (.getUTF8Byte,       0xb8fd36cd4088894ea229965651d3bc9098ef2e0bba20d2b8792bcb41604d190c),
      (.push,              0xa132a2632e8df55be75be7c18504e894b054d24a78149eabd7f7d425ad88b8a6),
      (.append,            0x606e3f9fd1b1cb9484145af8ee112dcf66fa3203f1ff11322ebd1f4f63403a3e) ]
  arrayUget := some 0x9ed45a07fbb57ed0a01de34d89ddfda9dee57cab443a5290ff42e2d7e04d4aff
  arrayUset := some 0x58513156fc461c6f6c98aa0251fd23fd4ce431fad5c91f7ebe41c9e7d681377e
  arraySetBang := some 0x958a938e434878babbae469ef71d5b0f99bddae74204780065770c5226cb1b07
  arraySwapIfInBounds := some 0xcd9a46c704443e11518248bd132fd60bf601881ca5076077016aef3a0cc8bc8a
  byteArrayEmpty := some 0xe2872f038c01610a4f78126ca7abe6573a57f717edf7b990ce01e3d32f60b991
  byteArrayUget := some 0xdd7dbdc6174a330b11e0579320133c309e55e4c6dfbab3cc36c5cb72319c9b49
  byteArrayUset := some 0x93790a22e9306a11e0821302e5aa5762c856326273404fb91ed8809446bf7cd5
  byteArrayGetBang := some 0x16c6c06a0543ca6bf9bf931fb72c5ec1b9cceafe81e83441533a05fa52f83fc6
  byteArraySetBang := some 0x9b309d7b0333eff77b955b0bd4bc26d8a71b7cf9dca98316ae124db5359e9ed7

/-- Companion Lean `v4.37.1` content addresses for `Array`, `ByteArray`, `String`, and `List`.
Keeps `ArrayPins.fixed` untouched for committed `v4.34.1` fixtures until Wave 5B's atomic refreeze. -/
def ArrayPins.v437 : ArrayPins :=
  { ArrayPins.fixed with
    stringType := some 0xd9619a6766d475be6e1ccd9ad65660411c5e94f17aa38543ae2512ca8d53e272
    stringOfByteArray := some 0x35e2f4b1e4fb2f61fe2b50a185980c10107b7c72b6718ab3d55a5fc19cc3553b
    stringToByteArray := some 0xf43d98f99fb78493f4e3c61d2714f542a060e4637ea2e5157098208111eb287e
    listGetD := some 0x7c00a2103f463892cff5c8f755cf5e2599a43b8f387faee9f05f94786870e4e1
    arrayOps :=
      [ (.mk,                0xc356c7e900e3853cb89a8dd81e459d31d17eb9e2d75ad23a0c77892ce3df02c2),
        (.emptyWithCapacity, 0xd27013066dc5af007427fdaa0bd0f55b01483edb54343bdbca2c37cdb457b450),
        (.size,              0x981e548b7f36a9b6af5c5c5f257cb40b2999db0dc3ab103c242d1dc4dd877324),
        (.getInternal,       0x82bc2b6a0b914596e5e67905c7c377bd65c0e15768a40b0a2abda21c479c1725),
        (.getD,              0xd113ca74b10aed4d7341b432bfaf635c4cfbe6e498dd37ad351b0201e6d526e4),
        (.set,               0xf394ca56cbb965b9cbc3b67eff5664be10b244d8a1c3caf7595f8f4dfdfb172d),
        (.setIfInBounds,     0xaa0b0ec1ae462f3cf56f7d46307fbf6d78d45b7325f1272f2e4a300305c58ec3),
        (.push,              0xb5dab32a8c14b54dab8d779860c45f90f4a7198980d5e1dbdd53ba8174641fe1),
        (.pop,               0xd0a0c0846201ca3b44f228dc60964fdaecfde5553149dd72f15330779e6cddbe),
        (.extract,           0xbe672ce5342d3c462670b43710cc941773f2d2d976609473e1851cace6c58ff9),
        (.swap,              0xd048d648a302d2fd83238c3ffbd1abbcf0d09e20e0236f061b7253f275641d5b),
        (.toLimbs,           0x00ddd744b95740c72e778e2189c7baf626cd5b055f6171dcdbd8c9c656574713),
        (.ofLimbs,           0x1ccd6c726e75dcc90d6a7f57c6aa5cb17b5108f9f8e5736e7dfaa077de19387f) ]
    byteArrayOps :=
      [ (.emptyWithCapacity, 0x15d22788c97d2dba8589b1b22152c5bbdd4b6e9571d684677f65e851be0a16c6),
        (.size,              0xbbae44fa0a44e824e6dc66bb671a62d8b9f893471978e831f7a0bfe3a6c3c1bb),
        (.get,               0xa5e372f178b38320eb7b7f45cc4050c343127c7161c87b4de967023b0046fed1),
        (.set,               0x6ae6e5aa2eebff6b292db228cba24b3604b333b78b55a4bb50d9a96b97c9267a),
        (.push,              0x1470babb7696bcd82315672578fcf74412b3e539884e0b1b0ebb5250805a8c9e),
        (.extract,           0xeb4218522b220986f65321ec2dd8821298e895ac1c53a8f9bad30555a258f6a6),
        (.copySlice,         0xd89fc704cc51702867c48f40707e213fc37964a314e1c1a6411e03927ae46216) ]
    stringOps :=
      [ (.ofByteArray,       0x35e2f4b1e4fb2f61fe2b50a185980c10107b7c72b6718ab3d55a5fc19cc3553b),
        (.toByteArray,       0xf43d98f99fb78493f4e3c61d2714f542a060e4637ea2e5157098208111eb287e),
        (.utf8ByteSize,      0x8b9fe10d4c1db6bc6cbe23e43524e90d9e90163de96c5d1ecb624e43509811c0),
        (.getUTF8Byte,       0x9c4d21f058392df77c4df053d689eb6384efe99fd21632b6d8e739e23da32b34),
        (.push,              0x51096b3c51e8f1d25d00a826a7bbbd5e4a51f4fc94e4b7e94667283d777ddfde),
        (.append,            0x807fb1cfd18815263994cdc7d5b2631ab7dfe1974ffc3bb3d89dfec3f1d39bb5) ]
    arrayUset := some 0x88d54b9394058937b209899efc10d4e30295bf2e74a722ac12c957c2417d5436
    arraySetBang := some 0x047efe90d38a34477b83017060debf075a6d1ed48bfd9f268466c1af072e1e7f
    arraySwapIfInBounds := some 0xae36686fc67f667c96307972b783a2c5097379f477943cacb34b2069b9c4cf09
    byteArrayUget := some 0x833f59ddfd71e50e647e11a59d43aba086846b4ce114d6eaf44d8c280dd17c3f
    byteArrayUset := some 0x75664815ac8394eb4525ee20ee7e359cb6d1a78bf1828e3bfb67a1183abb9f8d
    byteArrayGetBang := some 0x2dfde0fe705bb3789ba32d60a980ec9e52c041125543c70bf2def957f22faa3b
    byteArraySetBang := some 0xd4ff422c7dc9cb2acadfed5d1c3bd75b36e83be3456fb7086f2bada23c9ffef5 }

/-- Companion 64-byte `B2M16` Lean `v4.37.1` content addresses for `Array`, `ByteArray`, `String`,
and `List`. Keeps `ArrayPins.fixed` and `ArrayPins.v437` untouched for legacy 32-byte fixtures. -/
def ArrayPins.v437B2M16 : ArrayPins where
  arrayType := some 0xe0b5e2bfa60f836bc3b17fa2bcc010afdbe8403c6eea5183bb0eed86deb7e839e6f57aa9feda364f0ef6116fb373f84d04d3ea0154dff6825cb4d4dd2ed882c4
  arrayMk := some 0xa1aef58d858770bc705d5c08dae726e7e489251d6c956979df9a2aeead64c725efc1a1cb117a56715da008d7382a6893a4505ad48df38a1ca58e41ae1335f048
  arrayToList := some 0xa903bb24ace4b4c0f132ecc2748b7f53acbe9c73e9b5142b2256750b684c7d3a0219d7d19812d4365f1c9c1297847ab0a20cecca1d8d471551ccfec64e1415a4
  byteArrayType := some 0xce769ca471c5c25934ec695ce0a91816f40b712ad61a4cb18d687100bd566bd72ba0dda2844888fe160d1f10df70b88a6f838f425fc37eaec67f1fb1030909de
  byteArrayMk := some 0x136a6c123ace9e362ff839fc5f595e83fe269364b74ef6e47ccaf826fd388d3b057597ba8d9742672f1c7638edd91c62c9198fed4320efe8a28b8951efe5baa7
  byteArrayData := some 0xb9e1b3d3e5f17f12336a318b363183cd5401b5104ef6a4c557dacc9dd7a4339332775e34bff7578d4f1e3d1419f276cfb51d8b064459d47525fc99d6dde89afa
  stringType := some 0x45db2cbdde64532cda3dbd0b1bf97d3bfb4f0806cf8cc54454bd5cdb7164caf428fbf961cd3dda135c7454ff1f7bdf397878458e7d3593c6b9f06eada72ba178
  stringOfByteArray := some 0x60ed603f5bef19d00fae58ac98e09fed92b6fe4f868e7d8066ae67206b7258818be74ef145b8461c06d6856616fa6277e0ce90b7945a77041cd03ec9ced6ecfe
  stringToByteArray := some 0x910d28b3224571c8f222829c0cdf3f8c9ae3e0d7646b3b858053a569457a74f4ad73c4d36126ec203a1745e717c46d90205d710d4f1b0605c5287fdc34cdc6e1
  listType := some 0x082deaaf9c2459b48965c30918dd80e66929bcaf25cb1228f98f03bdcd0735cf72cc4d7485bf503fea19b8f0c303626873297196676f6225cc7beb2a8683b664
  listNil := some 0xe5e1a5847bc46e0c3fe237af235765ceb34c4f3ea931eae5dabb2b690844fe3582e3caab7265efa6b6ff49fd6f5340b540c061305829b69effe1a42e34d36a9d
  listCons := some 0xf8d0f1f511e15e10731870746486960378c624d2218b3180a388e071fd5b8a35f1428f385b9da464e5bb7f3ca681e416f2fae8daad6dda26511d133a57e88c80
  listLength := some 0xf75d29a81434ec608aa8d6e76ed335602e07907908ce6c44e974cbe9f388a404832296e595279c5a8f7cc5801b3fb244beb2149f6e1de3a03ea4707d23f229e4
  listConcat := some 0x93c42650b7ddb9f3296787e72737f30ea2129157711b8ad7542438538ce6d636a9b402f147999c88c8d3e2fabfcfd38a8cfd4c0dc83f48dae06683c48e78cc95
  listDropLast := some 0x318fbe15ca58ada85c10c4d7b698b2732aa54f685966e3be7541ee41265422284c05c0192fa7f646be9608528ff51e61b38a749988573b2c420faa3edcb1fd49
  listSet := some 0x8424a9775425344acce47d94ca9ba3d28887fb4759f8364e2bcaa148b3b46a289420a510204598e8d5b2b909cf4e6f39fece09b5a3477d25154c1610bf1b48e8
  listGetD := some 0x2f7e6e5ad2f72a66e9a68970e1613630c6084caa0bb1404b756527fee82e4f16deca19ba7fbcab46274ecad932b4b338c7514b122461b1ddb29df3bb479127c5
  uint8Type := some 0x32d1118f4c6c9c3ce820d83dbae1d308b2c4a9e48a52fd0c8d93d575db38ea9222888adaf5d309f706d43a783db87408954750b8c6ec90161be32247b238a44c
  uint64Type := some 0xd08fb99377e832ad6b38f3b1c26fb1836fddf7aa7e29ebc42f814777778cca4bbc94204741bdbf307a6f7a7b1e430525507e0a81924ff42a243d64f0e267bd5f
  arrayOps :=
    [ (.mk,                0xa1aef58d858770bc705d5c08dae726e7e489251d6c956979df9a2aeead64c725efc1a1cb117a56715da008d7382a6893a4505ad48df38a1ca58e41ae1335f048),
      (.emptyWithCapacity, 0x1fe960cf26a0f4a2577f66cf2b5df15cb351d24dfb08d5c560f9ff53f6533ec7116b3a370e96a77b3bad916fc85ff2e259b4fc484d96742e5bec1085d4ee4327),
      (.size,              0xbc858f88fc3968b95b0de1e80f91141a1ef68a06864d2e9816d4a66b0c11ec96f5d113418d599a9aa5192b1b7ac9c5bef7255e7db2c565075c5aced160d605d6),
      (.getInternal,       0x255572f0c7e63754794805783dec735e63b0e272ccd55f0106673d2d7e52bbb3ca95d0bf4bc0425c7c003ca20503ac81c7664a6cc5304a3ab11b0c8e23302471),
      (.getD,              0x26002db4d2453a3952bd2148cf0449e11714550437346a46c8f4388c37b54b53ee84ea7bbf956c33c0d7a138a67217e63f1313235b67404878a9f29120dcae2e),
      (.set,               0x636e07b45b0c1b9ec2e17274ef7d551f9a6c95a1d1ea2ab666c20c65227901f901b9a5dd002ad82be5bffc8d0f907f1521699a6b3c50b353bfc2d22ba06d7829),
      (.setIfInBounds,     0x45e0b0abc677a47b29ebc1364f5a9ef7d7c13ae34cddd4172a11fc24743db301c347814fe29a39e8c43e25c70f33c02587a048cb81d2e4bf8b869ce080970a0d),
      (.push,              0x63dc7124049aba9db417677235e979d3ac937685f411dacffe88164c09a7580ece6b8486cf49e3b586f33e166ac6d7443c74759c5ad35141a6cb95e01409f07f),
      (.pop,               0x8529618102d6c17882271771558c81c8453e42c59ed05b1d3db7b447b5d30aa5c8839e64f96418420d261897bf755d115653e10b89edaad295a237426b8a5cef),
      (.extract,           0x9b953da05bc47db41626143728a75faf1820e8d3dd1cfcc79404e5bc411dcfa6814c29759e93fac29b9de699dbf10841bb8c040f61c6a47dacab6613176a3f49),
      (.swap,              0xd249dd851e87f2be0e53fea7a186f87e4b005b7a91bf0ee9f299331a060cd6d89cb227edb0450e30d63378703b8b1e442dd85269b7fd36351ea44543b3afb362),
      (.toLimbs,           0xdf8cade7810c44f1b5fcc8238bc790a351fce0008cddaaacfe77107bc0d5782ae92459f2f94292dd20cc6a03f8048a4852bed26e67caf3a265493753071e122a),
      (.ofLimbs,           0x2d6e67d377f9ba6587825067458b01768a8094fd8bbfdc28b184ac2e142243041e5b5f87e1dfc9dffd2941e4dcbf7086459acafd8a961471e0809164777edd4f) ]
  byteArrayOps :=
    [ (.emptyWithCapacity, 0x048a8646d92e65fe115ab80c098979349dd77c0274868c0b2686bc5a2e990ebe2323ef0655e3c82a0e5a484a53b5551bca3772694f494571d734c26152349f48),
      (.size,              0xdfca9b2c2692585eed11cee5fce371b9b90551217bcd70fca94e975e5255c890c7f90ef54c3fe304feba7a930e9aad8b6c031bbbb2706a130a6ab16aea4abdc9),
      (.get,               0x6bf744fcc65907d791d5adcd945e637fb38d5cc2470b075f14b6229731f3c0945094d7fc019d50ae384c24ed2da87d229e012fe39550bac82661b197fc9ae0ec),
      (.set,               0x57349f2cd81b43e187785031ccc3a78832da700595ee968b885fb6db207a09892d3a204ecf8d1f73f366ae30331b4ec40be1b4f60f161b2f2ae9ef3de4ce7994),
      (.push,              0x85cb2f12e6d51721510d3245350d9a68034ed36838e730d75593c7fdcafd47123fbc57eb03324aeabe0fdd066b1b17291075bb071d7859de79f162ad9d777d0d),
      (.extract,           0x2c1e50f5e992a9d9dfa43563e1799fba40c4558e0abf0d49f4914645009863d4a3297c9bf1314b175b95b6ecf5c5101e509e3505b6bfd3685cfdd70244853840),
      (.copySlice,         0x999c2c672470772f85bb819e3c889551abf872a89466647201eb8bd2f454c9e46f4a3d8e7a5d2691eae840e459d428e7ab1f6c45de50b2a7f298c85d0e01d640) ]
  stringOps :=
    [ (.ofByteArray,       0x60ed603f5bef19d00fae58ac98e09fed92b6fe4f868e7d8066ae67206b7258818be74ef145b8461c06d6856616fa6277e0ce90b7945a77041cd03ec9ced6ecfe),
      (.toByteArray,       0x910d28b3224571c8f222829c0cdf3f8c9ae3e0d7646b3b858053a569457a74f4ad73c4d36126ec203a1745e717c46d90205d710d4f1b0605c5287fdc34cdc6e1),
      (.utf8ByteSize,      0x457ff0c8b07040ad739ec887ae8ca52c69da2d98b12621c46df3187733480686b319dc0aedfd7b8f20c8de3e5838281a86ace3c35327b915a94766f06b15d51e),
      (.getUTF8Byte,       0xbb7093a9862f385a735741950c65d62783142fa0d2b9af43f1ac944a41b78c0705c2918bc1e1b602da361b3e745a0c552ce6923fe23166ac98337b1d100c5353),
      (.push,              0xa65e3afa0faee73657b52af5f073aa102bab2e8b267dec7749f459166e17b5f3d204ded9f62a75b7133cca6105a7946cdac1941f6c0f7aa653bf8f6bca46783e),
      (.append,            0x2bf92bb90aeea338086565ac1b237302350171469e935ab126174da4b5423d56afc3cdc6f2e2db365fbf77ee6754242d0bcc237fd35b06a356a3b7d70599a858) ]
  arrayUget := some 0x8bcd54f7c5855e38a53ed90dfae106db140baee78c062efb237ddf85386dca694a5c60e4032b71ace6745e64e3449b17e2b2a54d64eaa699ffe3706c912f2e77
  arrayUset := some 0x5a148f97f7ae3bac0111ac9cb4938083fae95c3fc40300ce4d005ba2a0296257a46b75a4b119cd6e7bd27dae3ad0d9d16eb912e7327002c4d27cd1ffafb0468f
  arraySetBang := some 0x033dfef1b23f56c9b38108fab3bb9dc9109b7c592ddaf538cf54d1e68da06f1105b2248e447084f79ea1ab8da6a65387f4da747972a5062717d1f57e4bbffe72
  arraySwapIfInBounds := some 0xa39d823ece20ae45ab2868db1c4480949ba7e795fd3f15fca73c1d1f00f1ed21108e91eda0ebaaa711fd7179b5ad495fb9e119223e32b43bf7c3e4c23afd5240
  byteArrayEmpty := some 0x4f2111a47d6b5d5e0ef58deb73fa7d0ba7752dc5a54994da3ab01825844ce65141f1a35153a0cefe3c8f6fa476869dd1c54137eae9c9ba123a7970da8d8ff81f
  byteArrayUget := some 0x505550d63b262f58861a9d03102c05cfd37fc1bceb07563639c053110763146d8dce764c6b2cbd2f890c851c9ed0eb35c6ebe6198a76196b203377c0db86613a
  byteArrayUset := some 0xdb435805a22fa217dcb6c5ef98a06b0f8935174d6060f587a5d622ad8471b5223ba1dee8b0ff0119ffedc0e2c42777894cc505c58f5f7a4953f603618e1684b7
  byteArrayGetBang := some 0xa7ed4dbf89b3529c57fa7ba9df564941a7707efcb63f6ba9f8b640c54534f2bbac7ce7ad8404662be4a3a963ac12fc7ade5bebc88348fb3a9984b447a880834f
  byteArraySetBang := some 0x2245c5429bd15994ce5b353ebd2968805be4a387cd0822173f1dcf09edfcd638c92550f717d6ebeea2bd8bb83bda7c711fbd2f8be5e634630c74937714760be2

/-- Whether `p` binds 64-byte `B2M16` Lean `v4.37.1` pins. -/
def ArrayPins.isV437B2M16 (p : Program) : Bool :=
  p.known.pins.decIsTrue == Pins.v437B2M16.decIsTrue ||
  p.known.pins.decIsFalse == Pins.v437B2M16.decIsFalse ||
  p.known.pins.wordOp? .w64 .ofNat == Pins.v437B2M16.wordOp? .w64 .ofNat

/-- Whether `p` binds Lean `v4.37.1` pins (vs `v4.34.1` `Pins.fixed`). -/
def ArrayPins.isV437 (p : Program) : Bool :=
  p.known.pins.decIsTrue == Pins.v437.decIsTrue ||
  p.known.pins.decIsFalse == Pins.v437.decIsFalse ||
  p.known.pins.wordOp? .w64 .ofNat == Pins.v437.wordOp? .w64 .ofNat

/-- Select `ArrayPins.v437B2M16`, `ArrayPins.v437`, or `ArrayPins.fixed` to match `p`'s pins. -/
def ArrayPins.forProgram (p : Program) : ArrayPins :=
  if ArrayPins.isV437B2M16 p then ArrayPins.v437B2M16
  else if ArrayPins.isV437 p then ArrayPins.v437
  else ArrayPins.fixed

def ArrayPins.arrayOp? (pins : ArrayPins) (op : ArrayOp) : Option Nat :=
  (pins.arrayOps.find? (·.1 == op)).map (·.2)

def ArrayPins.byteArrayOp? (pins : ArrayPins) (op : ByteArrayOp) : Option Nat :=
  (pins.byteArrayOps.find? (·.1 == op)).map (·.2)

def ArrayPins.stringOp? (pins : ArrayPins) (op : StringOp) : Option Nat :=
  (pins.stringOps.find? (·.1 == op)).map (·.2)

private def resolvePin (p : Program) (pin : Option Nat) : Option CId :=
  pin.bind fun n => p.lookup (Pinned.addrOfNat n)

private def appS (f a : Term) : Term := .app f a .strict .rel
private def app2S (f a b : Term) : Term := appS (appS f a) b
private def app3S (f a b c : Term) : Term := appS (app2S f a b) c

/-- `@Eq.{u+1} T a b`. -/
private def eqTerm (eqC : CId) (u : Univ) (T a b : Term) : Term :=
  app3S (.const eqC [.succ u]) T a b

/-- Canonical `Array` equation statement over `Array.toList` (universe param 0
for polymorphic element type `α : Type u`, or monomorphic `Nat` for `size`). -/
def arrayEqnType (p : Program) (pins : ArrayPins) (op : ArrayOp) : Option Term := do
  let natC ← p.known.nat
  let eqC ← p.known.eq
  let arrC ← resolvePin p pins.arrayType
  let toListC ← resolvePin p pins.arrayToList
  let listC ← resolvePin p pins.listType
  let opC ← resolvePin p (pins.arrayOp? op)
  let u : Univ := .var 0
  let u1 : Univ := .succ u
  let typeU : Term := .sort u1
  let natT : Term := .const natC []
  let arrT (a : Term) : Term := appS (.const arrC [u]) a
  let listT (a : Term) : Term := appS (.const listC [u]) a
  let toList (a xs : Term) : Term := app2S (.const toListC [u]) a xs
  match op with
  | .emptyWithCapacity =>
      let nilC ← resolvePin p pins.listNil
      -- ∀ (α : Type u) (c : Nat), Array.toList (Array.emptyWithCapacity c) = List.nil
      let lhs := toList (.var 1) (app2S (.const opC [u]) (.var 1) (.var 0))
      let rhs := appS (.const nilC [u]) (.var 1)
      pure (.pi {} typeU (.pi {} natT (eqTerm eqC u (listT (.var 1)) lhs rhs)))
  | .size =>
      let lenC ← resolvePin p pins.listLength
      -- ∀ (α : Type u) (a : Array α), Array.size a = List.length (Array.toList a)
      let lhs := app2S (.const opC [u]) (.var 1) (.var 0)
      let rhs := app2S (.const lenC [u]) (.var 1) (toList (.var 1) (.var 0))
      pure (.pi {} typeU (.pi {} (arrT (.var 0)) (eqTerm eqC .zero natT lhs rhs)))
  | .push =>
      let concatC ← resolvePin p pins.listConcat
      -- ∀ (α : Type u) (a : Array α) (v : α), Array.toList (Array.push a v) = List.concat (Array.toList a) v
      let lhs := toList (.var 2) (app3S (.const opC [u]) (.var 2) (.var 1) (.var 0))
      let rhs := app3S (.const concatC [u]) (.var 2) (toList (.var 2) (.var 1)) (.var 0)
      pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} (.var 1)
        (eqTerm eqC u (listT (.var 2)) lhs rhs))))
  | .pop =>
      let dropLastC ← resolvePin p pins.listDropLast
      -- ∀ (α : Type u) (a : Array α), Array.toList (Array.pop a) = List.dropLast (Array.toList a)
      let lhs := toList (.var 1) (app2S (.const opC [u]) (.var 1) (.var 0))
      let rhs := app2S (.const dropLastC [u]) (.var 1) (toList (.var 1) (.var 0))
      pure (.pi {} typeU (.pi {} (arrT (.var 0)) (eqTerm eqC u (listT (.var 1)) lhs rhs)))
  | .setIfInBounds =>
      let setC ← resolvePin p pins.listSet
      -- ∀ (α : Type u) (a : Array α) (i : Nat) (v : α),
      --   Array.toList (Array.setIfInBounds a i v) = List.set (Array.toList a) i v
      let lhs := toList (.var 3) (appS (app3S (.const opC [u]) (.var 3) (.var 2) (.var 1)) (.var 0))
      let rhs := appS (app3S (.const setC [u]) (.var 3) (toList (.var 3) (.var 2)) (.var 1)) (.var 0)
      pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} natT (.pi {} (.var 2)
        (eqTerm eqC u (listT (.var 3)) lhs rhs)))))
  | .getD =>
      let getDC ← resolvePin p pins.listGetD
      -- ∀ (α : Type u) (a : Array α) (i : Nat) (d : α),
      --   Array.getD a i d = List.getD (Array.toList a) i d
      let lhs := appS (app3S (.const opC [u]) (.var 3) (.var 2) (.var 1)) (.var 0)
      let rhs := appS (app3S (.const getDC [u]) (.var 3) (toList (.var 3) (.var 2)) (.var 1)) (.var 0)
      pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} natT (.pi {} (.var 2)
        (eqTerm eqC u (.var 3) lhs rhs)))))
  | .set =>
      let setC ← resolvePin p pins.listSet
      let d ← p.decl? opC
      match d.type with
      | .pi _ _ (.pi _ _ (.pi _ _ (.pi _ _ (.pi _ d4 _)))) =>
          -- ∀ (α : Type u) (a : Array α) (i : Nat) (v : α) (h : d4),
          --   Array.toList (Array.set a i v h) = List.set (Array.toList a) i v
          let lhs := toList (.var 4)
            (appS (appS (app3S (.const opC [u]) (.var 4) (.var 3) (.var 2)) (.var 1)) (.var 0))
          let rhs := appS (app3S (.const setC [u]) (.var 4) (toList (.var 4) (.var 3)) (.var 2)) (.var 1)
          pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} natT (.pi {} (.var 2)
            (.pi {} d4 (eqTerm eqC u (listT (.var 4)) lhs rhs))))))
      | _ => none
  | .getInternal =>
      let getDC ← resolvePin p pins.listGetD
      let d ← p.decl? opC
      match d.type with
      | .pi _ _ (.pi _ _ (.pi _ _ (.pi _ d3 _))) =>
          -- ∀ (α : Type u) (a : Array α) (i : Nat) (h : d3) (d : α),
          --   Array.getInternal a i h = List.getD (Array.toList a) i d
          -- (IxMP lane R, E1: the default `d` is universally quantified, so at an index in range
          -- both sides are the element, whatever `d` is)
          let lhs := appS (app3S (.const opC [u]) (.var 4) (.var 3) (.var 2)) (.var 1)
          let rhs := appS (app3S (.const getDC [u]) (.var 4) (toList (.var 4) (.var 3)) (.var 2))
            (.var 0)
          pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} natT (.pi {} d3 (.pi {} (.var 3)
            (eqTerm eqC u (.var 4) lhs rhs))))))
      | _ => none
  | .mk | .extract | .copySlice | .swap | .toLimbs | .ofLimbs => none

/-- **The statement a representation primitive's entry theorem must have** (level-monomorphic,
over the program's pinned constants; `M` is `2^64` as a raw literal):

* `toLimbs`: `∀ n : Nat, @Array.toList.{0} UInt64 (toLimbs (Nat.succ n)) =
  @List.cons.{0} UInt64 (UInt64.ofNat (Nat.mod (Nat.succ n) M))
    (@Array.toList.{0} UInt64 (toLimbs (Nat.div (Nat.succ n) M)))` (`NatRep.toLimbs_succ_eqn`);
* `ofLimbs`: `∀ (x : Nat) (ls : List.{0} UInt64),
  ofLimbs (@Array.mk.{0} UInt64 (@List.cons.{0} UInt64 (UInt64.ofNat x) ls)) =
    Nat.add (Nat.mod x M) (Nat.mul M (ofLimbs (@Array.mk.{0} UInt64 ls)))`
  (`NatRep.ofLimbs_cons_eqn`).

The table reads one theorem per entry; the grounding reads the remaining two canonical equations
(`toLimbs_zero_eqn`, `ofLimbs_nil_eqn`) from the kernel's environment
(`IxCC.Grounding.natRepStoredB`). -/
def natRepEqnType (p : Program) (pins : ArrayPins) (op : ArrayOp) : Option Term := do
  let natC ← p.known.nat
  let eqC ← p.known.eq
  let succC ← p.known.natSucc
  let toListC ← resolvePin p pins.arrayToList
  let mkC ← resolvePin p pins.arrayMk
  let listC ← resolvePin p pins.listType
  let consC ← resolvePin p pins.listCons
  let u64C ← resolvePin p pins.uint64Type
  let ofNatC ← resolvePin p (p.known.pins.wordOp? .w64 .ofNat)
  let opC ← resolvePin p (pins.arrayOp? op)
  let nop := fun (o : PrimOp) (a b : Term) => do
    let c ← resolvePin p (p.known.pins.prim? o)
    pure (app2S (.const c []) a b)
  let natT : Term := .const natC []
  let u64T : Term := .const u64C []
  let listU64 : Term := appS (.const listC [.zero]) u64T
  let radix : Term := .natLit 18446744073709551616
  let ofNat (x : Term) : Term := appS (.const ofNatC []) x
  let cons (h t : Term) : Term := app3S (.const consC [.zero]) u64T h t
  let toList (a : Term) : Term := app2S (.const toListC [.zero]) u64T a
  let mkArr (l : Term) : Term := app2S (.const mkC [.zero]) u64T l
  let prim (a : Term) : Term := appS (.const opC []) a
  match op with
  | .toLimbs =>
      let sn := appS (.const succC []) (.var 0)
      let lhs := toList (prim sn)
      let rhs := cons (ofNat (← nop .mod sn radix)) (toList (prim (← nop .div sn radix)))
      pure (.pi {} natT (eqTerm eqC .zero listU64 lhs rhs))
  | .ofLimbs =>
      let lhs := prim (mkArr (cons (ofNat (.var 1)) (.var 0)))
      let rhs ← nop .add (← nop .mod (.var 1) radix) (← nop .mul radix (prim (mkArr (.var 0))))
      pure (.pi {} natT (.pi {} listU64 (eqTerm eqC .zero natT lhs rhs)))
  | _ => none

/-- Canonical `ByteArray` equation statement over `ByteArray.data` (monomorphic). -/
def byteArrayEqnType (p : Program) (pins : ArrayPins) (op : ByteArrayOp) : Option Term := do
  let natC ← p.known.nat
  let eqC ← p.known.eq
  let baC ← resolvePin p pins.byteArrayType
  let baDataC ← resolvePin p pins.byteArrayData
  let arrC ← resolvePin p pins.arrayType
  let u8C ← resolvePin p pins.uint8Type
  let opC ← resolvePin p (pins.byteArrayOp? op)
  let natT : Term := .const natC []
  let baT : Term := .const baC []
  let u8T : Term := .const u8C []
  let arrU8T : Term := appS (.const arrC [.zero]) u8T
  let dataOf (b : Term) : Term := appS (.const baDataC []) b
  match op with
  | .emptyWithCapacity =>
      let arrEmptyC ← resolvePin p (pins.arrayOp? .emptyWithCapacity)
      -- ∀ (c : Nat), ByteArray.data (ByteArray.emptyWithCapacity c) = Array.emptyWithCapacity UInt8 0
      let lhs := dataOf (appS (.const opC []) (.var 0))
      let rhs := app2S (.const arrEmptyC [.zero]) u8T (.natLit 0)
      pure (.pi {} natT (eqTerm eqC .zero arrU8T lhs rhs))
  | .size =>
      let arrSizeC ← resolvePin p (pins.arrayOp? .size)
      -- ∀ (b : ByteArray), ByteArray.size b = Array.size UInt8 (ByteArray.data b)
      let lhs := appS (.const opC []) (.var 0)
      let rhs := app2S (.const arrSizeC [.zero]) u8T (dataOf (.var 0))
      pure (.pi {} baT (eqTerm eqC .zero natT lhs rhs))
  | .push =>
      let arrPushC ← resolvePin p (pins.arrayOp? .push)
      -- ∀ (b : ByteArray) (v : UInt8), ByteArray.data (ByteArray.push b v) = Array.push UInt8 (ByteArray.data b) v
      let lhs := dataOf (app2S (.const opC []) (.var 1) (.var 0))
      let rhs := app3S (.const arrPushC [.zero]) u8T (dataOf (.var 1)) (.var 0)
      pure (.pi {} baT (.pi {} u8T (eqTerm eqC .zero arrU8T lhs rhs)))
  | .get | .set | .extract | .copySlice => none

/-- Canonical `String` equation statement over `String.toByteArray` (monomorphic). -/
def stringEqnType (p : Program) (pins : ArrayPins) (op : StringOp) : Option Term := do
  let natC ← p.known.nat
  let eqC ← p.known.eq
  let strC ← resolvePin p pins.stringType
  let toBaC ← resolvePin p pins.stringToByteArray
  let opC ← resolvePin p (pins.stringOp? op)
  let natT : Term := .const natC []
  let strT : Term := .const strC []
  match op with
  | .utf8ByteSize =>
      let baSizeC ← resolvePin p (pins.byteArrayOp? .size)
      -- ∀ (s : String), String.utf8ByteSize s = ByteArray.size (String.toByteArray s)
      let lhs := appS (.const opC []) (.var 0)
      let rhs := appS (.const baSizeC []) (appS (.const toBaC []) (.var 0))
      pure (.pi {} strT (eqTerm eqC .zero natT lhs rhs))
  | .ofByteArray | .toByteArray | .getUTF8Byte | .push | .append => none

/-! ## Certified table validators -/

/-- Expected type of a pinned 1-level-polymorphic `Array` primitive (`checkArrayPrim`). -/
def arrayPrimType (p : Program) (pins : ArrayPins) (f : CId) (op : ArrayOp) : Option Term := do
  let natC ← p.known.nat
  let arrC ← resolvePin p pins.arrayType
  let u : Univ := .var 0
  let typeU : Term := .sort (.succ u)
  let natT : Term := .const natC []
  let arrT (a : Term) : Term := appS (.const arrC [u]) a
  match op with
  | .mk =>
    let listC ← resolvePin p pins.listType
    let listT (a : Term) : Term := appS (.const listC [u]) a
    pure (.pi {} typeU (.pi {} (listT (.var 0)) (arrT (.var 1))))
  | .emptyWithCapacity =>
    pure (.pi {} typeU (.pi {} natT (arrT (.var 1))))
  | .size =>
    pure (.pi {} typeU (.pi {} (arrT (.var 0)) natT))
  | .push =>
    pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} (.var 1) (arrT (.var 2)))))
  | .pop =>
    pure (.pi {} typeU (.pi {} (arrT (.var 0)) (arrT (.var 1))))
  | .setIfInBounds =>
    pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} natT (.pi {} (.var 2) (arrT (.var 3))))))
  | .getD =>
    pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} natT (.pi {} (.var 2) (.var 3)))))
  | .set =>
    let d ← p.decl? f
    match d.type with
    | .pi _ _ (.pi _ _ (.pi _ _ (.pi _ _ (.pi _ d4 _)))) =>
      pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} natT (.pi {} (.var 2)
        (.pi {} d4 (arrT (.var 4)))))))
    | _ => none
  | .getInternal =>
    let d ← p.decl? f
    match d.type with
    | .pi _ _ (.pi _ _ (.pi _ _ (.pi _ d3 _))) =>
      pure (.pi {} typeU (.pi {} (arrT (.var 0)) (.pi {} natT (.pi {} d3 (.var 3)))))
    | _ => none
  | .extract | .copySlice | .swap => none
  | .toLimbs =>
    let u64T : Term := .const (← resolvePin p pins.uint64Type) []
    pure (.pi {} natT (appS (.const arrC [.zero]) u64T))
  | .ofLimbs =>
    let u64T : Term := .const (← resolvePin p pins.uint64Type) []
    pure (.pi {} (appS (.const arrC [.zero]) u64T) natT)

/-- Check a theorem-free pinned `Array` primitive entry `op`: exact 256-bit Ixon v5 address, safe
1-level-polymorphic declaration, exact Lean 4.34.1 type, and presence of pinned
`Array.mk`/`List.nil`/`List.cons`/`Bool` constructors. It reads no body and asks for no theorem.
What such an entry means is the source evaluator's hand-written list-level rule for the nine
pinned array constants (F6a, `Program.arrayValue`). For every operation other than `Array.mk`,
no theorem ties a theorem-free entry to the pinned Lean bodies, so it is refused by every
grounding check (`wordB` refuses every `.array` entry, and `arrayB` refuses every theorem-free
entry other than `Array.mk`, `IxCCGrounding.ArrayTheoremFree`; `Array.mk` is admitted in `arrayB`
only as the `Array` structure's constructor key via `ArrayMkOk`). The standard shape check
(`certOk`) has no rule for `.array` entries; the array-aware shape check (`certOkT`, E4) and
array grounding (`groundCheckA`) cover certified runs whose other array operations carry their
stored equation theorems. -/
def checkArrayPrim (pins : ArrayPins) (p : Program) (f : CId) (op : ArrayOp) :
    Except String Unit := do
  unless some (Pinned.addrNat (p.addr f)) == pins.arrayOp? op do
    throw s!"array: {op.leanName} address is not the pinned one"
  unless p.known.arrayMk.isSome && p.known.listNil.isSome && p.known.listCons.isSome &&
      p.known.boolFalse.isSome && p.known.boolTrue.isSome do
    throw s!"array: {op.leanName} requires pinned Array.mk, List.nil, List.cons, and Bool"
  let some expected := arrayPrimType p pins f op
    | throw s!"array: unsupported or missing pinned types for {op.leanName}"
  let ty ← match op, p.decl? f with
    | .mk, some (.ctor true 1 _ 0 1 1 ty) => pure ty
    | .toLimbs, some (.defn .defn .safe 0 ty _)
    | .ofLimbs, some (.defn .defn .safe 0 ty _) => pure ty
    | .toLimbs, _ | .ofLimbs, _ =>
      throw s!"array: {op.leanName} is not a safe level-monomorphic declaration"
    | _, some (.defn .defn .safe 1 ty _) => pure ty
    | _, _ => throw s!"array: {op.leanName} is not a safe 1-level-polymorphic declaration"
  if p.byStatement.contains f then
    throw s!"array: {op.leanName} was read by statement without its body"
  unless ty.nodesLe maxTermNodes do
    throw s!"array: {op.leanName} type exceeds node budget"
  unless ty.eqv expected do
    throw s!"array: {op.leanName} does not have the expected primitive type"

/-- Check an `Array` primitive entry `op` justified by stored theorem `thm`. -/
def checkArrayOp (pins : ArrayPins) (p : Program) (f : CId) (op : ArrayOp) (thm : CId) :
    Except String Unit := do
  unless some (Pinned.addrNat (p.addr f)) == pins.arrayOp? op do
    throw s!"array: {op.leanName} address is not the pinned one"
  let some expected := arrayEqnType p pins op
    | throw s!"array: missing pinned constants or unsupported equation for {op.leanName}"
  let some (.thm .safe 1 ty _) := p.decl? thm
    | throw s!"array: equation for {op.leanName} is not a safe 1-level-polymorphic theorem"
  if p.byStatement.contains thm then
    throw s!"array: equation for {op.leanName} was read by statement without its proof"
  unless ty.nodesLe maxTermNodes do
    throw s!"array: equation for {op.leanName} exceeds node budget"
  unless ty.eqv expected do
    throw s!"array: theorem does not state {op.leanName}'s reference-body equation"
  checkAxiomClosure p thm

/-- Check a representation primitive's entry `op` (`toLimbs`, `ofLimbs`) justified by stored
theorem `thm`: `checkArrayOp` for a level-monomorphic theorem whose statement is
`natRepEqnType`. -/
def checkNatRepOp (pins : ArrayPins) (p : Program) (f : CId) (op : ArrayOp) (thm : CId) :
    Except String Unit := do
  unless some (Pinned.addrNat (p.addr f)) == pins.arrayOp? op do
    throw s!"array: {op.leanName} address is not the pinned one"
  let some expected := natRepEqnType p pins op
    | throw s!"array: missing pinned constants or unsupported equation for {op.leanName}"
  let some (.thm .safe 0 ty _) := p.decl? thm
    | throw s!"array: equation for {op.leanName} is not a safe level-monomorphic theorem"
  if p.byStatement.contains thm then
    throw s!"array: equation for {op.leanName} was read by statement without its proof"
  unless ty.nodesLe maxTermNodes do
    throw s!"array: equation for {op.leanName} exceeds node budget"
  unless ty.eqv expected do
    throw s!"array: theorem does not state {op.leanName}'s canonical equation"
  checkAxiomClosure p thm

/-- Check an `Array` entry `op` justified by stored theorem `thm`: `checkNatRepOp` for the
representation primitives, `checkArrayOp` otherwise. -/
def checkArrayThm (pins : ArrayPins) (p : Program) (f : CId) (op : ArrayOp) (thm : CId) :
    Except String Unit :=
  if op.isNatRep then checkNatRepOp pins p f op thm else checkArrayOp pins p f op thm

/-- Check an `Array` table entry: when `thm == f`, validate as a pinned array primitive
(`checkArrayPrim`); otherwise validate against its stored equation theorem (`checkArrayThm`). -/
def checkArrayEntry (pins : ArrayPins) (p : Program) (f : CId) (op : ArrayOp) (thm : CId) :
    Except String Unit :=
  if thm == f then checkArrayPrim pins p f op else checkArrayThm pins p f op thm

/-- Check a `ByteArray` primitive entry `op` justified by stored theorem `thm`. -/
def checkByteArrayOp (pins : ArrayPins) (p : Program) (f : CId) (op : ByteArrayOp) (thm : CId) :
    Except String Unit := do
  unless some (Pinned.addrNat (p.addr f)) == pins.byteArrayOp? op do
    throw s!"bytearray: {op.leanName} address is not the pinned one"
  let some expected := byteArrayEqnType p pins op
    | throw s!"bytearray: missing pinned constants or unsupported equation for {op.leanName}"
  let some (.thm .safe 0 ty _) := p.decl? thm
    | throw s!"bytearray: equation for {op.leanName} is not a safe level-monomorphic theorem"
  if p.byStatement.contains thm then
    throw s!"bytearray: equation for {op.leanName} was read by statement without its proof"
  unless ty.nodesLe maxTermNodes do
    throw s!"bytearray: equation for {op.leanName} exceeds node budget"
  unless ty.eqv expected do
    throw s!"bytearray: theorem does not state {op.leanName}'s reference-body equation"
  checkAxiomClosure p thm

/-- Check a `String` primitive entry `op` justified by stored theorem `thm`. -/
def checkStringOp (pins : ArrayPins) (p : Program) (f : CId) (op : StringOp) (thm : CId) :
    Except String Unit := do
  unless some (Pinned.addrNat (p.addr f)) == pins.stringOp? op do
    throw s!"string: {op.leanName} address is not the pinned one"
  let some expected := stringEqnType p pins op
    | throw s!"string: missing pinned constants or unsupported equation for {op.leanName}"
  let some (.thm .safe 0 ty _) := p.decl? thm
    | throw s!"string: equation for {op.leanName} is not a safe level-monomorphic theorem"
  if p.byStatement.contains thm then
    throw s!"string: equation for {op.leanName} was read by statement without its proof"
  unless ty.nodesLe maxTermNodes do
    throw s!"string: equation for {op.leanName} exceeds node budget"
  unless ty.eqv expected do
    throw s!"string: theorem does not state {op.leanName}'s reference-body equation"
  checkAxiomClosure p thm

/-! ## Validator soundness theorems -/

/-- Verified certificate extracted from a successful `checkArrayOp`. -/
structure ValidArrayEntry (pins : ArrayPins) (p : Program) (f : CId) (op : ArrayOp) (thm : CId) : Prop where
  pinned : some (Pinned.addrNat (p.addr f)) = pins.arrayOp? op
  eqn : ∃ expected ty val,
    arrayEqnType p pins op = some expected ∧
    p.decl? thm = some (.thm .safe 1 ty val) ∧
    p.byStatement.contains thm = false ∧
    ty.eqv expected = true ∧
    checkAxiomClosure p thm = .ok ()

structure ValidByteArrayEntry (pins : ArrayPins) (p : Program) (f : CId) (op : ByteArrayOp) (thm : CId) : Prop where
  pinned : some (Pinned.addrNat (p.addr f)) = pins.byteArrayOp? op
  eqn : ∃ expected ty val,
    byteArrayEqnType p pins op = some expected ∧
    p.decl? thm = some (.thm .safe 0 ty val) ∧
    p.byStatement.contains thm = false ∧
    ty.eqv expected = true ∧
    checkAxiomClosure p thm = .ok ()

structure ValidStringEntry (pins : ArrayPins) (p : Program) (f : CId) (op : StringOp) (thm : CId) : Prop where
  pinned : some (Pinned.addrNat (p.addr f)) = pins.stringOp? op
  eqn : ∃ expected ty val,
    stringEqnType p pins op = some expected ∧
    p.decl? thm = some (.thm .safe 0 ty val) ∧
    p.byStatement.contains thm = false ∧
    ty.eqv expected = true ∧
    checkAxiomClosure p thm = .ok ()

theorem checkArrayOp_sound {pins : ArrayPins} {p : Program} {f : CId} {op : ArrayOp} {thm : CId}
    (h : checkArrayOp pins p f op thm = .ok ()) : ValidArrayEntry pins p f op thm := by
  unfold checkArrayOp at h
  by_cases hp : (some (Pinned.addrNat (p.addr f)) == pins.arrayOp? op) = true
  · simp only [hp, ↓reduceIte, bind, Except.bind] at h
    cases he : arrayEqnType p pins op with
    | none => simp [he, throw, throwThe, MonadExceptOf.throw] at h
    | some expected =>
      simp only [he] at h
      cases hd : p.decl? thm with
      | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at h
      | some d =>
        simp only [hd] at h
        cases d with
        | thm safety uparams ty val =>
          cases safety <;> cases uparams <;>
            try simp [throw, throwThe, MonadExceptOf.throw] at h
          case safe.succ n =>
            cases n with
            | succ _ => simp at h
            | zero =>
              by_cases hbs : p.byStatement.contains thm = true
              · simp [hbs] at h
              · simp only [hbs] at h
                by_cases hsz : ty.nodesLe maxTermNodes = true
                · simp only [hsz, ↓reduceIte] at h
                  by_cases heqv : ty.eqv expected = true
                  · simp only [heqv, ↓reduceIte] at h
                    exact ⟨beq_iff_eq.mp hp, expected, ty, val, he, hd,
                      Bool.eq_false_iff.mpr hbs, heqv, h⟩
                  · simp [heqv] at h
                · simp [hsz] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem checkByteArrayOp_sound {pins : ArrayPins} {p : Program} {f : CId} {op : ByteArrayOp} {thm : CId}
    (h : checkByteArrayOp pins p f op thm = .ok ()) : ValidByteArrayEntry pins p f op thm := by
  unfold checkByteArrayOp at h
  by_cases hp : (some (Pinned.addrNat (p.addr f)) == pins.byteArrayOp? op) = true
  · simp only [hp, ↓reduceIte, bind, Except.bind] at h
    cases he : byteArrayEqnType p pins op with
    | none => simp [he, throw, throwThe, MonadExceptOf.throw] at h
    | some expected =>
      simp only [he] at h
      cases hd : p.decl? thm with
      | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at h
      | some d =>
        simp only [hd] at h
        cases d with
        | thm safety uparams ty val =>
          cases safety <;> cases uparams <;>
            try simp [throw, throwThe, MonadExceptOf.throw] at h
          by_cases hbs : p.byStatement.contains thm = true
          · simp [hbs] at h
          · simp only [hbs] at h
            by_cases hsz : ty.nodesLe maxTermNodes = true
            · simp only [hsz, ↓reduceIte] at h
              by_cases heqv : ty.eqv expected = true
              · simp only [heqv, ↓reduceIte] at h
                exact ⟨beq_iff_eq.mp hp, expected, ty, val, he, hd,
                  Bool.eq_false_iff.mpr hbs, heqv, h⟩
              · simp [heqv] at h
            · simp [hsz] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem checkStringOp_sound {pins : ArrayPins} {p : Program} {f : CId} {op : StringOp} {thm : CId}
    (h : checkStringOp pins p f op thm = .ok ()) : ValidStringEntry pins p f op thm := by
  unfold checkStringOp at h
  by_cases hp : (some (Pinned.addrNat (p.addr f)) == pins.stringOp? op) = true
  · simp only [hp, ↓reduceIte, bind, Except.bind] at h
    cases he : stringEqnType p pins op with
    | none => simp [he, throw, throwThe, MonadExceptOf.throw] at h
    | some expected =>
      simp only [he] at h
      cases hd : p.decl? thm with
      | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at h
      | some d =>
        simp only [hd] at h
        cases d with
        | thm safety uparams ty val =>
          cases safety <;> cases uparams <;>
            try simp [throw, throwThe, MonadExceptOf.throw] at h
          by_cases hbs : p.byStatement.contains thm = true
          · simp [hbs] at h
          · simp only [hbs] at h
            by_cases hsz : ty.nodesLe maxTermNodes = true
            · simp only [hsz, ↓reduceIte] at h
              by_cases heqv : ty.eqv expected = true
              · simp only [heqv, ↓reduceIte] at h
                exact ⟨beq_iff_eq.mp hp, expected, ty, val, he, hd,
                  Bool.eq_false_iff.mpr hbs, heqv, h⟩
              · simp [heqv] at h
            · simp [hsz] at h
        | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

end IxCC.Src.Table
