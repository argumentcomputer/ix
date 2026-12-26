//! Hardcoded primitive content-addresses.
//!
//! Lives in `ix-common` because several crates need this table: witness
//! builders need it to seed primitives the kernel FABRICATES during
//! reduction rather than discovers by walking `refs`.
//!
//! Addresses are blake3 hashes of each primitive's Ixon-compiled form.
//! Regenerate with `lake test -- --ignored rust-kernel-build-primitives`, which
//! dumps the current `(name, hex)` pairs — paste the updated lines into
//! `PrimAddrs::new`. The Lean mirror is `Ix/PrimAddrs.lean`, which the
//! `prim-addrs` test compares with the live addresses.

use crate::address::{Address, AddressV1};

/// Hardcoded primitive addresses (for lookup in the env).
pub struct PrimAddrs {
  pub nat: Address,
  pub nat_zero: Address,
  pub nat_succ: Address,
  pub nat_add: Address,
  pub nat_pred: Address,
  pub nat_sub: Address,
  pub nat_mul: Address,
  pub nat_pow: Address,
  pub nat_gcd: Address,
  pub nat_mod: Address,
  pub nat_div: Address,
  pub nat_bitwise: Address,
  pub nat_beq: Address,
  pub nat_ble: Address,
  pub nat_land: Address,
  pub nat_lor: Address,
  pub nat_xor: Address,
  pub nat_shift_left: Address,
  pub nat_shift_right: Address,
  pub bool_type: Address,
  pub bool_true: Address,
  pub bool_false: Address,
  pub string: Address,
  pub string_mk: Address,
  pub char_type: Address,
  pub char_mk: Address,
  pub char_of_nat: Address,
  pub string_of_list: Address,
  pub string_to_byte_array: Address,
  pub byte_array_empty: Address,
  pub list: Address,
  pub list_nil: Address,
  pub list_cons: Address,
  pub eq: Address,
  pub eq_refl: Address,
  pub quot_type: Address,
  pub quot_ctor: Address,
  pub quot_lift: Address,
  pub quot_ind: Address,
  pub reduce_bool: Address,
  pub reduce_nat: Address,
  pub eager_reduce: Address,
  pub system_platform_num_bits: Address,
  pub system_platform_get_num_bits: Address,
  pub subtype_val: Address,
  pub nat_dec_le: Address,
  pub nat_dec_eq: Address,
  pub nat_dec_lt: Address,
  pub decidable_rec: Address,
  pub decidable_is_true: Address,
  pub decidable_is_false: Address,
  pub nat_le_of_ble_eq_true: Address,
  pub nat_not_le_of_not_ble_eq_true: Address,
  pub nat_eq_of_beq_eq_true: Address,
  pub nat_ne_of_beq_eq_false: Address,
  pub fin: Address,
  pub bool_no_confusion: Address,
  // Int addresses — see `Primitives` for why these exist.
  pub int: Address,
  pub int_of_nat: Address,
  pub int_neg_succ: Address,
  pub int_add: Address,
  pub int_sub: Address,
  pub int_mul: Address,
  pub int_neg: Address,
  pub int_emod: Address,
  pub int_ediv: Address,
  pub int_bmod: Address,
  pub int_bdiv: Address,
  pub int_nat_abs: Address,
  pub int_pow: Address,
  pub int_dec_eq: Address,
  pub int_dec_le: Address,
  pub int_dec_lt: Address,
  pub punit: Address,
  pub pprod: Address,
  pub pprod_mk: Address,

  // See `Primitives<M>` for the rationale on these — names previously
  // matched via name-based `is_const_named` and now resolved by address.
  pub nat_rec: Address,
  pub nat_cases_on: Address,
  pub bit_vec: Address,
  pub bit_vec_to_nat: Address,
  pub bit_vec_of_nat: Address,
  pub bit_vec_ult: Address,
  pub decidable_decide: Address,
  pub lt_lt: Address,
  pub of_nat_of_nat: Address,
  pub unit: Address,
  pub punit_size_of_1: Address,
  pub size_of_size_of: Address,
  pub string_back: Address,
  pub string_utf8_byte_size: Address,
  pub string_append: Address,
  pub string_dec_eq: Address,
}

impl Default for PrimAddrs {
  fn default() -> Self {
    Self::new()
  }
}

impl PrimAddrs {
  /// Addresses reserved for kernel-only reduction markers. These are not
  /// Lean constants and must never be accepted as user environment entries.
  pub fn reserved_marker_addrs() -> [(&'static str, Address); 1] {
    let canon = Self::new();
    [("eager_reduce", canon.eager_reduce.clone())]
  }

  /// Canonical content-hash addresses, hardcoded from the Ixon-compiled
  /// form of each primitive. Used by `Primitives::from_env` to resolve
  /// primitives against a kenv whose KIds live at canonical
  /// addresses. Regenerate with
  /// `lake test -- --ignored rust-kernel-build-primitives`.
  pub fn new() -> Self {
    let h = |hex: &str| -> Address {
      if hex.len() == 64 {
        let padded = format!("{}{hex}", "0".repeat(64));
        Address::from_hex(&padded).expect("invalid primitive address hex")
      } else {
        Address::from_hex(hex).expect("invalid primitive address hex")
      }
    };
    PrimAddrs {
      nat: h(
        "77ee2c2caeade260a5cbe8b5bad3d105a3a8f463130b1489d4cda7ba55c5ebe65155d53b1f1c44da44cebc1b1fc4397adb77d42f675c9aaf192fc0d5a55c2200",
      ),
      nat_zero: h(
        "1e9a4fee41069a484e3362c2b239452f82c4ccc1df8f1f27cff6950a25755d9c2b898ed098eb049e26a505935309acdd268368c916f37775a0a20c5195c89a96",
      ),
      nat_succ: h(
        "4e62b06548f29fada8b557c9c58e712d59288c400bce284795654046641ecf6e68cccc7d72e45d372d590587b1815dd20b879d4c5b30c02d4a3cbdae75944c57",
      ),
      nat_add: h(
        "7779a8bd6c6ce6c3d01752dda70a33a7b856f52cc6e44e1b3d56cbe63928169f8798c208e5a01a4973dfa418f8f373bc65add72032cb711820c3b7815dcb8d76",
      ),
      nat_pred: h(
        "e63bc3eaefb16e744e7f22f5bb7428cf5bc60c25c5e7680fecd4de9d1feaebc73bad0f1799efbdda223baf037f102aae59088c9f2e823a10f509f83058603fe8",
      ),
      nat_sub: h(
        "23875888ca008ee9e948b6d88adccfdd0c956439466639932f583d21214da3f100774fe695f5b523659d882027a297492199d37372cf498a884de9333e4d7de3",
      ),
      nat_mul: h(
        "595f0380316bbc9c6e89e75e48823ce0dee79563be5382dcce4fdde21b12b3bd6907b0ea121c99ddc02eb5dd2e6645be629354990f7985d0a79e97a044e1070c",
      ),
      nat_pow: h(
        "25b1d73a92b2aead903884832d9504d1e386db9f96c24e0e7b641f1ea8052f98241f6f80aca7547a14172cd09240c625b203ba42101872707ac9b3ed6ffb6c56",
      ),
      nat_gcd: h(
        "b97be88933b37e4de7ef307b1b6a0bc63915570fe91054ec7f8a82608bc9baa05a7d22ad1d34f27b47071a96aec7f144690cd4f10e121dd89ea8611480127130",
      ),
      nat_mod: h(
        "1a3a6baf0743ee90c263c9b5580a7d6a4f762dc59d575df11d0488d0ddb8ff3140171939d68ff261a702b6fd5def00a27db539ba37ed1fa009893954554c5670",
      ),
      nat_div: h(
        "bc6463fc7ab644b16f8d4ebf3f08598c383adb239a4f8a0e564e9f865c2a6be14ce5dc245ebde455ff7d0494ede381d6b06f01bc15f0b3d0ab5b79b3b647b8d2",
      ),
      nat_bitwise: h(
        "482795a853f1c62c10dfc67b2833c28bac5200feb9ea6aeb253e1fc9df23928c3cd8086168e0240c52bc1e225d65fa92381cebc29ddfd8bf87d40d257426b234",
      ),
      nat_beq: h(
        "77b3e7ce8ff957255baa6337022bbb30246530753f4628c96501a33fa95872065b23a388f0f3fc8fa36053d3be54d584da79c7b2c5934e4f570c966731bd7c8d",
      ),
      nat_ble: h(
        "c1c2bb00575dd073a23845530e19c6438628d5454f52fe512df9aad270eb55b0c23ee354e5e6ab913427cf19dbea47f3b6c75e4224886c9d6e5b78b381cc3327",
      ),
      nat_land: h(
        "a53caf73743a8c1db3e278dad81bc303ed9f00cf70bcad2f5011a31167b6330f33ae53276ca26452d2943cd638ecc04cd7db26ba3784f0950b1314f633d86dea",
      ),
      nat_lor: h(
        "d999a7cb97719e851931c5af140a755e7186106472ede2f8f3df6dbefe5c629193d94f178468a0d9f12baf12b1ce206f9663242dbd610c37f0ea6c17c7e6582e",
      ),
      nat_xor: h(
        "c4d64ad7daddbfed894042118fbd809d91e9bebb3c0fa3d96759e40991074edbaff0ac4ddd9a398c5603e7acab679f4ab38d016c37eb13c6b7a46a2475a25b9c",
      ),
      nat_shift_left: h(
        "11a4e30e056f954bc94176b776e1600395dcaf55ca48a56a203e528191a9572b4f606e128060fd194a962de5745a08cb522e33d69978df2136d3b3791c22731e",
      ),
      nat_shift_right: h(
        "0ef1a4373795a658c9d558e17625361234a45076d860d20f3429912e4c8c65f6046b62e7821993856da1418b49f156afdc19f574c05ef68c007fe20e485b9dbf",
      ),
      bool_type: h(
        "6c17944c963eb670eb627cc47e7294af10e52907ead93a3faa8234b5d7558e58d1f582d11e3ed88126d71cc92a117c46a62cee9bd089fec14185f86770f57a74",
      ),
      bool_true: h(
        "6695ff2edc951bba52a144bb6e4b10addbeb8118410d79992fefb4beb795bdc770eca291bb25c3d9aeacb8bfbd79d6b22395dc02facf50654f2bae7b15672cfe",
      ),
      bool_false: h(
        "b0e270717dd34ed3b92c7857f5272e46842c780094aa42a71e4cc2afef881665e7d4921b9d3dea06f5128b87fd8e5d9d96bf2d45dbf6de5639d44b65e84f8f60",
      ),
      string: h(
        "45db2cbdde64532cda3dbd0b1bf97d3bfb4f0806cf8cc54454bd5cdb7164caf428fbf961cd3dda135c7454ff1f7bdf397878458e7d3593c6b9f06eada72ba178",
      ),
      string_mk: h(
        "32417df350647a0fea2c416df1d007c01976ba4e542c79448c060e020351e0eb8fe9048bdb26be7752254b0890449aff1dc72edea5487b95833204226c153713",
      ),
      char_type: h(
        "eeb84d516e81884d8efacc7528d8ede714896ee457a66584b3967a21931a385c4d8ce7b8a66da9a554364c63f920d9cd5882a4973a8edc9b09e9f1865b718861",
      ),
      char_mk: h(
        "e33e1113e9e6f4f14d123d060cac1f1621cc7a702cd5f183dad92ee8b856435819947c212f342573dd92eee956e056ac92eaa138ec7b3b54dd99b7fe74b58c81",
      ),
      char_of_nat: h(
        "3dfab72a1f00edb954b3f7d11d1040a9f1d2434ba82e5df5177932e0b1df7909f4247f24f3dd93dc91bdeb51523f89be8c64e6c6aa8abeb3521cdd9d277c2019",
      ),
      // NOTE: `String.ofList` and `String.mk` share the canonical content-hash
      // because both compile to the same Ixon form (a one-constructor `String`
      // built from `List Char`). The Lean-side deprecation of `String.mk` in
      // favor of `String.ofList` is orthogonal to the compiled representation.
      string_of_list: h(
        "32417df350647a0fea2c416df1d007c01976ba4e542c79448c060e020351e0eb8fe9048bdb26be7752254b0890449aff1dc72edea5487b95833204226c153713",
      ),
      string_to_byte_array: h(
        "910d28b3224571c8f222829c0cdf3f8c9ae3e0d7646b3b858053a569457a74f4ad73c4d36126ec203a1745e717c46d90205d710d4f1b0605c5287fdc34cdc6e1",
      ),
      byte_array_empty: h(
        "4f2111a47d6b5d5e0ef58deb73fa7d0ba7752dc5a54994da3ab01825844ce65141f1a35153a0cefe3c8f6fa476869dd1c54137eae9c9ba123a7970da8d8ff81f",
      ),
      list: h(
        "082deaaf9c2459b48965c30918dd80e66929bcaf25cb1228f98f03bdcd0735cf72cc4d7485bf503fea19b8f0c303626873297196676f6225cc7beb2a8683b664",
      ),
      list_nil: h(
        "e5e1a5847bc46e0c3fe237af235765ceb34c4f3ea931eae5dabb2b690844fe3582e3caab7265efa6b6ff49fd6f5340b540c061305829b69effe1a42e34d36a9d",
      ),
      list_cons: h(
        "f8d0f1f511e15e10731870746486960378c624d2218b3180a388e071fd5b8a35f1428f385b9da464e5bb7f3ca681e416f2fae8daad6dda26511d133a57e88c80",
      ),
      eq: h(
        "0f4227fbb0a9783d420a3abe25a5529e4b507f3b7ec58de07e99c1f291fdfee8e3ea8b63d1b53f599b986dd3828c13885dd5e037b95f5f74ce8cefc0835be783",
      ),
      eq_refl: h(
        "7ef64e284ba361e6f928fd0cf645bfcf44680a6c16cc8e07ed968f394b1ed9729140493a7b904e5ed300e2e6bcaa065d2bf09d98d9b07915c56a6b33af77f5cf",
      ),
      quot_type: h(
        "1940a03f1387f6295727a9719424698e55ee5b306a8f1877df2ff7f7bb0d16728d05a084ca64e3d38eafc6f3859944894391deeb083356ce6a1c374825eddf61",
      ),
      quot_ctor: h(
        "9b3f773c384b5ac9f0c3e9c2d5c4b95a393fd6c325454e06b156668f00ec16fe68dcdd48f0a03aa2532b0b563efd9164cef683b40571f213b0504b54312d896b",
      ),
      quot_lift: h(
        "8f4105642e54aece8b1e48e9ad9e1e87bdff12ed2651233aa82255c810c1a3d0a9ef43a3ce13f4063285fb5f40b9387b0ee7c73c8100a2deee95f4dd3c750d4e",
      ),
      quot_ind: h(
        "95796435a380c87735354ab4135758bca41ab90b4e77dd936ea6aba3a843e526d0b23fbde93d3c6645919ffdd538388ed03522bcb31a928de36f1fdd3409ac35",
      ),
      reduce_bool: h(
        "6f934549cecd15776349147cb2d7b2161caae5ea2af0e5f773bf6e96a34501dd",
      ),
      reduce_nat: h(
        "9ff7e16f724d7aee1243b6b670cd19c13e153d7a7472789a9b5a6d68224963ab",
      ),
      // Synthetic kernel-only marker. This is intentionally not the compiled
      // Lean content hash: `eagerReduce` canonicalizes to the same content
      // address as the real Lean constant `id`, so address-only dispatch would
      // give ordinary `id` terms special reduction semantics.
      eager_reduce: h(
        "ff00000000000000000000000000000000000000000000000000000000000003",
      ),
      system_platform_num_bits: h(
        "2f0e6f15d3c0661858e38909f5307499a87056f931c15dc2dfa08644dbf6be3989883553f4e7328214233ea3ea1e13a5d6ac3dc8d7e748cca1177537ed08655c",
      ),
      system_platform_get_num_bits: h(
        "65c896c249bb727b19d85e87f1ef0a369ec80a374aaaec40f050706edd9b96ec2e8e6363f8dcada83d8458ad3d2e44da21f1dc77a262f70ad35752bd96cca1f0",
      ),
      subtype_val: h(
        "be3128155d3dc2746032a5b8201c1aa6dd888e23755b2f828c86388e70fb0d6568bd8a992d5da31747025bb54fe39aff570cb3da3f76990b0fb157221392bcbf",
      ),
      nat_dec_le: h(
        "171282074cf24faf42ed28e45e0a0a7eb503be54fb800a4f1ab989c55e5194e5a6a61f8107126f71dbf3dfa7eac2f40b415b8bab46c55819174854565b212850",
      ),
      nat_dec_eq: h(
        "a0982c662ef45e8c566700588464f72163cd788a162d876b31c966ace848f285be51ce1738542bdab09507fb6a50286578350e92f7a230834d1a98a259a3acf8",
      ),
      nat_dec_lt: h(
        "06af75295faa6c35726507bad9beafc0da413828e257e980bb646f0ee452787b21ccfc6985de5797d248d1287ae9f0c63f08ed8b739b7c54be289b5dd9066305",
      ),
      decidable_rec: h(
        "75b0ae59330e15dd5a961d31ef283e929759719fc39ff2e7684a43927a650340130c7da7f4a2fc3d241f8179d7f7713f2554da568538e4f3b08cfb00e8558fb7",
      ),
      decidable_is_true: h(
        "fcefcf8b0054690c27378fa4bd0c6d79f21250f47582c41072c2b64ad5bec2c9283e94da35830b0278e2485fe38d5cc10222f269e7f632d0d3ec8f1a5bf88042",
      ),
      decidable_is_false: h(
        "dfa0a7ecb06aacab107049383c7f287c77cd7dcaa38a0912cc9451f26e837a2736ed42ed1b58a5b44a46f61a4e32612ae20f6c5cd73414273ff541a2b95e8eab",
      ),
      nat_le_of_ble_eq_true: h(
        "5eade09e49c498168da3e7e2bda62d90a9741b501a4c0920d8eed81921865bc6a708ce37a6a269c7be2eac5be4f4e72857d4bbdbfff5b400915fb9437b8a520c",
      ),
      nat_not_le_of_not_ble_eq_true: h(
        "5b0580f80eae2647c9d6b7042791ab6078975a40804ceb45eabed369dbe340f4c9d4d187e506f40e4946e798231a1e05ae68bf37a19235a404ffb0bdd9d6a0c8",
      ),
      nat_eq_of_beq_eq_true: h(
        "2f08c2e8577ad0ea639d2e7b0234e2fe7ca3ef69a560c2cb4ee3c195af51b8fcea9290c555bfd351507f48eb48560033800682d05232a30ba3fbfe0a3c837253",
      ),
      nat_ne_of_beq_eq_false: h(
        "c12ea2220113d90b802f35b20ac4b35d522e267c9c12fb28a70bfc71cd1470049590697704d1594c3d1467de378714e7a51d7a7841cd65c74da2b962744b81af",
      ),
      fin: h(
        "58a2e2f27c1e93d667007294338962a8f7dfa5f1cf5d79bdc82a80b3577b538a232eb68032df6e1c6b58ce8a4bcb401fade023026dd0dbf6edec6d283813488b",
      ),
      bool_no_confusion: h(
        "beb74e24dd7f8c1e6ecdea4984e4f90ad0b2645958f9015e91b4ed2f1600c6c5dc5f7a187955d3f16db1204245a24f7604b5a62ba52333a462e16fae9dc2fc9c",
      ),
      // Int primitives — canonical content-hashes from
      // `lake test -- rust-kernel-build-primitives`.
      int: h(
        "21ae3549c0fd88023bb9f4111e0d8460146f7783b35f8b01204f6762c20ebc085a6ba6832e8b2bc47c9552fcf8e58629bcbc5c376c6e7683a10685649000fb02",
      ),
      int_of_nat: h(
        "fd75c5c7c3c4726dfae71fea92623089901166b60afb16dc89d815adaec40760197e109a3c9fa7c534e73ff0bfd90924ee99c4d008ff186b20eda411d865d480",
      ),
      int_neg_succ: h(
        "48c342c36ccdf70062a993317d627045afabd499a6adc012e932345d86e240ee5f9872a922cc3043cdfc3bba21b8233910ee63acc831304b482654eddaf00fdc",
      ),
      int_add: h(
        "e69030622130349b3e9d59b26e2c6a54df6ba9a9eac21de09e1dd85bdd89d1f6d6a93cf6b6167ef3db2130ebc38df1328dcac2034b843159646f2121fddba141",
      ),
      int_sub: h(
        "f1a23a47d61e3a662174a428482f06ac10166e238175e03b13cccb539dc9c37cc26da00f69bcd32e91f59fd1bd4b873dac0c43e188be02edce75371c1b4bc8e5",
      ),
      int_mul: h(
        "cf49bdb0e3c7c8944abd299058a5e02a421a129c3585c5f95f55f983bfc586e555a28346c1a03a9ffe61ac94becfc5f1304fc987490b8681195a19d68106484c",
      ),
      int_neg: h(
        "c740a6f8b2dd9a77a7d6f303434b1ef7cfc4542d1a8aa4df7a47efe9ca2eb0895f78b46e8a287e8f9e000dcd5f2899dae726b461cd93225707f0534ab77e13d8",
      ),
      int_emod: h(
        "dab8d7214b8f10c1ade9540d70c39cbf6d63cb61c543efb8c772c48e1b4a2f9f414a681a09e075eb2c09999b1d13ab0a313a933b5c299f25a4255030b2f3178c",
      ),
      int_ediv: h(
        "6e7db8b03ed75d0880d1bbb882b4600b4ff3292513ca42dfab379d75d0cbbb366357eee78045646b485ab3a1ec2042f8bb9c62c5421638d52c4821869e9fd5ad",
      ),
      int_bmod: h(
        "65a8e87ba06567e602e228d48e185e33a961b934d9e1766fc9f2e16dfe8198ca5ed6bdaad077d1e4324fce6fbecae3870a9e385f6ce88bb5d93610dd17f9fc15",
      ),
      int_bdiv: h(
        "f6ac50c0a7f878dce0c202361d0497e179eeba2906706dd759002780aca0548916ad259b59d46181f1db71c6740e37adef55c2cc8604bcea990f0e2feea89cfc",
      ),
      int_nat_abs: h(
        "7339bc9f3927789d01b3856ce4aad5d9ee3a4ba737e0fdc68dbb7e6573fa40bd516fa1bb4685a6e691e5ef297fb565a5998381aabe400a413fa6f3fc6a2fcf37",
      ),
      int_pow: h(
        "9bc7273401c4b0df322b03bab186e98f6e12257c855229bfe22b84cd3ed742790e7b8f3f9881526f3c92c38ad97db51bac5244d3b1dc652860a3b0442160dfef",
      ),
      int_dec_eq: h(
        "3874c86936336df62844bc9c9f5b17f149327a74d5b2c08667984b4a501dfa005768ad35ff37f56f6a0bd9e3ed8bc15bc910f378d612c1fc8cd9b11ec4956e60",
      ),
      int_dec_le: h(
        "617528d31ec587b427e99be610828758dc1f40564e832801796f18fd8954be08db6e9f172247b6a640c5ec9a57e896d941141e2f336e83efc8dfce37ae04b9a1",
      ),
      int_dec_lt: h(
        "9787281ef42130e3c35304c0397e240cf3c37e568bfd982bf1205e92e877ca9af122df0661df8511061934d4b14dfd4cef774568f6f5533e6b2a660a7d04dfe6",
      ),
      punit: h(
        "9ec05b337e654310dca06826f02a2c5933be14684285fbad46f586939d3b1c7855930ea869afccbd5774e4e22996e25f28ec49909d6439bc085aea3d6a42dec9",
      ),
      pprod: h(
        "6ce6ab9cc98c9d8514c31bc82c6000bb02b53e0fe6ae1866816a70ec20f90f08c64b206645354087fc9a66a43043712ed4ad9f042db51ec4c5aae89291750830",
      ),
      pprod_mk: h(
        "80315135b8934421e7653134984acdf909b2e000b3ae08774c417e424588915ee0b00352bb4f5b346e41f4c795f9c8eedce0e9eec8a79c9db8663260299d41c1",
      ),
      // Names previously matched via `is_const_named` in whnf.rs.
      // Canonical content-hashes from `lake test -- rust-kernel-build-primitives`.
      nat_rec: h(
        "e618d9ade721f24ea14e1707f6f215de07061fda009600a04f687a1276181064a069eab9460efc387ba6689708d8b3ee486ba479be637ce38a2d0e20e5e36be4",
      ),
      nat_cases_on: h(
        "589199e477f9c97671cbe64eeeef8f208d3c54470fd348fa9b7e56db1894c05256df4802e3153974fe80bee02dec2c4058afaeba7af280f859f03e995a076402",
      ),
      bit_vec: h(
        "955388e9d7941bbdf768f2deb34e8fb634928325a959f69388ad4feb766534bd9edb3867cb4268949ec3cb733c7bbc3df3fcc31321e2018825dd3043b88fe9b1",
      ),
      bit_vec_to_nat: h(
        "cf954fe4cdf38245228349d4b2c6ca14925b1d669d8187e0d82d425e6022a5c916db9a3609cb3a0b33b0b846419bbe6316a4fa0f61954fabd5944b54c0cef1af",
      ),
      bit_vec_of_nat: h(
        "0dc34bef6c497ea0d0dc0e2c75a50188756ec192f4a968b5502e754d3612c419f19e0a1a93f49095917abbe2b688380533ab309d32e093d91e0e94dcac694045",
      ),
      bit_vec_ult: h(
        "0a2b0599c82699475527b4e8848e265e56d50686c04c29775931b050c9a1d903f15c469911ac24b56af562ec8eafa60af990850b44d5516c0c72c1b2c9b7c32d",
      ),
      decidable_decide: h(
        "a50f835f6cc77062e19e74a581aacd440246cfd6f9b5071f6ad523946647676d4b775613efccf23f82851e8cec4f28c70cfd1cf4ded4851a69874c3abdee36f0",
      ),
      lt_lt: h(
        "3f3d0902a8a96499512786fa2fedf44aee66d4f08fd9ea4441d143fda402a02cdb349f21d988ce8931c35025ace290cc5fdad161351a6b1e0d7b119994555ffb",
      ),
      of_nat_of_nat: h(
        "9f5501b6e29a2cc074f78d1fbce07aa9bed57d5640c5008750354c986ff0884e3e1e4115918fd6436aa36156830cfa0bf951c3013f348aea9f4416084de720a5",
      ),
      unit: h(
        "0efe561854273c87f6aa175312105ec878f4ad4b05105f70d1d5edbe79a3a676d5a49546d7b1c0cd3ced1471a2f94e5451929d01ca27f4abb3e166583758bc2e",
      ),
      punit_size_of_1: h(
        "6becd407aefc136c13e58dc3f117c5af6e1081f98eef612e6549183df54e24866b4ea23d9d7f858f68f661b60c77556c84a857fe341f7c40cc2ab286f7657fa7",
      ),
      size_of_size_of: h(
        "e01fd33e33db95534975de9aad4a1a55c812f1de13d690d7e4c2d4d696487cb428623bacc355c26f5a95960f04470064be9bf4679ea403156a65ba610891ee20",
      ),
      string_back: h(
        "2d18dc79fb7f82ac42329991a52a20717e76f11765bca314930bd5f8d54a9d53ca9250945d4d3f5bb8efefa76acbecefb54632a677b6aa77f23c8abdbe8d49f6",
      ),
      string_utf8_byte_size: h(
        "457ff0c8b07040ad739ec887ae8ca52c69da2d98b12621c46df3187733480686b319dc0aedfd7b8f20c8de3e5838281a86ace3c35327b915a94766f06b15d51e",
      ),
      string_append: h(
        "2bf92bb90aeea338086565ac1b237302350171469e935ab126174da4b5423d56afc3cdc6f2e2db365fbf77ee6754242d0bcc237fd35b06a356a3b7d70599a858",
      ),
      string_dec_eq: h(
        "73a41abca255fc6bd812149b96457c13a9015b2d061e1c051fa40ddbd854e645bb7753ea765d716d410b8c91e447502b31e33d289f7be1d640ae074f919e4b49",
      ),
    }
  }

  /// `(lean_name, canonical_address_hex)` table from `Self::new()`,
  /// in the same order as `Tests/Ix/Kernel/BuildPrimitives.lean`'s
  /// `kernelPrimitives` array. Used by the live-parity test
  /// (`testPrimitivesParity`) to detect drift between hardcoded
  /// addresses and freshly-compiled ones: if any future
  /// compile/serialize change touches a primitive's content hash,
  /// the parity test fails with a printable diff before the
  /// breakage propagates to downstream consumers.
  ///
  /// Keep entries in lock-step with `kernelPrimitives` (same names,
  /// same order). The `eager_reduce` entry is intentionally a
  /// synthetic kernel marker — not the compiled Lean content hash —
  /// because the real `eagerReduce` canonicalizes to the same
  /// address as `id`; see the comment on the field in `new()`.
  pub fn lean_parity_table() -> Vec<(&'static str, String)> {
    Self::parity_table(&Self::new())
  }

  fn parity_table(p: &Self) -> Vec<(&'static str, String)> {
    vec![
      ("Nat", p.nat.hex()),
      ("Nat.zero", p.nat_zero.hex()),
      ("Nat.succ", p.nat_succ.hex()),
      ("Nat.add", p.nat_add.hex()),
      ("Nat.pred", p.nat_pred.hex()),
      ("Nat.sub", p.nat_sub.hex()),
      ("Nat.mul", p.nat_mul.hex()),
      ("Nat.pow", p.nat_pow.hex()),
      ("Nat.gcd", p.nat_gcd.hex()),
      ("Nat.mod", p.nat_mod.hex()),
      ("Nat.div", p.nat_div.hex()),
      ("Nat.bitwise", p.nat_bitwise.hex()),
      ("Nat.beq", p.nat_beq.hex()),
      ("Nat.ble", p.nat_ble.hex()),
      ("Nat.land", p.nat_land.hex()),
      ("Nat.lor", p.nat_lor.hex()),
      ("Nat.xor", p.nat_xor.hex()),
      ("Nat.shiftLeft", p.nat_shift_left.hex()),
      ("Nat.shiftRight", p.nat_shift_right.hex()),
      ("Bool", p.bool_type.hex()),
      ("Bool.true", p.bool_true.hex()),
      ("Bool.false", p.bool_false.hex()),
      ("String", p.string.hex()),
      ("String.mk", p.string_mk.hex()),
      ("Char", p.char_type.hex()),
      ("Char.mk", p.char_mk.hex()),
      ("Char.ofNat", p.char_of_nat.hex()),
      ("String.ofList", p.string_of_list.hex()),
      ("List", p.list.hex()),
      ("List.nil", p.list_nil.hex()),
      ("List.cons", p.list_cons.hex()),
      ("Eq", p.eq.hex()),
      ("Eq.refl", p.eq_refl.hex()),
      ("Quot", p.quot_type.hex()),
      ("Quot.mk", p.quot_ctor.hex()),
      ("Quot.lift", p.quot_lift.hex()),
      ("Quot.ind", p.quot_ind.hex()),
      ("Lean.reduceBool", p.reduce_bool.hex()),
      ("Lean.reduceNat", p.reduce_nat.hex()),
      ("eagerReduce", p.eager_reduce.hex()),
      ("System.Platform.numBits", p.system_platform_num_bits.hex()),
      ("System.Platform.getNumBits", p.system_platform_get_num_bits.hex()),
      ("Subtype.val", p.subtype_val.hex()),
      ("String.toByteArray", p.string_to_byte_array.hex()),
      ("ByteArray.empty", p.byte_array_empty.hex()),
      ("Nat.decLe", p.nat_dec_le.hex()),
      ("Nat.decEq", p.nat_dec_eq.hex()),
      ("Nat.decLt", p.nat_dec_lt.hex()),
      ("Decidable.rec", p.decidable_rec.hex()),
      ("Decidable.isTrue", p.decidable_is_true.hex()),
      ("Decidable.isFalse", p.decidable_is_false.hex()),
      ("Nat.le_of_ble_eq_true", p.nat_le_of_ble_eq_true.hex()),
      ("Nat.not_le_of_not_ble_eq_true", p.nat_not_le_of_not_ble_eq_true.hex()),
      ("Nat.eq_of_beq_eq_true", p.nat_eq_of_beq_eq_true.hex()),
      ("Nat.ne_of_beq_eq_false", p.nat_ne_of_beq_eq_false.hex()),
      ("Fin", p.fin.hex()),
      ("Bool.noConfusion", p.bool_no_confusion.hex()),
      ("Int", p.int.hex()),
      ("Int.ofNat", p.int_of_nat.hex()),
      ("Int.negSucc", p.int_neg_succ.hex()),
      ("Int.add", p.int_add.hex()),
      ("Int.sub", p.int_sub.hex()),
      ("Int.mul", p.int_mul.hex()),
      ("Int.neg", p.int_neg.hex()),
      ("Int.emod", p.int_emod.hex()),
      ("Int.ediv", p.int_ediv.hex()),
      ("Int.bmod", p.int_bmod.hex()),
      ("Int.bdiv", p.int_bdiv.hex()),
      ("Int.natAbs", p.int_nat_abs.hex()),
      ("Int.pow", p.int_pow.hex()),
      ("Int.decEq", p.int_dec_eq.hex()),
      ("Int.decLe", p.int_dec_le.hex()),
      ("Int.decLt", p.int_dec_lt.hex()),
      ("PUnit", p.punit.hex()),
      ("PProd", p.pprod.hex()),
      ("PProd.mk", p.pprod_mk.hex()),
      ("Nat.rec", p.nat_rec.hex()),
      ("Nat.casesOn", p.nat_cases_on.hex()),
      ("BitVec", p.bit_vec.hex()),
      ("BitVec.toNat", p.bit_vec_to_nat.hex()),
      ("BitVec.ofNat", p.bit_vec_of_nat.hex()),
      ("BitVec.ult", p.bit_vec_ult.hex()),
      ("Decidable.decide", p.decidable_decide.hex()),
      ("LT.lt", p.lt_lt.hex()),
      ("OfNat.ofNat", p.of_nat_of_nat.hex()),
      ("Unit", p.unit.hex()),
      ("PUnit._sizeOf_1", p.punit_size_of_1.hex()),
      ("SizeOf.sizeOf", p.size_of_size_of.hex()),
      ("String.back", p.string_back.hex()),
      ("String.utf8ByteSize", p.string_utf8_byte_size.hex()),
      ("String.append", p.string_append.hex()),
      ("String.decEq", p.string_dec_eq.hex()),
    ]
  }
}

/// `Ix 1.0` canonical primitive content addresses over 64-byte `B2M16` [`AddressV1`].
///
/// Mirrors `Ix.PrimAddrsV1` (`Ix/PrimAddrs.lean`). Unlike `v0.5`'s hardcoded
/// `PrimAddrs::new()`, `PrimAddrsV1` refuses incomplete tables and never falls
/// back to zero/BLAKE3 digests; populate from a migrated `v1.0` `Init` env via
/// [`PrimAddrsV1::try_from_pairs`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrimAddrsV1 {
  pub entries: Vec<(&'static str, AddressV1)>,
}

impl PrimAddrsV1 {
  /// Ordered canonical primitive names (matching `PrimAddrs::lean_parity_table`).
  pub fn required_names() -> Vec<&'static str> {
    PrimAddrs::lean_parity_table()
      .into_iter()
      .map(|(name, _)| name)
      .collect()
  }

  /// Build a `PrimAddrsV1` table requiring every canonical primitive name to be
  /// mapped to a non-zero 64-byte `AddressV1` with zero duplicates.
  pub fn try_from_pairs(pairs: &[(String, AddressV1)]) -> Result<Self, String> {
    use std::collections::BTreeMap;
    let mut map: BTreeMap<&str, AddressV1> = BTreeMap::new();
    for (k, v) in pairs {
      if *v == AddressV1::ZERO {
        return Err(format!("PrimAddrsV1: zero address rejected for `{k}`"));
      }
      if map.insert(k.as_str(), *v).is_some() {
        return Err(format!("PrimAddrsV1: duplicate entry for `{k}`"));
      }
    }
    let names = Self::required_names();
    let mut entries = Vec::with_capacity(names.len());
    for name in names {
      let addr = *map
        .get(name)
        .ok_or_else(|| format!("PrimAddrsV1: missing required primitive `{name}`"))?;
      entries.push((name, addr));
    }
    Ok(Self { entries })
  }

  /// Look up a `v1.0` primitive address by canonical Lean constant name.
  pub fn get(&self, name: &str) -> Option<AddressV1> {
    self.entries.iter().find(|(k, _)| *k == name).map(|(_, a)| *a)
  }

  /// Migrate every `v0.5` primitive address through an explicit `old -> new` map.
  pub fn migrate_from_v05(
    old: &PrimAddrs,
    map: &std::collections::BTreeMap<Address, AddressV1>,
  ) -> Result<Self, String> {
    let mut pairs = Vec::new();
    for (name, hex) in PrimAddrs::lean_parity_table() {
      let a05 = Address::from_hex(&hex)
        .ok_or_else(|| format!("PrimAddrsV1: invalid v0.5 hex for `{name}`"))?;
      let a10 = *map
        .get(&a05)
        .ok_or_else(|| format!("PrimAddrsV1: unmapped v0.5 primitive `{name}`"))?;
      pairs.push((name.to_string(), a10));
    }
    let _ = old;
    Self::try_from_pairs(&pairs)
  }
}
